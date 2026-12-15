"""Observe the unmodified tree under GDB without writing its memory."""

from pathlib import Path

import gdb


def require(condition, message):
    if not condition:
        raise gdb.GdbError(message)


def value(expression):
    return int(gdb.parse_and_eval(expression))


class FlushTrace(gdb.Breakpoint):
    def __init__(self):
        lines = Path("../single/src/btree.h").read_text().splitlines()
        instruction = '    asm volatile("clflush %0" : "+m"(*(volatile char *)ptr));'
        super().__init__(f"../single/src/btree.h:{lines.index(instruction) + 1}",
                         internal=True)
        self.addresses = []

    def stop(self):
        self.addresses.append(value("ptr"))
        return False


def reproduce():
    before = gdb.Breakpoint("before_final_insert", internal=True)
    after = gdb.Breakpoint("after_final_insert", internal=True)
    gdb.execute("run")
    require(before.hit_count == 1, "did not reach the final insert")

    insert = gdb.Breakpoint("page::insert_key", internal=True)
    gdb.execute("continue")
    require(insert.hit_count == 1, "the final insert did not reach insert_key")
    require(value("key == 144 && *num_entries == 17 && flush"),
            "unexpected insert arguments")
    require(value("this->records[17].ptr == 0"), "slot 17 is not the old sentinel")
    require(value("this->records[18].key == 190 && this->records[18].ptr != 0"),
            "slot 18 does not contain the stale record left by the split")

    leaf = value("this")
    line_size = 64
    record_line = value("&this->records[17]") & ~(line_size - 1)
    sentinel_line = value("&this->records[18].ptr") & ~(line_size - 1)
    require(record_line != sentinel_line, "the two slots share a cache line")

    insert.delete()
    trace = FlushTrace()
    gdb.execute("continue")
    require(after.hit_count == 1, "the final insert did not return")
    trace.delete()

    require(value(f"((page *){leaf})->records[17].ptr != 0"),
            "the insert did not overwrite the old sentinel")
    require(value(f"((page *){leaf})->records[18].ptr == 0"),
            "the insert did not clear the stale pointer in memory")
    require(record_line in trace.addresses, "did not observe the inserted record flush")
    require(sentinel_line not in trace.addresses,
            "the new sentinel's cache line was flushed")

    gdb.execute("continue")
    require(value("$_exitcode") == 0, "post-insert lookups failed")
    print(f"PASS: insert 144 flushed leaf offset {record_line - leaf} "
          f"and skipped the new sentinel's line at offset {sentinel_line - leaf}")


try:
    reproduce()
except (gdb.error, ValueError) as error:
    print(f"FAIL: {error}")
    gdb.execute("quit 1")
