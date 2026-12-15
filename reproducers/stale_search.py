"""Run under GDB from the directory containing the test Makefile."""

from pathlib import Path

import gdb


def require(condition, message):
    if not condition:
        raise gdb.GdbError(message)


def value(expression):
    return int(gdb.parse_and_eval(expression))


def cell_at(line, offset=0):
    lines = Path("../concurrent/src/btree.h").read_text().splitlines()
    index = lines.index(line)
    return gdb.Breakpoint(f"btree.h:{index + 1 + offset}", internal=True)


def resume(thread, breakpoint):
    thread.switch()
    hits = breakpoint.hit_count
    gdb.execute("continue")
    require(
        gdb.selected_thread() == thread and breakpoint.hit_count == hits + 1,
        f"{thread.name} did not reach {breakpoint.location}",
    )


def reproduce():
    ready = gdb.Breakpoint("schedule_ready", internal=True)
    gdb.execute("run")
    require(ready.hit_count == 1, "workers did not reach the scheduling point")
    ready.delete()

    threads = {thread.name: thread for thread in gdb.selected_inferior().threads()}
    writer = threads["insert-y"]
    reader = threads["search-x"]
    replacement = threads["insert-x"]

    gdb.execute("set scheduler-locking on")
    gdb.execute("set variable run_operations = 1")

    append_key = "          records[i + 1].key = key;"
    compare = "              if (records[i - 1].ptr != (t = records[i].ptr)) {"
    write_key = cell_at(append_key)
    compare_pointers = cell_at(compare)
    recheck_key = cell_at(compare, offset=1)
    done = gdb.Breakpoint("operation_done", internal=True)

    # Check the terminator before the insert copies the preceding pointer.
    copy_pointer = cell_at(append_key, offset=-1)
    resume(writer, copy_pointer)
    require(value("i + 1 == cell_index"), "Y targets the wrong cell")
    require(value("this->records[i + 1].key == x"), "cell does not hold stale X")
    require(value("this->records[i + 1].ptr == 0"), "cell is not the null terminator")
    copy_pointer.delete()

    resume(writer, write_key)
    require(value("this->records[i + 1].key == x"), "Y already overwrote the key")
    require(
        value("this->records[i + 1].ptr != 0 && "
              "this->records[i + 1].ptr == this->records[i].ptr"),
        "the preceding pointer was not copied into the cell",
    )
    write_key.delete()

    resume(reader, compare_pointers)
    require(value("i == cell_index && k == x"), "reader did not observe X in the cell")
    compare_pointers.delete()

    resume(writer, done)
    resume(reader, recheck_key)
    require(value("t == &y_value"), "reader did not save Y's pointer")
    require(value("this->records[i].key == y"), "cell does not yet hold Y")
    recheck_key.delete()

    resume(replacement, done)
    reader.switch()
    require(value("this->records[i].key == x"), "second insert did not restore X")
    require(value("t == &y_value"), "reader no longer holds Y's pointer")

    done.delete()
    gdb.execute("set scheduler-locking off")
    gdb.execute("continue")
    require(value("$_exitcode") == 0, "the reproducer failed")


reproduce()
