# Reproducer: lock-free search concurrent with two inserts

Reproduces, on the reference implementation's **unmodified**
`concurrent/src/btree.h` (DICL/FAST_FAIR, commit `0f047e8`), a lock-free leaf
search that returns a value never associated with the searched key.

| File | What it is |
|---|---|
| `test.cpp` | Harness. Builds one leaf with 10→110, 20→120, 30→130, then runs a reader, `btree_search(30)`, and a writer, `btree_insert(25, 555); btree_insert(5, 556)`. Each thread waits at a gate that GDB opens. Exit code 1 if the search returns anything but 130. |
| `repro.py` | GDB script. With scheduler locking on, it runs one thread at a time between breakpoints to force the bad interleaving. |
| `run.sh` | Builds the g++, clang and fixed variants and runs the script on each. |
| `run_output.txt` | Output of `run.sh` on the machine below. |

## Run

```sh
git clone https://github.com/DICL/FAST_FAIR.git
./run.sh FAST_FAIR/concurrent/src
```

Requires g++, clang++, and GDB with Python. `./test go` (built by hand) runs
without GDB with both gates open; it returns the correct 130 almost always.

## The forced interleaving

C++ indexing: `records[i].ptr` is key i's own value; `records[i - 1].ptr` is
its left pointer. Leaf search line 779:
`if (records[i - 1].ptr != (t = records[i].ptr))`.

| Step | Thread | Stops at | Leaf afterwards `slot:(key,ptr)` |
|---|---|---|---|
| start | | | `0:(10,110) 1:(20,120) 2:(30,130)` |
| W1 | writer, Insert(25) | line 542, before `records[2].ptr = 555` | `… 2:(25,120) 3:(30,130)` |
| R1 | reader | line 779 at slot 3 (key 30), after loading `records[2].ptr` = 120, before loading `records[3].ptr` | unchanged |
| W2 | writer, commits 25, then Insert(5) | line 523 with i = 2: after `records[3].ptr = records[2].ptr` (555), before `records[3].key = 25` | `… 2:(25,555) 3:(30,555) 4:(30,130)` |
| R | reader | `reader_done` | loads `records[3].ptr` = 555 ≠ 120, re-reads key 30, returns **555** |

R1 is set at the instruction after the first node-pointer load that the
compiler emits for line 779 (the script finds it in the disassembly).

## Results

Ubuntu 24.04, g++ 13.3.0, clang 18.1.3, GDB 15.1:

| Build | First load on line 779 | `btree_search(30)` |
|---|---|---|
| g++ -O0 (the reference Makefile's flags) | `records[i - 1].ptr` | **555 (bug)** |
| clang++ -O0 | `records[i - 1].ptr` | **555 (bug)** |
| g++ -O0, line 779 loading `records[i].ptr` first | `records[i].ptr` | 130 (correct) |

At -O2, both compilers reuse the `records[i].ptr` value already loaded by the
loop condition (`records[i].ptr != NULL`), so the entry's own pointer is read
before the key and the left pointer, and the key re-check is removed. This
schedule does not apply to those builds, and `repro.py` is only written for
-O0 builds. Which order a build uses is up to the compiler: C++ does not
specify the evaluation order of the operands of `!=`, and the race makes any
order legal.
