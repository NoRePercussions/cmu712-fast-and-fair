// Reproducer: lock-free search concurrent with two inserts returns a value
// that was never associated with the searched key.
//
// Uses the reference implementation's concurrent/src/btree.h unmodified.
// On its own this program almost never shows the bug; repro.py runs it under
// GDB and releases the two threads one step at a time.
//
// Setup (single-threaded): one leaf holding 10->110, 20->120, 30->130.
// Then, concurrently:
//   reader: btree_search(30)                 (expected result: 130)
//   writer: btree_insert(25, 555); btree_insert(5, 556)
// Exit code: 0 if the search returned 130, 1 if it returned anything else.

#include "btree.h"

#include <pthread.h>

static btree *bt;
static char *search_result;

// Each thread waits at its gate until GDB opens it. Without GDB, run with
// any argument to open both gates immediately.
volatile int reader_gate = 0;
volatile int writer_gate = 0;

// Fixed places for GDB to stop.
extern "C" __attribute__((noinline)) void reader_ready() { asm volatile(""); }
extern "C" __attribute__((noinline)) void reader_done() { asm volatile(""); }
extern "C" __attribute__((noinline)) void writer_ready() { asm volatile(""); }

static void *reader(void *) {
  pthread_setname_np(pthread_self(), "reader");
  reader_ready();
  while (!reader_gate) {
  }
  search_result = bt->btree_search(30);
  reader_done();
  return NULL;
}

static void *writer(void *) {
  pthread_setname_np(pthread_self(), "writer");
  writer_ready();
  while (!writer_gate) {
  }
  bt->btree_insert(25, (char *)555);
  bt->btree_insert(5, (char *)556);
  return NULL;
}

int main(int argc, char **argv) {
  if (argc > 1)
    reader_gate = writer_gate = 1;

  bt = new btree();
  bt->btree_insert(10, (char *)110);
  bt->btree_insert(20, (char *)120);
  bt->btree_insert(30, (char *)130);

  pthread_t r, w;
  pthread_create(&w, NULL, writer, NULL);
  pthread_create(&r, NULL, reader, NULL);
  pthread_join(r, NULL);
  pthread_join(w, NULL);

  long got = (long)search_result;
  printf("btree_search(30) returned %ld (expected 130)\n", got);
  for (entry_key_t k : {5, 10, 20, 25, 30})
    printf("  after both inserts: btree_search(%ld) = %ld\n", (long)k,
           (long)bt->btree_search(k));
  if (got != 130) {
    printf("BUG REPRODUCED: btree_search(30) returned the value of key 25\n");
    return 1;
  }
  return 0;
}
