#include "btree_concurrent.h"

#include <atomic>
#include <thread>

namespace {

constexpr int capacity = cardinality - 1;
constexpr int cell_index = capacity / 2;
constexpr entry_key_t x = cell_index * 10;
constexpr entry_key_t y = x + 1;
char original_values[capacity + 1]{};
char x_value;
char y_value;
char *search_result;
std::atomic<unsigned> ready_workers{0};

// GDB opens this gate after it has stopped all three worker threads.
int run_operations = 0;

__attribute__((noinline)) void schedule_ready() { asm volatile("" ::: "memory"); }
__attribute__((noinline)) void operation_done() { asm volatile("" ::: "memory"); }

void await_schedule(const char *name) {
  if (pthread_setname_np(pthread_self(), name) != 0)
    std::abort();
  ++ready_workers;
  while (!__atomic_load_n(&run_operations, __ATOMIC_ACQUIRE))
    std::this_thread::yield();
}

}  // namespace

int main() {
  btree tree;
  page leaf;
  tree.setNewRoot(reinterpret_cast<char *>(&leaf));
  for (int i = 0; i <= capacity; ++i)
    tree.btree_insert(i * 10, &original_values[i]);

  if (tree.btree_search(x) != &original_values[cell_index]) {
    std::cerr << "FAIL: the split did not preserve the original X" << std::endl;
    return 1;
  }

  // The split leaves X in the left leaf's null terminator. Remove the live
  // copy from the right sibling so its first key is above both X and Y.
  // Start traversal at the left leaf to exercise the requested cell schedule.
  tree.btree_delete(x);
  tree.setNewRoot(reinterpret_cast<char *>(&leaf));

  std::thread insert_y([&] {
    await_schedule("insert-y");
    tree.btree_insert(y, &y_value);
    operation_done();
  });
  std::thread search_x([&] {
    await_schedule("search-x");
    search_result = tree.btree_search(x);
    operation_done();
  });
  std::thread insert_x([&] {
    await_schedule("insert-x");
    tree.btree_insert(x, &x_value);
    operation_done();
  });

  while (ready_workers.load() != 3)
    std::this_thread::yield();
  schedule_ready();
  if (!__atomic_load_n(&run_operations, __ATOMIC_ACQUIRE)) {
    std::cerr << "Run this test through make stale-search-test" << std::endl;
    std::abort();
  }

  insert_y.join();
  search_x.join();
  insert_x.join();

  if (search_result != &y_value || tree.btree_search(x) != &x_value ||
      tree.btree_search(y) != &y_value) {
    std::cerr << "FAIL: search did not return Y's value for X" << std::endl;
    return 1;
  }
  std::cout << "PASS: the concurrent search for X returned Y's value\n";
}
