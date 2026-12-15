#include "btree_concurrent.h"

#include <chrono>
#include <thread>

namespace {

std::promise<void> publication_paused;
std::promise<void> resume_publication;
thread_local unsigned locks_until_pause = 0;

void check(bool condition, const char *message) {
  if (!condition) {
    std::cerr << "FAIL: " << message << std::endl;
    std::abort();
  }
}

}  // namespace

extern "C" int __real_pthread_mutex_lock(pthread_mutex_t *mutex);

// GNU ld redirects calls from this translation unit here. Only the split
// thread arms the hook, and the countdown reaches zero before we signal.
extern "C" int __wrap_pthread_mutex_lock(pthread_mutex_t *mutex) {
  if (locks_until_pause != 0 && --locks_until_pause == 0) {
    publication_paused.set_value();
    resume_publication.get_future().wait();
  }
  return __real_pthread_mutex_lock(mutex);
}

int main() {
  constexpr int capacity = cardinality - 1;
  constexpr int midpoint = capacity / 2;
  constexpr entry_key_t stride = 1000;
  constexpr entry_key_t x = midpoint * stride;
  constexpr entry_key_t other_base = (capacity - 1) * stride;

  btree tree;
  page n;
  page other_leaf;
  page first_leaf;
  page filler_children[capacity];
  page far_right_parent(1);
  page parent(&first_leaf, 0, &filler_children[0], 1);
  page root(&parent, capacity * stride, &far_right_parent, 2);
  tree.setNewRoot(reinterpret_cast<char *>(&root));

  // Leave slot midpoint open for X. Its predecessor points to N.
  int separators = 1;
  for (int i = 1; i < capacity; ++i) {
    if (i == midpoint)
      continue;
    page *child = &filler_children[i];
    if (i == midpoint - 1)
      child = &n;
    if (i == capacity - 1)
      child = &other_leaf;
    parent.insert_key(i * stride, reinterpret_cast<char *>(child), &separators);
  }

  char n_values[capacity + 1]{};
  char other_values[capacity + 1]{};
  char misplaced_value{};
  for (int i = 0; i <= capacity; ++i)
    tree.btree_insert(x - midpoint + i, &n_values[i]);

  // The insert above split N at X and finished installing the separator.
  char *right = parent.linear_search(x);
  check(right != reinterpret_cast<char *>(&n), "parent must route X right");
  check(n.linear_search(x) == right, "N must forward X to its right sibling");
  check(tree.btree_search(x) == &n_values[midpoint], "X must be in the tree");
  unsigned char n_after_split[sizeof(n)];
  std::memcpy(n_after_split, &n, sizeof(n));

  for (int i = 0; i < capacity; ++i)
    tree.btree_insert(other_base + i, &other_values[i]);

  auto paused = publication_paused.get_future();
  std::thread splitter([&] {
    // Lock the other leaf, then the full parent, then the root. Pause just
    // before locking the root to publish the parent's promoted separator.
    locks_until_pause = 3;
    tree.btree_insert(other_base + capacity, &other_values[capacity]);
  });

  check(paused.wait_for(std::chrono::seconds(5)) == std::future_status::ready,
        "split thread did not reach root publication");
  check(root.linear_search(x) == reinterpret_cast<char *>(&parent),
        "root must still route X to the old parent");
  check(parent.linear_search(x) == reinterpret_cast<char *>(&n),
        "old parent must now route X to N");
  check(std::memcmp(n_after_split, &n, sizeof(n)) == 0,
        "N changed between its split and the final insert");

  tree.btree_insert(x, &misplaced_value);
  check(n.linear_search(x) == &misplaced_value, "the final insert must land in N");

  resume_publication.set_value();
  splitter.join();
  check(tree.btree_search(x) == &n_values[midpoint],
        "after publication, root-based search must reach the original X");
  std::cout << "PASS: insert(X) landed in the unchanged left leaf during parent split\n";
}
