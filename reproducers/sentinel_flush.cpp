#include "btree_single_modified.h"

namespace {

char values[34]{};

// Breakpoints that bracket a single public insert.
__attribute__((noinline)) void before_final_insert() {}
__attribute__((noinline)) void after_final_insert() {}

}  // namespace

int main() {
  btree tree;
  for (int i = 0; i < 30; ++i)
    tree.btree_insert(10 * (i + 1), &values[i]);

  for (int i = 0; i < 3; ++i)
    tree.btree_insert(141 + i, &values[30 + i]);

  before_final_insert();
  tree.btree_insert(144, &values[33]);
  after_final_insert();

  if (tree.btree_search(144) != &values[33] ||
      tree.btree_search(190) != &values[18]) {
    fprintf(stderr, "FAIL: unexpected point lookup result\n");
    return 1;
  }

  // The range starts in the left leaf and should continue into the right leaf.
  unsigned long actual[64]{};
  const char *expected[] = {
      &values[33], &values[14], &values[15], &values[16],
      &values[17], &values[18], nullptr,
  };
  const int expected_keys[] = {144, 150, 160, 170, 180, 190, 0};
  tree.btree_search_range(143, 191, actual);
  for (size_t i = 0; i < sizeof(expected) / sizeof(expected[0]); ++i) {
    const auto expected_value = expected[i]
                                    ? reinterpret_cast<unsigned long>(expected[i])
                                    : 0UL;
    if (actual[i] == expected_value)
      continue;

    if (expected_keys[i]) {
      fprintf(stderr, "FAIL: range result %zu should be the value for key %d\n",
              i + 1, expected_keys[i]);
    } else {
      fprintf(stderr, "FAIL: range returned more than six values\n");
    }
    return 1;
  }
  return 0;
}
