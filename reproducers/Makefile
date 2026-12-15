CXXFLAGS ?= -O0 -g -std=c++11
TEST := split_routing.out
STALE_SEARCH := stale_search.out
SENTINEL_FLUSH := sentinel_flush.out
GDB ?= gdb

.PHONY: test stale-search-test sentinel-flush-test clean

test: $(TEST) stale-search-test
	./$(TEST)

$(TEST): split_routing.cpp ../concurrent/src/btree.h
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -pthread $(LDFLAGS) -Wl,--wrap=pthread_mutex_lock -o $@ $< $(LDLIBS)

stale-search-test: $(STALE_SEARCH)
	$(GDB) -nx -batch --return-child-result -ex 'source stale_search.py' ./$(STALE_SEARCH)

$(STALE_SEARCH): stale_search.cpp ../concurrent/src/btree.h
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -O0 -g -pthread $(LDFLAGS) -o $@ $< $(LDLIBS)

sentinel-flush-test: $(SENTINEL_FLUSH)
	$(GDB) -nx -batch --return-child-result -ex 'source sentinel_flush.py' ./$(SENTINEL_FLUSH)

$(SENTINEL_FLUSH): sentinel_flush.cpp ../single/src/btree.h
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -O0 -g $(LDFLAGS) -o $@ $< $(LDLIBS)

clean:
	rm -f $(TEST) $(STALE_SEARCH) $(SENTINEL_FLUSH)
