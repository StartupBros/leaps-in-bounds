// Search graphs for cliques: a compiled version of clique_search in graphs.py,
// with the same branch and bound, for graphs that take too long in Python.
//
// compiled.py compiles this and runs it. It writes the input, from graphs that
// Python has already read, so nothing here parses a submission.
//
// Input, for each search: the number of vertices n and the size of clique
// needed, then the n rows of the adjacency matrix, each as 64-bit words in
// hexadecimal, lowest vertices first.
// Output: "none" if no search finds a clique. Otherwise "clique", the index of
// a search that found one, and its vertices.

#include <atomic>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>

using Word = uint64_t;
using Set = std::vector<Word>;  // a set of vertices, one bit each

struct Graph {
    int n = 0;
    int needed = 0;
    size_t words = 0;
    std::vector<Set> adj;
};

// A search for `needed` vertices among `candidates`, all neighbours of `first`
struct Task {
    int graph;
    int first;
    int needed;
    Set candidates;
};

std::atomic<bool> found{false};

int lowest(Word word) { return __builtin_ctzll(word); }

int size(const Set& set) {
    int count = 0;
    for (Word word : set) count += __builtin_popcountll(word);
    return count;
}

// The vertices to branch on, in colouring order. The candidates are split
// greedily into colour classes, sets of pairwise non-adjacent vertices, so a
// clique has at most one vertex per class. The vertices of the first
// needed - 1 classes can't contain a clique of the size needed between them,
// so only the others are listed: every clique contains one of those.
void branch_vertices(const Graph& graph, const Set& candidates, int needed, Set& uncolored, Set& available,
                     std::vector<int>& order) {
    order.clear();
    uncolored = candidates;
    size_t start = 0;  // the words before this one have no uncoloured vertices
    for (int color = 1;; color++) {
        while (start < graph.words && !uncolored[start]) start++;
        if (start == graph.words) return;
        available = uncolored;
        for (size_t i = start; i < graph.words; i++) {
            while (available[i]) {
                int v = static_cast<int>(64 * i) + lowest(available[i]);
                Word bit = available[i] & -available[i];
                uncolored[i] &= ~bit;
                available[i] &= ~bit;
                const Set& neighbors = graph.adj[v];
                for (size_t j = i; j < graph.words; j++) available[j] &= ~neighbors[j];
                if (color >= needed) order.push_back(v);
            }
        }
    }
}

// A depth-first search, with the sets for each depth allocated once
class Search {
public:
    Search(const Graph& graph, int needed) : graph(graph), levels(needed + 1) {
        for (Level& level : levels) {
            level.candidates.resize(graph.words);
            level.uncolored.resize(graph.words);
            level.available.resize(graph.words);
        }
    }

    // Look for a clique of `needed` vertices among `candidates`, and add its
    // vertices to `clique`. Gives up once any thread has found one.
    bool run(const Set& candidates, int needed) {
        levels[needed].candidates = candidates;
        return find(needed);
    }

    std::vector<int> clique;

private:
    struct Level {
        Set candidates, uncolored, available;
        std::vector<int> order;
    };

    bool find(int needed) {
        if (needed == 0) return true;
        if (found.load(std::memory_order_relaxed)) return false;
        Level& level = levels[needed];
        if (size(level.candidates) < needed) return false;
        branch_vertices(graph, level.candidates, needed, level.uncolored, level.available, level.order);
        // Each vertex is tried with its neighbours among the candidates left,
        // then dropped, so that every clique is looked for once
        Set& next = levels[needed - 1].candidates;
        for (size_t i = level.order.size(); i-- > 0;) {
            int v = level.order[i];
            const Set& neighbors = graph.adj[v];
            for (size_t j = 0; j < graph.words; j++) next[j] = level.candidates[j] & neighbors[j];
            if (find(needed - 1)) {
                clique.push_back(v);
                return true;
            }
            level.candidates[v / 64] &= ~(Word{1} << (v % 64));
        }
        return false;
    }

    const Graph& graph;
    std::vector<Level> levels;  // by the number of vertices still needed
};

[[noreturn]] void bad_input() {
    std::fprintf(stderr, "clique_search: bad input\n");
    std::exit(2);
}

std::vector<Graph> read_graphs() {
    std::vector<Graph> graphs;
    Graph graph;
    int fields;
    while ((fields = std::scanf("%d %d", &graph.n, &graph.needed)) == 2) {
        if (graph.n < 1 || graph.needed < 1) bad_input();
        graph.words = (static_cast<size_t>(graph.n) + 63) / 64;
        graph.adj.assign(graph.n, Set(graph.words));
        for (Set& row : graph.adj) {
            for (Word& word : row) {
                if (std::scanf("%" SCNx64, &word) != 1) bad_input();
            }
            // A neighbour past the last vertex would be out of bounds
            if (graph.n % 64 && row.back() >> (graph.n % 64)) bad_input();
        }
        graphs.push_back(graph);
    }
    if (fields != EOF || std::ferror(stdin)) bad_input();
    return graphs;
}

int main() {
    const std::vector<Graph> graphs = read_graphs();

    // Split each search at its first level, to share between threads
    std::vector<Task> tasks;
    for (size_t g = 0; g < graphs.size(); g++) {
        const Graph& graph = graphs[g];
        Set candidates(graph.words), uncolored(graph.words), available(graph.words);
        for (int v = 0; v < graph.n; v++) candidates[v / 64] |= Word{1} << (v % 64);
        std::vector<int> order;
        branch_vertices(graph, candidates, graph.needed, uncolored, available, order);
        for (size_t i = order.size(); i-- > 0;) {
            int v = order[i];
            Task task{static_cast<int>(g), v, graph.needed - 1, candidates};
            for (size_t j = 0; j < graph.words; j++) task.candidates[j] &= graph.adj[v][j];
            tasks.push_back(std::move(task));
            candidates[v / 64] &= ~(Word{1} << (v % 64));
        }
    }

    std::atomic<size_t> next_task{0};
    std::mutex mutex;
    int found_in = -1;
    std::vector<int> clique;
    auto work = [&] {
        for (size_t i; !found && (i = next_task++) < tasks.size();) {
            const Task& task = tasks[i];
            Search search(graphs[task.graph], task.needed);
            if (!search.run(task.candidates, task.needed)) continue;
            std::lock_guard<std::mutex> lock(mutex);
            if (found_in < 0) {
                found_in = task.graph;
                clique = search.clique;
                clique.push_back(task.first);
            }
            found = true;
        }
    };
    std::vector<std::thread> threads;
    unsigned count = std::thread::hardware_concurrency();
    for (unsigned i = 0; i < (count ? count : 1); i++) threads.emplace_back(work);
    for (std::thread& thread : threads) thread.join();

    if (found_in < 0) {
        std::puts("none");
    } else {
        std::printf("clique %d", found_in);
        for (int v : clique) std::printf(" %d", v);
        std::puts("");
    }
    return std::fflush(stdout) ? 2 : 0;
}
