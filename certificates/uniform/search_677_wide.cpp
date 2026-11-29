// Erdős #677. Exhaustive search with the earlier start at most N.
// For disjoint equal-LCM blocks, n >= k, m < 5*n and m > 5*k by
// Danesh–Bianchetti (2026), Propositions 18 and 22.
// Usage: clang++ -std=c++17 -O3 search_677_wide.cpp -o search_677_wide
//        ./search_677_wide [N=100000000] [minimum_length=15]

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Index = std::uint32_t;
using Count = std::uint64_t;

class PrimePowers {
public:
    explicit PrimePowers(Index cap) : smallest_(cap + 1) {
        for (Index prime = 2; Count(prime) * prime <= cap; ++prime) {
            if (smallest_[prime] != 0) {
                continue;
            }
            for (Count composite = Count(prime) * prime; composite <= cap; composite += prime) {
                if (smallest_[composite] == 0) {
                    smallest_[composite] = static_cast<std::uint16_t>(prime);
                }
            }
        }
    }

    Index base(Index value) const {
        const auto divisor = smallest_[value];
        return divisor == 0 ? value : divisor;
    }

    Index largest(Index value) const {
        if (smallest_[value] == 0) {
            return value;
        }
        Index maximum = 1;
        all(value, [&maximum](Index power) {
            maximum = std::max(maximum, power);
            return true;
        });
        return maximum;
    }

    template <typename Accept>
    bool all(Index value, Accept accept) const {
        while (value > 1) {
            const Index prime = base(value);
            Index power = 1;
            do {
                value /= prime;
                power *= prime;
                if (!accept(power)) {
                    return false;
                }
            } while (value % prime == 0);
        }
        return true;
    }

private:
    std::vector<std::uint16_t> smallest_;
};

struct Statistics {
    Index longestRun = 0;
    Count laterStarts = 0;
    Count anchoredPairs = 0;
    Count exactComparisons = 0;
    Count collisions = 0;
};

class Search {
public:
    Search(Index bound, Index minimumLength)
        : bound_(bound), minimumLength_(minimumLength), cap_(sieveCap(bound)), powers_(cap_) {}

    Statistics run() {
        Index preceding = 1;
        std::vector<Index> largestInRun;
        for (Index value = 2; value <= cap_; ++value) {
            const Index largest = powers_.largest(value);
            if (largest == value) {
                processRun(preceding, largestInRun);
                largestInRun.clear();
                preceding = value;
            } else {
                largestInRun.push_back(largest);
            }
        }
        processRun(preceding, largestInRun);
        return stats_;
    }

    bool exactEqual(Index first, Index second, Index length) const {
        return lcmPowers(first, length) == lcmPowers(second, length);
    }

private:
    using Anchors = std::array<Index, 3>;

    static Index sieveCap(Index bound) {
        // The general bound is 6*N. A prime at or above 5*N is also a
        // valid stopping point because no later block can contain it.
        for (Index candidate = 5 * bound; candidate < 6 * bound; ++candidate) {
            bool prime = true;
            for (Index d = 2; Count(d) * d <= candidate; ++d) {
                if (candidate % d == 0) {
                    prime = false;
                    break;
                }
            }
            if (prime) {
                return candidate;
            }
        }
        return 6 * bound;
    }

    std::vector<Index> lcmPowers(Index start, Index length) const {
        std::vector<Index> result;
        for (Index j = 1; j <= length; ++j) {
            powers_.all(start + j, [&result](Index power) {
                result.push_back(power);
                return true;
            });
        }
        std::sort(result.begin(), result.end());
        result.erase(std::unique(result.begin(), result.end()), result.end());
        return result;
    }

    void processRun(Index preceding, const std::vector<Index>& largestInRun) {
        const auto size = static_cast<Index>(largestInRun.size());
        stats_.longestRun = std::max(stats_.longestRun, size);
        if (size < minimumLength_ || preceding >= 5 * bound_) {
            return;
        }
        const Index end = preceding + size;
        const Index last = std::min(end - minimumLength_, 5 * bound_ - 1);
        for (Index later = preceding; later <= last; ++later) {
            const Index maxLength = std::min({end - later, bound_, (later - 1) / 5});
            const Index lo = std::max(minimumLength_, later / 5 + 1);
            if (maxLength < minimumLength_) {
                continue;
            }
            const Index hi = std::min(bound_, later - minimumLength_);
            if (lo > hi) {
                continue;
            }
            ++stats_.laterStarts;
            const auto anchors = selectAnchors(largestInRun, later - preceding);
            if (anchors[0] > hi + maxLength) {
                continue;
            }
            visit(anchors, 0, later, maxLength, lo, hi);
        }
    }

    Anchors selectAnchors(const std::vector<Index>& largestInRun, Index offset) const {
        Anchors result{};
        for (Index j = 0; j < minimumLength_; ++j) {
            const Index q = largestInRun[offset + j];
            if (q <= minimumLength_) {
                continue;
            }
            // Two such powers in this prefix cannot share a prime base.
            // The smaller power would divide two entries less than k apart.
            if (q > result[0]) {
                result = {q, result[0], result[1]};
            } else if (q > result[1]) {
                result = {result[0], q, result[1]};
            } else if (q > result[2]) {
                result[2] = q;
            }
        }
        return result;
    }

    void visit(const Anchors& anchors, std::size_t i, Index later, Index maxLength,
               Index lo, Index hi) {
        if (i == anchors.size() || anchors[i] == 0) {
            for (Index earlier = lo; earlier <= hi; ++earlier) {
                ++stats_.anchoredPairs;
                compare(earlier, later, maxLength);
            }
            return;
        }
        const Index q = anchors[i];
        for (Count multiple = (lo / q + 1) * Count(q); multiple <= hi + maxLength; multiple += q) {
            const auto u = static_cast<Index>(multiple);
            const Index left = u >= maxLength ? std::max(lo, u - maxLength) : lo;
            const Index right = std::min(hi, u - 1);
            if (left <= right) {
                visit(anchors, i + 1, later, maxLength, left, right);
            }
        }
    }

    void compare(Index earlier, Index later, Index maxLength) {
        const Index gap = later - earlier;
        const Index last = std::min({maxLength, earlier, gap});
        Index required = minimumLength_;
        for (Index length = 1; length <= last; ++length) {
            // A power q dividing m+length must divide one of
            // gap+length-k, ..., gap+length-1 in a collision of length k.
            // Since q divides m+length, the smallest possible k is q-(n mod q).
            const Index j = length;
            if (!powers_.all(later + j, [&](Index q) {
                    required = std::max(required, q - earlier % q);
                    return required <= last;
                })) {
                return;
            }
            if (length < required) {
                continue;
            }
            ++stats_.exactComparisons;
            if (exactEqual(earlier, later, length)) {
                ++stats_.collisions;
                std::cout << "candidate n=" << earlier << " m=" << later << " k=" << length << '\n';
            }
        }
    }

    Index bound_;
    Index minimumLength_;
    Index cap_;
    PrimePowers powers_;
    Statistics stats_;
};

int main(int argc, char* argv[]) {
    try {
        const Count bound = argc > 1 ? std::stoull(argv[1]) : 100000000;
        const Count minimum = argc > 2 ? std::stoull(argv[2]) : 15;
        if (argc > 3 || minimum == 0 || minimum > bound ||
            bound > (std::numeric_limits<Index>::max() - 1) / 6) {
            throw std::invalid_argument("expected 1 <= minimum length <= N with 6*N < 2^32-1");
        }
        Search search(static_cast<Index>(bound), static_cast<Index>(minimum));
        const auto stats = search.run();
        std::cout << "N=" << bound << " minimum_k=" << minimum
                  << " max_prime_power_free_run=" << stats.longestRun
                  << " later_starts=" << stats.laterStarts
                  << " anchored_pairs=" << stats.anchoredPairs
                  << " exact_checks=" << stats.exactComparisons
                  << " collisions=" << stats.collisions << '\n';
        return EXIT_SUCCESS;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return EXIT_FAILURE;
    }
}
