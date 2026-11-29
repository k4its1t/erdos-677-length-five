// Finite residue of the all-length reduced-numerator exclusion for #677.
// For every m in the assigned range, find w in (m, m+K(m)] with r not
// dividing w and with a prime-power divisor exceeding H.
// Build: clang++ -std=c++17 -O3 verify_uniform_small_numerator.cpp -o verify_small

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;

struct PrimeTest {
    Word prime;
    Word square;
    Word inverse;
    Word bound;

    bool divides(Word value) const {
        if (prime == 2) {
            return (value & 1) == 0;
        }
        // In unsigned arithmetic this multiplication is modulo 2^64.
        return value * inverse <= bound;
    }
};

class PowerTest {
public:
    explicit PowerTest(Word threshold) : threshold_(threshold) {
        std::vector<bool> composite(threshold + 1);
        for (Word p = 2; p <= threshold; ++p) {
            if (composite[p]) {
                continue;
            }
            for (Word q = p * p; q <= threshold; q += p) {
                composite[q] = true;
            }
            Word inverse = 0;
            if (p != 2) {
                inverse = 1;
                for (int i = 0; i < 6; ++i) {
                    inverse *= 2 - p * inverse;
                }
                if (p * inverse != 1) {
                    throw std::logic_error("incorrect modular inverse");
                }
            }
            primes_.push_back({p, p * p, inverse, UINT64_MAX / p});
        }
    }

    bool hasLargePower(Word value) const {
        for (const auto& test : primes_) {
            if (value <= threshold_) {
                return false;
            }
            if (test.square > value) {
                return true;
            }
            if (!test.divides(value)) {
                continue;
            }
            Word power = 1;
            do {
                value /= test.prime;
                power *= test.prime;
                if (power > threshold_) {
                    return true;
                }
            } while (test.divides(value));
        }
        return value > 1;
    }

private:
    Word threshold_;
    std::vector<PrimeTest> primes_;
};

struct Parameters {
    Word ratioNumerator;
    Word slopeBound;
    Word threshold;
    Word last;
};

Parameters parameters(Word r) {
    if (r == 7) {
        return {7, 4100000, 4940, 1562100000};
    }
    if (r == 8) {
        return {8, 32000000, 5700, 10726905040};
    }
    throw std::invalid_argument("the finite certificate uses numerator 7 or 8");
}

int main(int argc, char** argv) {
    try {
        const auto p = parameters(argc > 1 ? std::stoull(argv[1]) : 7);
        const Word first = argc > 2 ? std::stoull(argv[2]) : 300000001;
        const Word last = argc > 3 ? std::stoull(argv[3]) : p.last;
        if (argc > 4 || first < 300000001 || first > last || last > p.last) {
            throw std::invalid_argument("require 300000001 <= first <= last <= the parameter cap");
        }

        const PowerTest tester(p.threshold);
        Word m = first;
        Word probes = 0;
        Word witnesses = 0;
        while (m <= last) {
            const Word minLength = std::max(Word(23), (m + 1) / p.slopeBound + 1);
            if (minLength > 381) {
                break;
            }
            Word witness = m + minLength;
            for (; witness > m; --witness) {
                if (witness % p.ratioNumerator != 0) {
                    ++probes;
                    if (tester.hasLargePower(witness)) {
                        break;
                    }
                }
            }
            if (witness == m) {
                std::cerr << "uncovered later start " << m << '\n';
                return 1;
            }
            ++witnesses;
            // The same witness covers all starts m,...,witness-1 because
            // minLength is nondecreasing in the start.
            m = witness;
        }
        std::cout << "r=" << p.ratioNumerator << " first=" << first << " last=" << last
                  << " witnesses=" << witnesses << " probes=" << probes << " verified\n";
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
