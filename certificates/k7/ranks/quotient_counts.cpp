// Counts the quotient by central symmetry over one finite field.
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

class FieldTables {
  public:
    FieldTables(int prime, int degree, const std::vector<int>& polynomial, int generator)
        : prime_(prime), size_(1) {
        for (int i = 0; i < degree; ++i) size_ *= prime;
        values_.resize(size_ - 1);
        logs_.assign(size_, -1);
        int x = 1;
        int shift_base = size_ / prime;
        for (int index = 0; index < size_ - 1; ++index) {
            if (!x || logs_[x] >= 0) throw std::runtime_error("nonprimitive generator");
            values_[index] = x;
            logs_[x] = index;
            if (degree == 1) {
                x = (x * generator) % prime;
                continue;
            }
            int high = x / shift_base;
            int kept = x % shift_base * prime;
            int next = 0;
            int place = 1;
            for (int i = 0; i < degree; ++i) {
                int digit = (kept % prime + (prime-high)*polynomial[i]) % prime;
                next += digit*place;
                kept /= prime;
                place *= prime;
            }
            x = next;
        }
        if (x != 1) throw std::runtime_error("invalid field table");
    }

    std::vector<std::uint8_t> frequencies(int square_offset) const {
        std::vector<std::uint8_t> freq(size_);
        ++freq[0];
        int order = size_ - 1;
        for (int i = 0; i < order; ++i) {
            int square = values_[(2*i + square_offset) % order];
            int high = square / prime_ * prime_;
            int low = square % prime_;
            int a = high + (low + prime_ - 1) % prime_;
            int b = high + (low + prime_ - 4) % prime_;
            int c = high + (low + prime_ - 9) % prime_;
            int value = (a && b && c)
                ? values_[(i + logs_[a] + logs_[b] + logs_[c]) % order]
                : 0;
            ++freq[value];
        }
        return freq;
    }

    std::int64_t quotient_points(int ratio, const std::vector<std::uint8_t>& untwisted,
                                 const std::vector<std::uint8_t>& twisted) const {
        int order = size_ - 1;
        int shift = logs_[ratio];
        int roots = std::gcd(7, order);
        int infinity = shift % roots == 0 ? roots : 0;
        std::int64_t count = untwisted[0]*untwisted[0] + twisted[0]*twisted[0] + 2*infinity;
        for (int i = 0; i < order; ++i) {
            int left = values_[i];
            int right = values_[(i+shift) % order];
            count += untwisted[left]*untwisted[right] + twisted[left]*twisted[right];
        }
        if (count % 2) throw std::runtime_error("nonintegral quotient count");
        return count / 2;
    }

  private:
    int prime_;
    int size_;
    std::vector<int> values_;
    std::vector<int> logs_;
};

int main() {
    int prime, degree, generator;
    if (!(std::cin >> prime >> degree >> generator)) return 1;
    if (prime < 11 || prime > 43 || degree < 1 || degree > 6) return 2;
    std::int64_t field_size = 1;
    for (int i = 0; i < degree; ++i) field_size *= prime;
    if (field_size > 200000000) return 2;
    std::vector<int> polynomial(degree);
    for (int& coefficient : polynomial) std::cin >> coefficient;
    FieldTables field(prime, degree, polynomial, generator);
    auto untwisted = field.frequencies(0);
    auto twisted = field.frequencies(1);
    int ratio;
    while (std::cin >> ratio) {
        if (ratio <= 0 || ratio >= prime) return 3;
        std::cout << ratio << ' ' << field.quotient_points(ratio, untwisted, twisted) << '\n';
    }
}
