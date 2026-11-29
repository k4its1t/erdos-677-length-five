"""Search Erdős #677 over a finite range of earlier starts, with unbounded m.

For each length, enumerate possible LCM defect ratios with prime-wise carry
tables. A checked interval around the k-th root of each ratio gives a finite
list of candidates. All sieves and comparisons use exact Python integers.
"""

from argparse import ArgumentParser
from bisect import bisect_right
from itertools import product
from math import gcd, isqrt, lcm, prod


def ceil_div(numerator, denominator):
    return -((-numerator) // denominator)


def carry_groups(length):
    # The p-part of P(n,k)/M(n,k), relative to its value at n=0,
    # is p to the number of carries when adding k and n modulo powers q < k.
    prime_powers = []
    for p in range(2, length):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        powers = [p]
        while powers[-1] * p < length:
            powers.append(powers[-1] * p)
        active = [q for q in powers if length % q]
        if not active:
            continue
        terms = tuple(p ** sum(n % q + length % q >= q for q in active)
                      for n in range(active[-1]))
        prime_powers.append(terms)

    groups = []
    for terms in sorted(prime_powers, key=len, reverse=True):
        for i, group in enumerate(groups):
            modulus = len(group) * len(terms)
            if modulus <= 16384:
                groups[i] = tuple(group[j % len(group)] * terms[j % len(terms)]
                                  for j in range(modulus))
                break
        else:
            groups.append(terms)
    return tuple(groups)


def group_ratios(table):
    values = set(table)
    ratios = set()
    for a in values:
        for b in values:
            common = gcd(a, b)
            ratios.add((a // common, b // common))
    return sorted(ratios)


def enumerate_ratios(groups):
    for factors in product(*(group_ratios(table) for table in groups)):
        a = prod(factor[0] for factor in factors)
        b = prod(factor[1] for factor in factors)
        if a < b:
            yield a, b, tuple((len(table), table, ga, gb)
                              for table, (ga, gb) in zip(groups, factors))


def integer_root(value, degree):
    """Integer Newton iteration starting from an upper bound."""
    root = 1 << ceil_div(value.bit_length(), degree)
    while True:
        reduced = ((degree - 1) * root + value // root ** (degree - 1)) // degree
        if reduced >= root:
            return root
        root = reduced


def convergents(numerator, denominator):
    previous_num, num = 0, 1
    previous_den, den = 1, 0
    rows = []
    while denominator:
        digit, remainder = divmod(numerator, denominator)
        previous_num, num = num, digit * num + previous_num
        previous_den, den = den, digit * den + previous_den
        rows.append((num, den))
        numerator, denominator = denominator, remainder
    return rows


def centered_product(x, length):
    return prod(range(x - length + 1, x + length, 2))


def block_product(n, length):
    return prod(range(n + 1, n + length + 1))


def bands(length, start, stop):
    shift = length + 1
    low = start
    while low <= stop:
        x_lo = 2 * low + shift
        high = min(stop, (2 * x_lo - 1 - shift) // 2)
        x_hi = 2 * high + shift
        flo = centered_product(x_lo, length)
        xlo_power = x_lo**length
        # For r = G(x_lo) in (0,1), both r and 1-(1-r)/(k*r)
        # are lower bounds for r**(1/k). For w=(1-r)/(k*r) in (0,1),
        # (1-w)**(-k) >= (1+w)**k >= 1+k*w = 1/r.
        loc_num = (length + 1) * flo - xlo_power
        loc_den = length * flo
        if loc_num * xlo_power < flo * loc_den:
            loc_num, loc_den = flo, xlo_power
        common = gcd(loc_num, loc_den)
        yield low, high, x_hi, loc_num // common, loc_den // common
        low = high + 1


def choose_row(low, high, x_hi, low_num, low_den, high_num, scale, approximations, denoms, length):
    center = bisect_right(denoms, max(1, x_hi // length))
    first = max(0, center - 3)
    last = min(len(approximations), center + 3)
    best = None
    for num, den in approximations[first:last]:
        below = max(1, ((den * high_num - num * scale) * x_hi) // scale + 1)
        above = max(1, ((num * low_den - den * low_num) * x_hi) // low_den + 1)
        cost = (below + above) * (high // den - low // den + 1)
        row = (cost, den, num, below, above)
        if best is None or row < best:
            best = row
    return best[1:]


def search(length, start, stop, minimum_gap, allowed_ratios=None):
    groups = carry_groups(length)
    k_bands = tuple(bands(length, start, stop))
    moduli = (257, 4093)
    products_mod = tuple(tuple(block_product(n, length) % p for n in range(p)) for p in moduli)
    shift = length + 1
    scale = 10 ** (2 * len(str(2 * stop + shift)) + 8)
    scale_power = scale**length
    ratio_count = slope_checks = slope_candidates = modular_candidates = exact = 0
    collisions = set()

    for a, b, conditions in enumerate_ratios(groups):
        if allowed_ratios is not None and (a, b) not in allowed_ratios:
            continue
        ratio_count += 1
        scaled = integer_root(b * scale_power // a, length)
        if not a * scaled**length <= b * scale_power < a * (scaled + 1)**length:
            raise ArithmeticError(f"Incorrect root bounds for {b}/{a}")
        high_num = scaled + 1
        approximations = convergents(scaled, scale)
        denoms = [part[1] for part in approximations]
        for low, high, x_hi, loc_num, loc_den in k_bands:
            if (high_num - scale) * x_hi <= 2 * minimum_gap * scale:
                continue
            lo_num, lo_den = scaled * loc_num, scale * loc_den
            den, num, below, above = choose_row(
                low, high, x_hi, lo_num, lo_den, high_num, scale, approximations, denoms, length)
            if not (high_num * den * x_hi < (num * x_hi + below) * scale and
                    max(num * x_hi - above, 0) * lo_den < den * x_hi * lo_num):
                raise ArithmeticError(f"Invalid interval for k={length}, b/a={b}/{a}, n={low}")
            slope_checks += 1
            inverse = pow(num, -1, den)
            offset = (num - den) * shift
            for remainder in range(ceil_div(1 - below - offset, 2), (above - offset + 1) // 2):
                residue = inverse * remainder % den
                second = (num * residue - remainder) // den
                q_lo = ceil_div(low - residue, den)
                q_hi = (high - residue) // den
                if num > den:
                    q_lo = max(q_lo, ceil_div(minimum_gap + residue - second, num - den))
                elif num == den:
                    if second - residue < minimum_gap:
                        continue
                else:
                    q_hi = min(q_hi, (second - residue - minimum_gap) // (den - num))
                slope_candidates += max(0, q_hi - q_lo + 1)
                n = den * q_lo + residue
                m = num * q_lo + second
                for _ in range(q_lo, q_hi + 1):
                    if all(ga * tab[m % modulus] == gb * tab[n % modulus]
                           for modulus, tab, ga, gb in conditions):
                        modular_candidates += 1
                        if all((a * tab[m % modulus] - b * tab[n % modulus]) % modulus == 0
                               for modulus, tab in zip(moduli, products_mod)):
                            exact += 1
                            if a * block_product(m, length) == b * block_product(n, length):
                                common = lcm(*range(n + 1, n + length + 1))
                                other = lcm(*range(m + 1, m + length + 1))
                                if common != other:
                                    raise ArithmeticError(f"Inconsistent LCM at k={length}, n={n}, m={m}")
                                collisions.add((n, m, common))
                    n += den
                    m += num

    return ratio_count, slope_checks, slope_candidates, modular_candidates, exact, sorted(collisions)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--first-length", type=int, default=5)
    parser.add_argument("--last-length", type=int, default=16)
    parser.add_argument("--min-n", type=int, default=0)
    parser.add_argument("--exponent", type=int, default=100)
    parser.add_argument("--include-overlap", action="store_true")
    args = parser.parse_args()
    if args.exponent < 0 or not 2 <= args.first_length <= args.last_length:
        parser.error("Require 2 <= first length <= last length and a nonnegative exponent.")
    stop = 10**args.exponent
    if not 0 <= args.min_n <= stop:
        parser.error("Require 0 <= min-n <= 10**exponent.")
    for k in range(args.first_length, args.last_length + 1):
        gap = 1 if args.include_overlap else k
        ratios, bands_count, slopes, modular, exact, equalities = search(k, args.min_n, stop, gap)
        print(f"k={k} min_n={args.min_n} max_n=10^{args.exponent} min_gap={gap} ratios={ratios} "
              f"bands={bands_count} slopes={slopes} carries={modular} exact={exact} "
              f"collisions={len(equalities)}", flush=True)
        for n, m, common in equalities:
            print(f"  n={n} m={m} k={k} LCM={common}", flush=True)


if __name__ == "__main__":
    main()
