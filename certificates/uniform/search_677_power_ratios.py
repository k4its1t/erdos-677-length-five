"""Unbounded exclusions for the powered product ratios in lengths 5 to 22.

With the doubled center x=2*n+k+1, write P_c(x)=x**k*f(1/x**2).
For a ratio (B/A)**r with r | k, take the rational polynomial Q whose
r-th power agrees with f through degree floor(k/(2*r)). If j is the first
index where f-Q**r differs, the signed difference between P_c(x)**(1/r)
and x**(k/r)*Q(1/x**2) has fixed sign and magnitude in [L/x**h,U/x**h]
for x>=T, where h=2*j-k/r. This program verifies the coefficient bounds
giving L,U,T with exact fractions. Because B*L>A*U, equality of the roots
would force a nonzero rational with denominator dividing D and magnitude
less than B*U/x**h < 1/D. The remaining finite prefix is searched exactly.
"""

from fractions import Fraction
from math import lcm

from search_677_deep import carry_groups, enumerate_ratios, integer_root, search


def poly_mul(left, right):
    result = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def poly_pow(poly, exponent):
    result = [Fraction(1)]
    for _ in range(exponent):
        result = poly_mul(result, poly)
    return result


def root_polynomial(length, exponent):
    f = [Fraction(1)]
    for root in range(1 if length % 2 == 0 else 2, length, 2):
        f = poly_mul(f, [1, -root**2])
    approximation = [Fraction(1)]
    for i in range(1, length // (2 * exponent) + 1):
        current = poly_pow(approximation, exponent)
        coefficient = current[i] if i < len(current) else 0
        approximation.append((f[i] - coefficient) / exponent)
    approximation_power = poly_pow(approximation, exponent)
    approximation_power.extend([0] * (len(f) - len(approximation_power)))
    remainder = [a - b for a, b in zip(f, approximation_power)]
    order = next(i for i, coefficient in enumerate(remainder) if coefficient)
    if order <= length // (2 * exponent):
        raise ArithmeticError("Wrong root polynomial")
    return f, approximation, order, remainder[order:]


def absolute_tail(coefficients, threshold):
    return sum(abs(c) / threshold**(2 * i) for i, c in enumerate(coefficients, 1))


def bound_center(length, exponent, a, b):
    f, approximation, order, remainder = root_polynomial(length, exponent)
    leading = abs(remainder[0])
    decay = 2 * order - length // exponent
    denominator = lcm(*(coefficient.denominator for coefficient in approximation))
    epsilon = Fraction(1, 100)
    while True:
        lower = leading * (1 - epsilon) / (exponent * (1 + epsilon)**(exponent - 1))
        upper = leading * (1 + epsilon) / (exponent * (1 - epsilon)**(exponent - 1))
        if b * lower > a * upper:
            break
        epsilon /= 2
    threshold = length + 1
    while (absolute_tail(f[1:], threshold) > epsilon or
           absolute_tail(approximation[1:], threshold) > epsilon or
           absolute_tail(remainder[1:], threshold) > leading * epsilon or
           b * upper * denominator >= threshold**decay):
        threshold *= 2
    return threshold


def powered_ratios(length):
    for a, b, _ in enumerate_ratios(carry_groups(length)):
        for exponent in range(2, length + 1):
            if length % exponent:
                continue
            a_root, b_root = integer_root(a, exponent), integer_root(b, exponent)
            if a_root**exponent == a and b_root**exponent == b:
                yield a, b, exponent, a_root, b_root
                break


def main():
    total = 0
    for k in range(5, 23):
        selected = tuple(powered_ratios(k))
        if not selected:
            continue
        selected_ratios = {(a, b) for a, b, _, _, _ in selected}
        threshold = max(bound_center(k, root, a, b) for _, _, root, a, b in selected)
        last_n = (threshold - 1 - (k + 1)) // 2
        ratios, checks, slopes, carries, exact, collisions = search(k, 0, last_n, k, selected_ratios)
        if ratios != len(selected_ratios) or collisions:
            raise ArithmeticError(f"Unclosed finite prefix at k={k}: {collisions}")
        total += ratios
        ordered = [f"{b}/{a}" for a, b in sorted(selected_ratios)]
        print(f"k={k} ratios={','.join(ordered)} centers>={threshold} analytic; "
              f"n<={last_n} checked; collisions={len(collisions)}", flush=True)
    print(f"Excluded {total} length/ratio branches for all starting points.")


if __name__ == "__main__":
    main()
