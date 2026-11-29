"""Verify the numerical inequalities by rational Taylor bounds."""

from fractions import Fraction


def exp_interval(x):
    term = partial = Fraction(1)
    for j in range(1, 101):
        term *= x / j
        partial += term
    # All ratios of successive terms after term 101 are at most x/102.
    upper = partial + term * x / 101 / (1 - x / 102)
    return partial, upper


psi_constant = Fraction(26, 25)
for r in range(2, 9):
    upper = exp_interval(psi_constant * r * (2 * r - 1) / (r - 1))[1]
    cap = 600000 if r <= 6 else 4100000 if r == 7 else 32000000
    if upper * Fraction(r + 1, 2 * r) >= cap:
        raise ArithmeticError(f"Uncertified constant at r={r}")

if exp_interval(Fraction(41, 20))[0] <= Fraction(100, 13):
    raise ArithmeticError("Uncertified logarithm estimate")
tail_exponent = psi_constant * 120 / 7 - 1 + Fraction(13, 87) * Fraction(41, 20)
if exp_interval(tail_exponent)[1] >= 28000000:
    raise ArithmeticError("Uncertified tail constant")

print("Rational upper bounds verified for r=2,...,8 and the r=8 tail.")
