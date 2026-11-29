"""Exact continued-fraction exclusion for Erdős 677 at length seven.

Requires python-flint and its 64-bit FLINT library. Pass --library when the
wheel does not bundle FLINT. The arithmetic reduction is proved in the note.
"""

from argparse import ArgumentParser
import ctypes
import ctypes.util
import json
from math import gcd
from pathlib import Path

import flint
from flint import fmpz


class Rational(ctypes.Structure):
    _fields_ = [("numerator", ctypes.c_long), ("denominator", ctypes.c_long)]


class ContinuedFractions:
    """Bindings for the positive-coefficient continued fraction computation."""

    def __init__(self, library):
        if ctypes.sizeof(ctypes.c_long) != 8:
            raise RuntimeError("this verifier requires a 64-bit FLINT long")
        self.lib = ctypes.CDLL(str(library))
        zptr = ctypes.POINTER(ctypes.c_long)
        qptr = ctypes.POINTER(Rational)
        long = ctypes.c_long
        integer = ctypes.c_int
        signatures = {
            "fmpq_init": (None, (qptr,)),
            "fmpq_clear": (None, (qptr,)),
            "fmpq_set_str": (integer, (qptr, ctypes.c_char_p, integer)),
            "fmpq_canonicalise": (None, (qptr,)),
            "fmpq_cfrac_bound": (long, (qptr,)),
            "fmpq_get_cfrac": (long, (zptr, qptr, qptr, long)),
            "fmpq_set_cfrac": (None, (qptr, zptr, long)),
            "fmpz_cmp": (integer, (zptr, zptr)),
            "_fmpz_vec_init": (zptr, (long,)),
            "_fmpz_vec_clear": (None, (zptr, long)),
        }
        for symbol, (return_type, arguments) in signatures.items():
            function = getattr(self.lib, symbol)
            function.restype, function.argtypes = return_type, arguments

    def set_fraction(self, result, numerator, denominator):
        value = (numerator.str(16) + "/" + denominator.str(16)).encode("ascii")
        if self.lib.fmpq_set_str(result, value, 16):
            raise ArithmeticError("FLINT rejected the rational endpoint")
        self.lib.fmpq_canonicalise(result)

    def certify_prefix(self, floor, binary_denominator, target_denominator):
        left, right, remainder, limit, convergent = (Rational() for _ in range(5))
        rationals = left, right, remainder, limit, convergent
        for value in rationals:
            self.lib.fmpq_init(value)
        vectors = []
        try:
            self.set_fraction(left, floor, binary_denominator)
            self.set_fraction(right, floor + 1, binary_denominator)
            self.set_fraction(limit, target_denominator, fmpz(1))
            lengths = []
            for endpoint in (left, right):
                capacity = min(self.lib.fmpq_cfrac_bound(endpoint),
                               2 * target_denominator.bit_length() // 3 + 128)
                vector = self.lib._fmpz_vec_init(capacity)
                vectors.append((vector, capacity))
                lengths.append(self.lib.fmpq_get_cfrac(vector, remainder, endpoint, capacity))
            left_vector, right_vector = (item[0] for item in vectors)
            count = maximum = 0
            for index in range(min(lengths)):
                coefficient = left_vector[index]
                # FLINT stores nonnegative fmpz values below 2**62 directly.
                # A generic multiprecision value cannot pass this smaller cap.
                if coefficient != right_vector[index] or not 1 <= coefficient < 2**55:
                    break
                maximum = max(maximum, coefficient)
                count += 1
            if not count:
                return 0, 0, False
            self.lib.fmpq_set_cfrac(convergent, left_vector, count)
            denominator = ctypes.byref(convergent, Rational.denominator.offset)
            numerator_limit = ctypes.byref(limit, Rational.numerator.offset)
            compare = self.lib.fmpz_cmp(
                ctypes.cast(denominator, ctypes.POINTER(ctypes.c_long)),
                ctypes.cast(numerator_limit, ctypes.POINTER(ctypes.c_long)),
            )
            return count, maximum, compare > 0
        finally:
            for vector, capacity in vectors:
                self.lib._fmpz_vec_clear(vector, capacity)
            for value in rationals:
                self.lib.fmpq_clear(value)


def available_library():
    root = Path(flint.__file__).resolve().parent
    for libraries in (root / ".dylibs", root.parent / "python_flint.libs"):
        for path in sorted(libraries.glob("libflint*")):
            return path
    return ctypes.util.find_library("flint")


def all_ratios():
    return [(a, b) for a in range(1, 61) for b in range(a + 1, 61)
            if 60 % (a*b) == 0 and gcd(a,b) == 1]


def prove_branch(fractions, a, b, target):
    bits = 2 * target.bit_length() + 128
    for extra in (0, 4096, 32768, 262144):
        denominator = fmpz(1) << (bits+extra)
        numerator = fmpz(b*b) << (7*(bits+extra))
        floor = (numerator // (a*a)).root(7)
        if not a*a*floor**7 < numerator < a*a*(floor+1)**7:
            raise ArithmeticError("invalid seventh-root bracket")
        count, maximum, enough = fractions.certify_prefix(floor, denominator, target)
        if enough:
            return {"ratio": f"{b}/{a}", "precision_bits": bits+extra,
                    "common_terms": count, "max_term": maximum, "covered": True}
    raise ArithmeticError(f"unable to certify the needed convergents for {b}/{a}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=5000000,
                        help="exclude later starts at most 10 to this power")
    parser.add_argument("--ratio", choices=[f"{b}/{a}" for a,b in all_ratios()])
    parser.add_argument("--library", default=available_library())
    args = parser.parse_args()
    if args.digits < 1:
        parser.error("--digits must be positive")
    if not args.library:
        parser.error("no FLINT library found")
    fractions = ContinuedFractions(args.library)
    target = (fmpz(10)**args.digits+4)**2
    for a, b in all_ratios():
        if args.ratio is None or args.ratio == f"{b}/{a}":
            print(json.dumps(prove_branch(fractions, a, b, target)), flush=True)


if __name__ == "__main__":
    main()
