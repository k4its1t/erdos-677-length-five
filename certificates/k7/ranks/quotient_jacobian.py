"""Exact divisor class arithmetic on the genus-six quotient over F_p."""

from itertools import product

import numpy as np
from flint import fmpz_mod_poly_ctx, fmpz_poly, nmod_mat

from grid_logarithms import PRODUCT_POLY, ROOTS, invert_series


JET = 4
POINTS = [(i,j) for i,j in product(ROOTS, repeat=2) if (i,j) >= (-i,-j)]
POINT_INDEX = {point:index for index,point in enumerate(POINTS)}
ORIGIN = (0,0)
BASE_POINT = (1,0)


def canonical(point):
    return max(point, tuple(-x for x in point))


class QuotientJacobian:
    """Khuri–Makdisi spaces, evaluated on four jets at 25 rational points."""

    def __init__(self, a, b, p):
        self.p = p
        self.width = len(POINTS)*JET
        self.rank_d = 9
        self.random = np.random.default_rng(677)
        self.spaces = self.section_spaces(b*pow(a, -1, p) % p)
        self.base = [2 if x == 1 else 0 for x,y in POINTS]
        self.points = {}

    def section_spaces(self, ratio):
        field = fmpz_mod_poly_ctx(self.p)
        order = 2*JET
        x_series = {}
        y_series = {}
        for i in ROOTS:
            pol = PRODUCT_POLY(fmpz_poly([i, 1]))
            inverse = i + invert_series(field(pol.coeffs()), field, order)
            x_series[i] = inverse
            y_series[i] = field([int(inverse[j])*pow(ratio,j,self.p) for j in range(order)])
        powers = {(i,j): (
            [x_series[i].pow_trunc(k,order) for k in range(17)],
            [y_series[j].pow_trunc(k,order) for k in range(7)])
            for i,j in POINTS}
        spaces = {}
        for d in (1, 2, 3):
            basis = [(i,j) for i in range(4*d+1) for j in range(min(6,4*d-i)+1)
                     if (i+j)%2 == 0]
            values = []
            for i,j in basis:
                row = []
                for point in POINTS:
                    px, py = powers[point]
                    series = (px[i]*py[j]).truncate(order)
                    step = 2 if point == ORIGIN else 1
                    row.extend(int(series[k*step]) for k in range(JET))
                values.append(row)
            spaces[d] = np.asarray(values, dtype=np.int64)
            assert self.rank(spaces[d]) == 14*d - 5
        return spaces

    def mask(self, vanish):
        return [index*JET+k for index, mult in enumerate(vanish) for k in range(mult)]

    def matrix(self, rows):
        return nmod_mat(rows.shape[0], rows.shape[1], rows.ravel().tolist(), self.p)

    def rank(self, rows):
        return self.matrix(rows).rank()

    def kernel(self, constraints):
        matrix, dimension = self.matrix(constraints).nullspace()
        return np.asarray(matrix.tolist(), dtype=np.int64)[:, :dimension].T

    def products(self, left, right):
        x = left.reshape((-1, 1, len(POINTS), JET))
        y = right.reshape((1, -1, len(POINTS), JET))
        result = np.zeros((len(left), len(right), len(POINTS), JET), dtype=np.int64)
        for k in range(JET):
            result[:, :, :, k:] += x[:, :, :, k:k+1] * y[:, :, :, :JET-k]
        return result.reshape((-1, self.width)) % self.p

    def sample(self, vectors, count):
        if count >= len(vectors):
            return vectors
        combination = self.random.integers(0,self.p,size=(count,len(vectors)))
        return combination @ vectors % self.p

    def product_space(self, left, right, expected):
        for sample in (3, 5, len(left)):
            products = self.products(self.sample(left,sample), right)
            reduced, rank = self.matrix(products).rref()
            assert rank <= expected
            if rank == expected:
                return np.asarray(reduced.tolist()[:rank], dtype=np.int64)
        raise ArithmeticError("product space has smaller dimension than expected")

    def divide_space(self, ambient, multiplier, target, expected=None):
        dual = self.kernel(target).T
        sizes = (len(multiplier),) if expected is None else (2, 4, len(multiplier))
        for count in sizes:
            subset = self.sample(multiplier, count)
            products = self.products(subset, ambient)
            constraints = (products @ dual % self.p).reshape((len(subset),len(ambient),-1))
            constraints = constraints.transpose((0,2,1)).reshape((-1,len(ambient)))
            rules = self.kernel(constraints)
            assert expected is None or len(rules) >= expected
            if expected is None or len(rules) == expected:
                return rules @ ambient % self.p
        raise ArithmeticError("quotient space has larger dimension than expected")

    def point_class(self, point):
        point = canonical(point)
        if point not in self.points:
            vanish = self.base.copy()
            vanish[POINT_INDEX[BASE_POINT]] -= 1
            vanish[POINT_INDEX[point]] += 1
            ambient = self.spaces[2]
            equations = ambient[:,self.mask(vanish)].T
            basis = self.kernel(equations) @ ambient % self.p
            assert len(basis) == self.rank_d
            self.points[point] = basis
        return self.points[point]

    def negate(self, value):
        ambient = self.spaces[2]
        multiple = self.products(value[:1], ambient)
        return self.divide_space(ambient, value, multiple, self.rank_d)

    def addflip(self, left, right):
        product_space = self.product_space(left,right,23)
        sections = self.divide_space(self.spaces[3],self.spaces[1],product_space,self.rank_d)
        multiple = self.products(sections[:1], self.spaces[3])
        return self.divide_space(self.spaces[2], product_space, multiple,self.rank_d)

    def add(self, left, right):
        return self.negate(self.addflip(left,right))

    def multiple(self, value, number):
        if number <= 0:
            raise ValueError("positive scalar required")
        result = value
        for bit in bin(number)[3:]:
            result = self.add(result,result)
            if bit == "1":
                result = self.add(result,value)
        return result

    def is_zero(self, value):
        sections = self.divide_space(self.spaces[1],self.spaces[1],value)
        assert len(sections) in (0,1)
        return len(sections) == 1

    def sum_of_points(self, points):
        if not points:
            return self.point_class(BASE_POINT)
        result = self.point_class(points[0])
        for point in points[1:]:
            result = self.add(result,self.point_class(point))
        return result
