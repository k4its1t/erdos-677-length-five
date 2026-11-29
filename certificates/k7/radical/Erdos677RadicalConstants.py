"""Check the integer constants and list the 22 fixed gcd obstructions."""

from itertools import product
from math import gcd, lcm
import json


SHIFTS = (-4, -3, 0, 5)


def branches():
    return [(a, b) for a in range(1, 61) for b in range(a+1, 61)
            if 60 % (a*b) == 0 and gcd(a, b) == 1]


def gcd_bound(a, b):
    values = [abs(b*b*u**7 - a*a*v**7) for u, v in product(SHIFTS, repeat=2)
              if (u, v) != (0, 0)]
    assert all(values)
    return lcm(60, 30*(b**10-a**10), *values)


def verify():
    pairs = branches()
    assert len(pairs) == 22
    assert all(5*b >= 6*a for a, b in pairs)
    assert 26**7 * 25 < 25**7 * 36
    assert 8*19*15*11*7*3**2 > 60*4**7
    assert 115200**10 < 10**51
    assert 3**392 < 10**196
    assert 51*678+5*392 <= 10*3654
    assert 7*(392+1)-21 == 2730 and 4*679 == 2716
    assert 3*2730 < 10**4 and 195*(2730-2716) > 2716
    assert 3658*195 == 713310 and 7*713310+31 < 5_000_000
    assert 713310 + 7*1358 + 4 < 723000
    assert 26*679-45*392 == 14 and 14*5_000_000 > 45*723000
    assert 83*10000 - 150*5533 == 50 and 5_000_000 > 200*20000
    assert 2**126575 < 10**40000
    assert 7*(20000-5533) == 101269 and 101269-2*5533 == 90203
    assert 8**7*3600 < 10**10
    assert 448*5_000_000 > 45*(49_777_767+10)
    assert 8*11066 < 101269 and 3600 < 3**8
    assert 140*30*3600*3 < 10**8
    assert 1012690 - 11*90203 == 20457
    assert 49_777_767*20457 > 1012690*(1_000_000+9)
    assert 60*(7*3**6+35*3**4+42*3**2+7) < 500000
    assert 6*500000 < 2000**2 and 9*49+5*8 < 2*5*49
    assert 21 * 10**5 > 32 * 8**5
    assert (891001 * 561) < (1000000 * 500)
    assert 8 * 10**6 < 49_777_767
    bounds = [(a,b,gcd_bound(a,b)) for a,b in pairs]
    assert max(value for _,_,value in bounds) < 10**72
    return bounds


if __name__ == "__main__":
    for a,b,value in verify():
        print(json.dumps({"ratio":f"{b}/{a}","gcd_bound":value}))
