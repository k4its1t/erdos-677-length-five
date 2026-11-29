import Std

/-!
Arithmetic certificates for the genus-two curves for Erdős problem 677, length five.
The finite data are checked by the Lean kernel. The deductions about Jacobians use
Coleman's bound, Howe–Zhu's criterion, and reduction of endomorphisms externally.
-/

namespace Erdos677CurveArithmetic

def sextic (a b u v : Int) : Int :=
  9 * a ^ 2 * u ^ 6 + 16 * a * b * u ^ 5 * v - 50 * a * b * u ^ 3 * v ^ 3 +
    16 * a * b * u * v ^ 5 + 9 * b ^ 2 * v ^ 6

theorem discriminant_identity (a b u v : Int) :
    25 * (a * u ^ 3 - b * v ^ 3) ^ 2 -
      16 * (a * u ^ 5 - b * v ^ 5) * (a * u - b * v) = sextic a b u v := by
  unfold sextic
  grind only

def cubicReal (u v : Int) : Int := 27 * u ^ 3 + 32 * u ^ 2 * v - 56 * u * v ^ 2 - 4 * v ^ 3
def cubicImag (u v : Int) : Int := -20 * u ^ 2 * v + 8 * u * v ^ 2 + 16 * v ^ 3

theorem norm_factorization (u v : Int) :
    cubicReal u v ^ 2 + 5 * cubicImag u v ^ 2 = 9 * sextic 3 4 u v := by
  unfold cubicReal cubicImag sextic
  grind only

theorem cubic_bezout (u v : Int) :
    v * (80 * u + 108 * v) * cubicReal u v +
      (108 * u ^ 2 + 317 * u * v + 162 * v ^ 2) * cubicImag u v = 2160 * v ^ 5 := by
  unfold cubicReal cubicImag
  grind only

def centered (x : Int) : Int := x ^ 5 - 5 * x ^ 3 + 4 * x

theorem scale_quadratic {a b g u v : Int} (hg : g ≠ 0)
    (h : a * centered (g * u) = b * centered (g * v)) :
    g ^ 4 * (a * u ^ 5 - b * v ^ 5) - 5 * g ^ 2 * (a * u ^ 3 - b * v ^ 3) +
      4 * (a * u - b * v) = 0 := by
  have hzero : g * (g ^ 4 * (a * u ^ 5 - b * v ^ 5) -
      5 * g ^ 2 * (a * u ^ 3 - b * v ^ 3) + 4 * (a * u - b * v)) = 0 := by
    calc
      _ = a * centered (g * u) - b * centered (g * v) := by unfold centered; grind only
      _ = 0 := by omega
  exact (Int.mul_eq_zero.mp hzero).resolve_left hg

theorem scale_dvd {a b g u v : Int} (hg : g ≠ 0)
    (h : a * centered (g * u) = b * centered (g * v)) : g ^ 2 ∣ 4 * (b * v - a * u) := by
  refine ⟨g ^ 2 * (a * u ^ 5 - b * v ^ 5) - 5 * (a * u ^ 3 - b * v ^ 3), ?_⟩
  have eqn := scale_quadratic hg h
  have regroup : g ^ 2 * (g ^ 2 * (a * u ^ 5 - b * v ^ 5) - 5 * (a * u ^ 3 - b * v ^ 3)) =
      g ^ 4 * (a * u ^ 5 - b * v ^ 5) - 5 * g ^ 2 * (a * u ^ 3 - b * v ^ 3) := by grind only
  rw [regroup]
  omega

theorem direction_on_curve {a b g u v : Int} (hg : g ≠ 0)
    (h : a * centered (g * u) = b * centered (g * v)) : ∃ w : Int, w ^ 2 = sextic a b u v := by
  let A := a * u ^ 5 - b * v ^ 5
  let B := a * u ^ 3 - b * v ^ 3
  let C := a * u - b * v
  have hq : g ^ 4 * A - 5 * g ^ 2 * B + 4 * C = 0 := scale_quadratic hg h
  refine ⟨2 * g ^ 2 * A - 5 * B, ?_⟩
  calc
    _ = 4 * A * (g ^ 4 * A - 5 * g ^ 2 * B + 4 * C) + (25 * B ^ 2 - 16 * A * C) := by grind only
    _ = 25 * B ^ 2 - 16 * A * C := by rw [hq]; simp
    _ = _ := discriminant_identity a b u v

theorem denominator_numerics {x v : Nat} (hx : 10 ^ 30 < x) (hv : x ^ 2 < 44 * v ^ 3) :
    28000000000000000000 < v := by
  apply Nat.lt_of_not_le
  intro h
  have hlow := Nat.pow_le_pow_left (Nat.le_of_lt hx) 2
  have hhigh := Nat.mul_le_mul_left 44 (Nat.pow_le_pow_left h 3)
  have impossible : (10 ^ 30 : Nat) ^ 2 ≤ 44 * 28000000000000000000 ^ 3 :=
    Nat.le_trans hlow (Nat.le_trans (Nat.le_of_lt hv) hhigh)
  exact (by decide : ¬ ((10 ^ 30 : Nat) ^ 2 ≤ 44 * 28000000000000000000 ^ 3)) impossible

theorem denominator_required {a b g u v : Nat} (ha : 0 < a) (hb : b ≤ 12) (hg : 0 < g)
    (hv : 0 < v) (huv : v < u) (hw : (a : Int) * u < (b : Int) * v)
    (hx : 10 ^ 30 < g * v) (h : (a : Int) * centered ((g : Int) * u) =
      (b : Int) * centered ((g : Int) * v)) : 28000000000000000000 < v := by
  have hd := scale_dvd (by omega : (g : Int) ≠ 0) h
  have hleft := Int.le_of_dvd (by omega : 0 < 4 * ((b : Int) * v - (a : Int) * u)) hd
  have hright : (b : Int) * v ≤ 12 * (v : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hmiddle : (u : Int) ≤ (a : Int) * u := by
    simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right
      (by omega : (1 : Int) ≤ (a : Int)) (Int.natCast_nonneg u)
  have hsq : (g : Int) ^ 2 < 44 * (v : Int) := by omega
  have hpow : 0 < (v : Int) ^ 2 := Int.pow_pos (by omega)
  have hstrong : ((g : Int) * v) ^ 2 < 44 * (v : Int) ^ 3 := by
    calc
      _ = (g : Int) ^ 2 * (v : Int) ^ 2 := by grind only
      _ < (44 * (v : Int)) * (v : Int) ^ 2 := Int.mul_lt_mul_of_pos_right hsq hpow
      _ = _ := by grind only
  exact denominator_numerics hx (Int.ofNat_lt.mp (by simpa using hstrong))

private def coefficients (a b : Int) : List Int :=
  [9 * b ^ 2, 16 * a * b, 0, -50 * a * b, 0, 16 * a * b, 9 * a ^ 2]

private def coeff (f : List Int) (i : Nat) : Int := f[i]?.getD 0

private def convolution (f g : List Int) (i : Nat) : Int :=
  ((List.range (i + 1)).map fun j => coeff f j * coeff g (i - j)).sum

private def primeTest (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p - 2)).all fun d => decide (p % d ≠ 0)

structure GoodPrime where
  p : Nat
  bezoutF : List Int
  bezoutDeriv : List Int

private def checkGood (a b : Int) (r : GoodPrime) : Bool :=
  let p : Int := r.p
  let f := coefficients a b
  let df := (List.range 6).map fun (i : Nat) => (Int.ofNat (i + 1)) * coeff f (i + 1)
  primeTest r.p && decide (4 < r.p ∧ coeff f 6 % p ≠ 0 ∧ r.bezoutF.length ≤ 5 ∧
    r.bezoutDeriv.length ≤ 6) &&
    (List.range 11).all fun i => decide
      ((convolution f r.bezoutF i + convolution df r.bezoutDeriv i) % p = if i = 0 then 1 else 0)

private def rootsSquared (p : Nat) (t : Int) : Nat :=
  if t % p = 0 then 1
  else if (List.range p).any (fun r => decide (((r : Int) ^ 2 - t) % p = 0)) then 2 else 0

private def countFp (a b : Int) (p : Nat) : Nat :=
  2 + ((List.range p).map fun (u : Nat) => rootsSquared p (sextic a b (u : Int) 1)).sum

private def countFp2 (a b : Int) (p : Nat) (d : Int) : Nat :=
  let weights := ((List.range' 1 (p - 1)).foldl
    (fun (table : Array Nat) u => table.set! (u * u % p) 2) (Array.replicate p 0)).set! 0 1
  -- Conjugation matches j and -j. On the base line every nonzero value is a square.
  2 + ((List.range p).map fun (i : Nat) =>
    let base := if sextic a b i 1 % p = 0 then 1 else 2
    let nonbase := ((List.range' 1 ((p - 1) / 2)).map fun (j : Nat) =>
      let (r, s) := (coefficients a b).foldr (fun c (r, s) =>
        ((r * i + d * s * j + c) % p, (r * j + s * i) % p)) ((0 : Int), (0 : Int))
      weights[(((r ^ 2 - d * s ^ 2) % p).toNat)]!).sum
    base + 2 * nonbase).sum

private def checkQPoints (a b : Int) (points : List (Int × Nat × Nat)) : Bool :=
  decide (0 < a ∧ ((points.map fun (u, v, _) => (u, v)).Nodup)) &&
    points.all fun (u, v, w) => decide
      (0 < v ∧ 0 < w ∧ Nat.gcd u.natAbs v = 1 ∧ sextic a b u v = (w : Int) ^ 2)

-- Check all monic linear or quadratic factors of a reciprocal Frobenius quartic modulo l.
private def quarticIrred (p : Nat) (c e : Int) (l : Nat) : Bool :=
  let k : Int := p
  primeTest l && (List.range l).all (fun i =>
    let i : Int := i
    decide ((i ^ 4 + c * i ^ 3 + e * i ^ 2 + k * c * i + k ^ 2) % l ≠ 0)) &&
    (List.range l).all fun i => (List.range l).all fun j =>
      let i : Int := i
      let j : Int := j
      let s := c - i
      let t := e - i * s - j
      decide ((i * t + j * s - k * c) % l ≠ 0 ∨ (j * t - k ^ 2) % l ≠ 0)

structure FrobeniusData where
  good : GoodPrime
  nonsquare : Int
  nFp : Nat
  nFp2 : Nat
  c : Int
  e : Int
  realRadicand : Nat
  squareFactor : Nat
  testPrime : Nat

private def checkFrobenius (a b : Int) (r : FrobeniusData) : Bool :=
  let p := r.good.p
  let c := r.c
  let e := r.e
  checkGood a b r.good && decide (rootsSquared p r.nonsquare = 0 ∧ countFp a b p = r.nFp ∧
    countFp2 a b p r.nonsquare = r.nFp2 ∧ c = (r.nFp : Int) - p - 1 ∧
    2 * e = (r.nFp2 : Int) - (p : Int) ^ 2 - 1 + c ^ 2 ∧ e % p ≠ 0 ∧ c ≠ 0 ∧
    c ^ 2 ≠ p + e ∧ c ^ 2 ≠ 2 * e ∧ c ^ 2 ≠ 3 * e - 3 * p ∧
    c ^ 2 - 4 * e + 8 * p = (r.realRadicand : Int) * (r.squareFactor : Int) ^ 2 ∧
    1 < r.realRadicand ∧ 0 < r.squareFactor) && quarticIrred p c e r.testPrime &&
    (List.range' 2 (r.realRadicand - 1)).all fun i => decide (r.realRadicand % (i ^ 2) ≠ 0)

structure CurveData where
  a : Int
  b : Int
  rankPrime : GoodPrime
  rankFp : Nat
  points : List (Int × Nat × Nat)
  reductionOne : FrobeniusData
  reductionTwo : FrobeniusData

def data : List CurveData := [
  ⟨3, 4, ⟨11, [2,5,1,9,8], [2,8,2,2,8,6]⟩, 20,
    [(-2,1,60),(-1,1,21),(0,1,12),(1,1,3),(2,1,84),(6,1,2268),(-1,2,87),(1,2,105),
      (4,3,420),(-14,5,17124),(-4,7,4020)],
    ⟨⟨19, [2,18,2,1,15], [18,13,2,9,6,7]⟩, 2, 24, 418, 4, 36, 6, 2, 17⟩,
    ⟨⟨29, [20,7,6,0,17], [6,11,23,11,28,2]⟩, 2, 32, 778, 2, -30, 89, 2, 3⟩⟩,
  ⟨2, 3, ⟨7, [6,2,2,5,3], [1,5,0,1,4,3]⟩, 16,
    [(-2,1,39),(-1,1,15),(0,1,9),(1,1,3),(2,1,57),(-1,2,66),(1,2,78),(3,2,150),(-5,4,1266)],
    ⟨⟨11, [0,4,2,2,3], [7,9,7,3,8,5]⟩, 2, 17, 127, 5, 15, 53, 1, 2⟩,
    ⟨⟨19, [3,8,15,11,5], [5,14,9,16,8,15]⟩, 2, 29, 381, 9, 50, 33, 1, 5⟩⟩,
  ⟨1, 2, ⟨7, [3,6,1,1,5], [3,6,0,4,5,5]⟩, 16,
    [(-4,1,102),(-2,1,18),(-1,1,9),(0,1,6),(1,1,3),(2,1,30),(-1,2,45),(1,2,51),(8,7,822)],
    ⟨⟨13, [11,10,2,0,3], [10,7,10,7,5,6]⟩, 2, 21, 187, 7, 33, 21, 1, 2⟩,
    ⟨⟨17, [6,9,14,16,10], [14,3,13,0,6,4]⟩, 3, 22, 294, 4, 10, 7, 4, 5⟩⟩,
  ⟨1, 3, ⟨7, [0,5,6,2,1], [6,6,0,4,6,1]⟩, 16,
    [(-5,1,96),(-2,1,15),(-1,1,12),(0,1,9),(1,1,6),(2,1,33),(3,1,120),(-1,2,69),
      (1,2,75),(1,5,1182)],
    ⟨⟨11, [0,0,4,9], [3,0,9,9,4]⟩, 2, 17, 127, 5, 15, 53, 1, 2⟩,
    ⟨⟨17, [5,2,15,5,2], [10,15,8,0,8,11]⟩, 3, 26, 300, 8, 37, 13, 2, 7⟩⟩,
  ⟨1, 4, ⟨7, [0,2,6,5,1], [1,6,0,4,1,1]⟩, 16,
    [(-2,1,12),(-1,1,15),(0,1,12),(1,1,9),(2,1,36),(4,1,300),(-1,2,93),(1,2,99),(2,7,4308)],
    ⟨⟨11, [0,6,8,3,1], [5,3,5,1,1,9]⟩, 2, 17, 127, 5, 15, 53, 1, 2⟩,
    ⟨⟨19, [17,0,2,13,2], [6,2,9,5,6,6]⟩, 2, 24, 418, 4, 36, 6, 2, 17⟩⟩,
  ⟨1, 6, ⟨11, [7,10,9,7,6], [4,6,4,7,5,10]⟩, 20,
    [(-2,1,6),(-1,1,21),(0,1,18),(1,1,15),(2,1,42),(6,1,1050),(10,1,4278),(-1,2,141),
      (1,2,147),(4,3,378),(7,5,1851),(-10,7,8166),(-3,10,17409)],
    ⟨⟨13, [10,2,10,5,3], [10,6,6,7,12,6]⟩, 2, 21, 187, 7, 33, 21, 1, 2⟩,
    ⟨⟨17, [2,8,7,14,12], [3,5,5,1,13,15]⟩, 3, 26, 300, 8, 37, 13, 2, 7⟩⟩,
  ⟨1, 12, ⟨7, [3,1,1,6,5], [4,6,0,4,2,5]⟩, 16,
    [(-2,1,12),(-1,1,39),(0,1,36),(1,1,33),(2,1,60),(4,1,444),(-1,2,285),(1,2,291),(-1,7,12225)],
    ⟨⟨19, [14,18,14,17,18], [1,7,18,2,15,16]⟩, 2, 29, 381, 9, 50, 33, 1, 5⟩,
    ⟨⟨31, [28,21,21,3,17], [23,24,18,0,21,23]⟩, 3, 40, 972, 8, 37, 41, 2, 3⟩⟩]

private def checkRankData (r : CurveData) : Bool :=
  checkGood r.a r.b r.rankPrime && checkQPoints r.a r.b r.points &&
    decide (countFp r.a r.b r.rankPrime.p = r.rankFp ∧ r.rankFp + 2 < 2 + 2 * r.points.length)

private def checkEndData (r : CurveData) : Bool :=
  checkFrobenius r.a r.b r.reductionOne && checkFrobenius r.a r.b r.reductionTwo &&
    decide (r.reductionOne.realRadicand ≠ r.reductionTwo.realRadicand)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rank_data_verified : data.all checkRankData = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem endomorphism_data_verified : data.all checkEndData = true := by
  decide +kernel

end Erdos677CurveArithmetic

#print axioms Erdos677CurveArithmetic.direction_on_curve
#print axioms Erdos677CurveArithmetic.denominator_required
#print axioms Erdos677CurveArithmetic.rank_data_verified
#print axioms Erdos677CurveArithmetic.endomorphism_data_verified
