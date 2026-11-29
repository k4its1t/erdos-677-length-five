import Std

namespace Erdos677DiagonalDivisibility

def blockProduct (x : Int) : List Int → Int
  | [] => 1
  | i :: offsets => (x + i) * blockProduct x offsets

def centeredProduct (x : Int) : Int :=
  x * (x ^ 2 - 1) * (x ^ 2 - 4) * (x ^ 2 - 9)

theorem block_difference_dvd (x y : Int) (offsets : List Int) :
    y - x ∣ blockProduct y offsets - blockProduct x offsets := by
  induction offsets with
  | nil => simp [blockProduct]
  | cons i rest ih =>
      simp only [blockProduct]
      have split :
          (y + i) * blockProduct y rest - (x + i) * blockProduct x rest =
            (y - x) * blockProduct y rest +
              (x + i) * (blockProduct y rest - blockProduct x rest) := by
        grind only
      rw [split]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_refl _))
        (Int.dvd_mul_of_dvd_right ih)

theorem centered_is_block (x : Int) :
    centeredProduct x = blockProduct x [-3, -2, -1, 0, 1, 2, 3] := by
  simp only [blockProduct, centeredProduct]
  grind only

theorem centered_neg (x : Int) : centeredProduct (-x) = -centeredProduct x := by
  unfold centeredProduct
  grind only

theorem difference_dvd {a b x y : Int}
    (equation : a * centeredProduct y = b * centeredProduct x) :
    y - x ∣ (b - a) * centeredProduct x := by
  have difference : y - x ∣ centeredProduct y - centeredProduct x := by
    simpa only [centered_is_block] using block_difference_dvd x y [-3, -2, -1, 0, 1, 2, 3]
  rw [Int.sub_mul, ← equation, ← Int.mul_sub]
  exact Int.dvd_mul_of_dvd_right difference

theorem sum_dvd {a b x y : Int}
    (equation : a * centeredProduct y = b * centeredProduct x) :
    y + x ∣ (b + a) * centeredProduct x := by
  have reflected : a * centeredProduct y = (-b) * centeredProduct (-x) := by
    rw [centered_neg, equation]
    grind only
  have h := difference_dvd reflected
  have identify : (-b - a) * centeredProduct (-x) = (b + a) * centeredProduct x := by
    rw [centered_neg]
    grind only
  rwa [Int.sub_neg, identify] at h

private theorem zero_of_small_multiple {w z : Int}
    (large : 6 < w) (lower : -6 ≤ z) (upper : z ≤ 6) (h : w ∣ z) : z = 0 := by
  rcases Int.lt_trichotomy z 0 with negative | zero | positive
  · have impossible : w ≤ -z := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr h)
    omega
  · exact zero
  · have impossible : w ≤ z := Int.le_of_dvd positive h
    omega

theorem packet_on_diagonal {w x y i j : Int}
    (large : 6 < w) (ilo : -3 ≤ i) (ihi : i ≤ 3) (jlo : -3 ≤ j) (jhi : j ≤ 3)
    (hx : w ∣ x+i) (hy : w ∣ y+j) (difference : w ∣ y-x) : i = j := by
  have h : w ∣ (y+j)-(x+i)-(y-x) := Int.dvd_sub (Int.dvd_sub hy hx) difference
  have hEq : (y+j)-(x+i)-(y-x) = j-i := by omega
  rw [hEq] at h
  have zero := zero_of_small_multiple large (by omega) (by omega) h
  omega

theorem packet_on_antidiagonal {w x y i j : Int}
    (large : 6 < w) (ilo : -3 ≤ i) (ihi : i ≤ 3) (jlo : -3 ≤ j) (jhi : j ≤ 3)
    (hx : w ∣ x+i) (hy : w ∣ y+j) (sum : w ∣ y+x) : i+j = 0 := by
  have h : w ∣ (x+i)+(y+j)-(y+x) := Int.dvd_sub (Int.dvd_add hx hy) sum
  have hEq : (x+i)+(y+j)-(y+x) = i+j := by omega
  rw [hEq] at h
  exact zero_of_small_multiple large (by omega) (by omega) h

end Erdos677DiagonalDivisibility

#print axioms Erdos677DiagonalDivisibility.difference_dvd
#print axioms Erdos677DiagonalDivisibility.sum_dvd
#print axioms Erdos677DiagonalDivisibility.packet_on_diagonal
#print axioms Erdos677DiagonalDivisibility.packet_on_antidiagonal
