import Std

/-!
An unbounded branch exclusion for Erdős problem 677.
For length nine the product ratio 8 cannot occur between increasing starts.
The proof uses integer cubic inequalities beyond center 30 and checks the
remaining finite prefix with the Lean kernel.
-/

namespace Erdos677LengthNineRatioEight

def prod9 (n : Nat) : Nat :=
  (n+1) * (n+2) * (n+3) * (n+4) * (n+5) * (n+6) * (n+7) * (n+8) * (n+9)

def centered (x : Int) : Int := x * (x^2-1) * (x^2-4) * (x^2-9) * (x^2-16)

private def cubic (x : Int) : Int := x^3 - 10*x

private theorem square_bounds {s : Int} (hs : 900 ≤ s) :
    (s^2 - 10*s - 10)^3 < s^2 * (s-1) * (s-4) * (s-9) * (s-16) ∧
    s^2 * (s-1) * (s-4) * (s-9) * (s-16) < (s^2 - 10*s - 8)^3 := by
  let w := s - 900
  have hw : 0 ≤ w := by dsimp [w]; omega
  have hw2 : 0 ≤ w^2 := Int.pow_nonneg hw
  have hw3 : 0 ≤ w^3 := Int.pow_nonneg hw
  have hw4 : 0 ≤ w^4 := Int.pow_nonneg hw
  have hlow : s^2 * (s-1) * (s-4) * (s-9) * (s-16) - (s^2 - 10*s - 10)^3 =
      3*w^4 + 10380*w^3 + 13449276*w^2 + 7733299800*w + 1664776261000 := by
    dsimp [w]
    grind only
  have hhigh : (s^2 - 10*s - 8)^3 - s^2 * (s-1) * (s-4) * (s-9) * (s-16) =
      3*w^4 + 11100*w^3 + 15387216*w^2 + 9471986880*w + 2184743231488 := by
    dsimp [w]
    grind only
  constructor <;> omega

private theorem centered_bounds {x : Int} (hx : 30 ≤ x) :
    (x * cubic x - 10)^3 < x^3 * centered x ∧ x^3 * centered x < (x * cubic x - 8)^3 := by
  have hs : 900 ≤ x^2 := by
    calc
      900 = (30 : Int) * 30 := by decide
      _ ≤ x*x := Int.mul_le_mul hx hx (by decide) (by omega)
      _ = x^2 := by grind only
  have ⟨hlo, hhi⟩ := square_bounds hs
  have hprod : x^3 * centered x = (x^2)^2 * (x^2-1) * (x^2-4) * (x^2-9) * (x^2-16) := by
    unfold centered
    grind only
  have hpoly : x * cubic x = (x^2)^2 - 10*(x^2) := by
    unfold cubic
    grind only
  rw [hprod, hpoly]
  exact ⟨hlo, hhi⟩

private theorem lt_of_cube_lt {a b : Int} (h : a^3 < b^3) : a < b := by
  apply Int.lt_of_not_ge
  intro hge
  have hn : 0 ≤ a^2 + a*b + b^2 := by
    have e : 2 * (a^2 + a*b + b^2) = (a+b)^2 + a^2 + b^2 := by grind only
    have h1 := Int.sq_nonneg (a+b)
    have h2 := Int.sq_nonneg a
    have h3 := Int.sq_nonneg b
    omega
  have h0 := Int.mul_nonneg (by omega : 0 ≤ a-b) hn
  have e : a^3 - b^3 = (a-b) * (a^2 + a*b + b^2) := by grind only
  omega

private theorem large_centers {x y : Int} (hx : 30 ≤ x) (hxy : x < y) :
    centered y ≠ 8 * centered x := by
  intro equal
  obtain ⟨hxlow, hxhigh⟩ := centered_bounds hx
  obtain ⟨hylow, hyhigh⟩ := centered_bounds (by omega : 30 ≤ y)
  have xpos : 0 < x^3 := Int.pow_pos (by omega)
  have ypos : 0 < 8*y^3 := Int.mul_pos (by decide) (Int.pow_pos (by omega))
  have hi := lt_of_cube_lt (calc
    (x * (y * cubic y - 10))^3 = x^3 * (y * cubic y - 10)^3 := by grind only
    _ < x^3 * (y^3 * centered y) := Int.mul_lt_mul_of_pos_left hylow xpos
    _ = (8*y^3) * (x^3 * centered x) := by rw [equal]; grind only
    _ < (8*y^3) * (x * cubic x - 8)^3 := Int.mul_lt_mul_of_pos_left hxhigh ypos
    _ = (2*y * (x * cubic x - 8))^3 := by grind only)
  have lo := lt_of_cube_lt (calc
    (2*y * (x * cubic x - 10))^3 = (8*y^3) * (x * cubic x - 10)^3 := by grind only
    _ < (8*y^3) * (x^3 * centered x) := Int.mul_lt_mul_of_pos_left hxlow ypos
    _ = x^3 * (y^3 * centered y) := by rw [equal]; grind only
    _ < x^3 * (y * cubic y - 8)^3 := Int.mul_lt_mul_of_pos_left hyhigh xpos
    _ = (x * (y * cubic y - 8))^3 := by grind only)
  let p := x*y
  have hp : 0 < p := Int.mul_pos (by omega) (by omega)
  have balanceHi : p * cubic y - 10*x < p * (2 * cubic x) - 16*y := by
    calc
      _ = x * (y * cubic y - 10) := by dsimp [p]; grind only
      _ < 2*y * (x * cubic x - 8) := hi
      _ = _ := by dsimp [p]; grind only
  have balanceLo : p * (2 * cubic x) - 20*y < p * cubic y - 8*x := by
    calc
      _ = 2*y * (x * cubic x - 10) := by dsimp [p]; grind only
      _ < x * (y * cubic y - 8) := lo
      _ = _ := by dsimp [p]; grind only
  have strict : cubic y < 2 * cubic x :=
    Int.lt_of_mul_lt_mul_left (by omega) (Int.le_of_lt hp)
  have hstep : p * (cubic y + 1) ≤ p * (2 * cubic x) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hp)
  rw [Int.mul_add, Int.mul_one] at hstep
  have hlarge : 20*y ≤ p := Int.mul_le_mul_of_nonneg_right (by omega : 20 ≤ x) (by omega)
  omega

private theorem prod9_mono {n m : Nat} (h : n ≤ m) : prod9 n ≤ prod9 m := by
  unfold prod9
  apply Nat.mul_le_mul _ (Nat.add_le_add_right h 9)
  apply Nat.mul_le_mul _ (Nat.add_le_add_right h 8)
  apply Nat.mul_le_mul _ (Nat.add_le_add_right h 7)
  apply Nat.mul_le_mul _ (Nat.add_le_add_right h 6)
  apply Nat.mul_le_mul _ (Nat.add_le_add_right h 5)
  apply Nat.mul_le_mul _ (Nat.add_le_add_right h 4)
  apply Nat.mul_le_mul _ (Nat.add_le_add_right h 3)
  exact Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.add_le_add_right h 2)

theorem center_identity (n : Nat) : (prod9 n : Int) = centered ((n : Int) + 5) := by
  unfold prod9 centered
  simp only [Int.natCast_mul, Int.natCast_add]
  grind only

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem small (n : Fin 25) (m : Fin 59) :
    n.val < m.val → prod9 m.val ≠ 8 * prod9 n.val := by
  revert n m
  decide +kernel

/-- The product ratio 8 is absent at length nine, even allowing overlap. -/
theorem no_product_ratio_eight {n m : Nat} (h : n < m) : prod9 m ≠ 8 * prod9 n := by
  intro equal
  by_cases hn : 25 ≤ n
  · have e : centered ((m : Int) + 5) = 8 * centered ((n : Int) + 5) := by
      have hcast := congrArg Int.ofNat equal
      change (prod9 m : Int) = ((8 * prod9 n : Nat) : Int) at hcast
      rw [Int.natCast_mul, center_identity m, center_identity n] at hcast
      exact hcast
    exact large_centers (by omega : (30 : Int) ≤ (n : Int) + 5) (by omega) e
  · have hl : 8 * prod9 n ≤ 8 * prod9 24 := Nat.mul_le_mul_left 8 (prod9_mono (by omega))
    have hc : 8 * prod9 24 < prod9 58 := by decide
    have hm : m < 59 := by
      apply Nat.lt_of_not_le
      intro hm
      have hu : prod9 58 ≤ prod9 m := prod9_mono (by omega)
      omega
    exact small ⟨n, by omega⟩ ⟨m, hm⟩ h equal

end Erdos677LengthNineRatioEight

#print axioms Erdos677LengthNineRatioEight.no_product_ratio_eight
