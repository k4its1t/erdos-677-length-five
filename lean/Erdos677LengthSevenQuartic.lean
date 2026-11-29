import Std

/-!
Integer identities and divisibility for the fourth-order approximation at
length seven. The real-variable bounds and continued-fraction computations
are proved and checked separately.
-/

namespace Erdos677LengthSevenQuartic

def centeredProduct (z : Int) : Int :=
  z * (z ^ 2 - 1) * (z ^ 2 - 4) * (z ^ 2 - 9)

def shiftedProduct (u : Int) : Int :=
  (u + 4) * (u + 3) ^ 2 * u ^ 2 * (u - 5) ^ 2

theorem shifted_square (z : Int) :
    centeredProduct z ^ 2 = shiftedProduct (z ^ 2 - 4) := by
  unfold centeredProduct shiftedProduct
  grind only

theorem first_moment_cancels :
    (-4 : Int) + 2 * (-3) + 2 * 0 + 2 * 5 = 0 := by decide

theorem squared_product_equation {a b x y : Int}
    (equality : a * centeredProduct y = b * centeredProduct x) :
    a ^ 2 * shiftedProduct (y ^ 2 - 4) =
      b ^ 2 * shiftedProduct (x ^ 2 - 4) := by
  rw [← shifted_square, ← shifted_square, ← Int.mul_pow, ← Int.mul_pow, equality]

private theorem divides_shifted_square {w : Nat} {z shift : Int}
    (hs : shift = 2 ∨ shift = -2) (divides : (w : Int) ∣ z + shift) :
    w ∣ (z ^ 2 - 4).natAbs := by
  have factor : (z + shift) * (z - shift) = z ^ 2 - 4 := by
    rcases hs with rfl | rfl <;> grind only
  have h : (w : Int) ∣ z ^ 2 - 4 := factor ▸ Int.dvd_mul_of_dvd_left divides
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h

private theorem coprime_product {a : Nat} {values : List Nat}
    (h : ∀ b ∈ values, a.Coprime b) : a.Coprime values.prod := by
  induction values with
  | nil => simp [Nat.Coprime]
  | cons b tail ih =>
    have head := h b (by simp)
    have rest := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simpa only [List.prod_cons] using head.mul_right rest

private theorem product_dvd {values : List Nat} {target : Nat}
    (coprime : values.Pairwise Nat.Coprime)
    (divides : ∀ w ∈ values, w ∣ target) : values.prod ∣ target := by
  induction values with
  | nil => simp
  | cons w tail ih =>
    obtain ⟨head, rest⟩ := List.pairwise_cons.mp coprime
    have left := divides w (by simp)
    have right := ih rest (fun b hb => divides b (List.mem_cons_of_mem _ hb))
    exact (coprime_product head).mul_dvd_of_dvd_of_dvd left right

/-- The product of packets on the offset pairs from {-2,2} divides the
common divisor of the two shifted squares. -/
theorem packet_product_dvd_shifted_gcd (weights : List Nat) (x y : Int)
    (coprime : weights.Pairwise Nat.Coprime)
    (first : ∀ w ∈ weights,
      ∃ shift : Int, (shift = 2 ∨ shift = -2) ∧ (w : Int) ∣ x + shift)
    (second : ∀ w ∈ weights,
      ∃ shift : Int, (shift = 2 ∨ shift = -2) ∧ (w : Int) ∣ y + shift) :
    weights.prod ∣ ((x ^ 2 - 4).natAbs).gcd ((y ^ 2 - 4).natAbs) := by
  apply Nat.dvd_gcd
  · apply product_dvd coprime
    intro w hw
    obtain ⟨shift, hs, divides⟩ := first w hw
    exact divides_shifted_square hs divides
  · apply product_dvd coprime
    intro w hw
    obtain ⟨shift, hs, divides⟩ := second w hw
    exact divides_shifted_square hs divides

theorem continued_fraction_constant {divisor next : Nat}
    (large : 2 ^ 32 ≤ divisor) (small : next < 2 ^ 55) :
    20 * (next + 2) < divisor ^ 2 := by
  have left : 20 * (next + 2) ≤ 20 * ((2 : Nat) ^ 55 + 2) :=
    Nat.mul_le_mul_left 20 (Nat.add_le_add_right (Nat.le_of_lt small) 2)
  have middle : 20 * ((2 : Nat) ^ 55 + 2) < ((2 : Nat) ^ 32) ^ 2 := by
    decide +kernel
  exact Nat.lt_of_le_of_lt left (Nat.lt_of_lt_of_le middle (Nat.pow_le_pow_left large 2))

end Erdos677LengthSevenQuartic

#print axioms Erdos677LengthSevenQuartic.squared_product_equation
#print axioms Erdos677LengthSevenQuartic.packet_product_dvd_shifted_gcd
#print axioms Erdos677LengthSevenQuartic.continued_fraction_constant
