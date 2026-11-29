import Std

/-!
Discrete arithmetic for the line through the evaluation point in the
weighted determinant argument for Erdős Problem 677.
-/

namespace Erdos677QuantitativeSparsity

theorem on_line_dvd_late {r s early late : Nat}
    (coprime : r.Coprime s) (equation : r * early = s * late) : r ∣ late := by
  apply coprime.dvd_of_dvd_mul_left
  exact ⟨early, equation.symm⟩

private theorem multiple_gap {r m i j : Nat} (order : i < j)
    (first : r ∣ m + i) (second : r ∣ m + j) : r ≤ j - i := by
  have diff : (m + j) - (m + i) = j - i := by omega
  have divides : r ∣ j - i := diff ▸ Nat.dvd_sub second first
  exact Nat.le_of_dvd (by omega) divides

/-- In a sorted list of distinct offsets for multiples of r, each step
uses r units of the available span. -/
theorem sorted_multiples_span {r m lo hi : Nat}
    (positions : List Nat) (sorted : positions.Pairwise (· < ·))
    (inside : ∀ j ∈ positions, lo ≤ j ∧ j ≤ hi ∧ r ∣ m + j) :
    r * (positions.length - 1) ≤ hi - lo := by
  induction positions generalizing lo hi with
  | nil => simp
  | cons i rest ih =>
    cases rest with
    | nil => simp
    | cons j tail =>
      rcases List.pairwise_cons.mp sorted with ⟨head, sortedRest⟩
      rcases List.pairwise_cons.mp sortedRest with ⟨headRest, _⟩
      obtain ⟨ilo, _, hiDvd⟩ := inside i (by simp)
      obtain ⟨_, jhi, hjDvd⟩ := inside j (by simp)
      have ij : i < j := head j (by simp)
      have gap := multiple_gap ij hiDvd hjDvd
      have suffix : r * ((j :: tail).length - 1) ≤ hi - j := by
        apply ih sortedRest
        intro x mem
        obtain ⟨_, hhi, hxDvd⟩ := inside x (List.mem_cons_of_mem i mem)
        have lower : j ≤ x := by
          rcases List.mem_cons.mp mem with rfl | htail
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (headRest x htail)
        exact ⟨lower, hhi, hxDvd⟩
      simp only [List.length_cons, Nat.add_sub_cancel] at suffix ⊢
      rw [Nat.mul_add, Nat.mul_one]
      omega

theorem sorted_multiples_count {r m lo hi : Nat} (hr : 0 < r)
    (positions : List Nat) (sorted : positions.Pairwise (· < ·))
    (inside : ∀ j ∈ positions, lo ≤ j ∧ j ≤ hi ∧ r ∣ m + j) :
    positions.length ≤ 1 + (hi - lo) / r := by
  have span := sorted_multiples_span positions sorted inside
  have count : positions.length - 1 ≤ (hi - lo) / r := by
    apply (Nat.le_div_iff_mul_le hr).2
    rw [Nat.mul_comm]
    exact span
  omega

/-- With a zero projection inside the grid, every other projection lies
between the opposite bounds `-2rk` and `2rk`. -/
theorem projection_bounds_of_zero {n m r s k i j i₀ j₀ : Int}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (sr : s ≤ r)
    (hi : 0 ≤ i ∧ i ≤ k) (hj : 0 ≤ j ∧ j ≤ k)
    (hi₀ : 0 ≤ i₀ ∧ i₀ ≤ k) (hj₀ : 0 ≤ j₀ ∧ j₀ ≤ k)
    (zero : r * (n + i₀) = s * (m + j₀)) :
    -(2 * r * k) ≤ r * (n + i) - s * (m + j) ∧
      r * (n + i) - s * (m + j) ≤ 2 * r * k := by
  have hk : 0 ≤ k := by omega
  have rk₀ : r * (-k) ≤ r * (i - i₀) := Int.mul_le_mul_of_nonneg_left (by omega) hr
  have rk₁ : r * (i - i₀) ≤ r * k := Int.mul_le_mul_of_nonneg_left (by omega) hr
  have sk₀ : s * (-k) ≤ s * (j - j₀) := Int.mul_le_mul_of_nonneg_left (by omega) hs
  have sk₁ : s * (j - j₀) ≤ s * k := Int.mul_le_mul_of_nonneg_left (by omega) hs
  have compare : s * k ≤ r * k := Int.mul_le_mul_of_nonneg_right sr hk
  have rewriteProjection :
      r * (n + i) - s * (m + j) = r * (i - i₀) - s * (j - j₀) := by
    simp only [Int.mul_add, Int.mul_sub] at zero ⊢
    omega
  have double : 2 * r * k = r * k + r * k := by
    rw [Int.mul_assoc, Int.two_mul]
  rw [rewriteProjection, double]
  simp only [Int.mul_neg] at rk₀ sk₀
  omega

end Erdos677QuantitativeSparsity

#print axioms Erdos677QuantitativeSparsity.sorted_multiples_count
#print axioms Erdos677QuantitativeSparsity.projection_bounds_of_zero
