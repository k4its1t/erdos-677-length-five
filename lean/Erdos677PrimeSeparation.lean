import Std

/-!
Arithmetic of the prime witness in the analytic exclusion for Erdős 677.
The existence of primes with these residue conditions is proved in the note.
-/

namespace Erdos677PrimeSeparation

/-- The LCM of n+1, …, n+k. -/
def blockLcm (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (blockLcm n k).lcm (n + k + 1)

private theorem entry_dvd (n k i : Nat) (hi : 1 ≤ i) (hk : i ≤ k) :
    n + i ∣ blockLcm n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [blockLcm]
    by_cases endpoint : i = k + 1
    · subst i
      rw [Nat.add_assoc]
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

private theorem not_dvd_block {p n k : Nat} (hp : 1 < p)
    (prime : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (none : ∀ i, 1 ≤ i → i ≤ k → ¬ p ∣ n + i) : ¬ p ∣ blockLcm n k := by
  induction k with
  | zero =>
    intro divides
    have eq : p = 1 := Nat.dvd_one.mp (by simpa [blockLcm] using divides)
    omega
  | succ k ih =>
    intro divides
    have prev := ih (fun i hi hk => none i hi (by omega))
    have coprime : p.Coprime (blockLcm n k) := by
      change p.gcd (blockLcm n k) = 1
      rcases prime _ (Nat.gcd_dvd_left _ _) with one | same
      · exact one
      · exact False.elim (prev (same ▸ Nat.gcd_dvd_right p (blockLcm n k)))
    rw [blockLcm] at divides
    apply none (k + 1) (by omega) (by omega)
    rw [← Nat.add_assoc]
    exact coprime.dvd_of_dvd_mul_left
      (Nat.dvd_trans divides (Nat.lcm_dvd_mul _ _))

/-- A prime in (2k, 3k] whose starting residues lie in the witness
rectangle divides the later LCM and fails to divide the earlier one. -/
theorem prime_in_witness_rectangle {p n m k : Nat} (hp : 1 < p)
    (prime : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (rangeLow : 2 * k < p) (rangeHigh : p ≤ 3 * k)
    (early : 4 * (n % p) < p) (late : 3 * p < 4 * (m % p)) :
    ¬ blockLcm m k ∣ blockLcm n k := by
  have earlyAbsent : ∀ i, 1 ≤ i → i ≤ k → ¬ p ∣ n + i := by
    intro i hi hik divides
    have small : i < p := by omega
    have sumSmall : n % p + i < p := by omega
    have residue := Nat.mod_eq_zero_of_dvd divides
    rw [Nat.add_mod, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sumSmall] at residue
    omega
  have earlyLcm := not_dvd_block hp prime earlyAbsent
  let j := p - m % p
  have lateSmall : m % p < p := Nat.mod_lt _ (by omega)
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hjk : j ≤ k := by dsimp [j]; omega
  have hjp : j < p := by dsimp [j]; omega
  have sum : m % p + j = p := by dsimp [j]; omega
  have lateEntry : p ∣ m + j := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mod_eq_of_lt hjp, sum, Nat.mod_self]
  intro inclusion
  exact earlyLcm (Nat.dvd_trans (Nat.dvd_trans lateEntry (entry_dvd m k j hj hjk)) inclusion)

end Erdos677PrimeSeparation

#print axioms Erdos677PrimeSeparation.prime_in_witness_rectangle
