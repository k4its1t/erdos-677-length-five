import Std

/-!
Rational spacing and denominator bounds used in the short-block reduction
for Erdős problem 677. The analytic estimates are in the accompanying note.
-/

namespace Erdos677Farey

/-- The denominator of the reduced ratio still divides the later entry. -/
theorem den_dvd {a b : Nat} (hb : 0 < b) : (mkRat (a : Int) b).den ∣ b := by
  rw [← Rat.normalize_eq_mkRat (Nat.ne_of_gt hb), Rat.den_normalize, Int.natAbs_natCast]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a b)

/-- A divisor common to two entries bounds the reduced denominator of their ratio. -/
theorem den_le_of_common_divisor {a b q : Nat} (hb : 0 < b) (hq : 0 < q)
    (haq : q ∣ a) (hbq : q ∣ b) : (mkRat (a : Int) b).den ≤ b / q := by
  have hg : q ≤ a.gcd b :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a hb) (Nat.dvd_gcd haq hbq)
  rw [← Rat.normalize_eq_mkRat (Nat.ne_of_gt hb), Rat.den_normalize]
  simpa only [Int.natAbs_natCast] using Nat.div_le_div_left (a := b) hg hq

/-- A pair of different rationals with denominators at most `Q` has gap at least `1/Q²`. -/
theorem spacing {u v : Rat} {Q : Nat} (h : u < v)
    (hu : u.den ≤ Q) (hv : v.den ≤ Q) :
    u + 1 / ((Q : Rat) ^ 2) ≤ v := by
  let d : Nat := v.den * u.den
  have hdp : 0 < d := Nat.mul_pos v.den_pos u.den_pos
  have hdQ : (d : Rat) ≤ (Q : Rat) ^ 2 := by
    rw [← Rat.natCast_pow, Rat.natCast_le_natCast, Nat.pow_two]
    exact Nat.mul_le_mul hv hu
  have hQ : 0 < (Q : Rat) ^ 2 :=
    Rat.pow_pos (Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le v.den_pos hv))
  have hfrac : 0 ≤ (1 : Rat) / (Q : Rat) ^ 2 := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr hQ))
  have hscaled : (1 : Rat) / (Q : Rat) ^ 2 * d ≤ 1 := by
    calc
      _ ≤ (1 : Rat) / (Q : Rat) ^ 2 * (Q : Rat) ^ 2 :=
        Rat.mul_le_mul_of_nonneg_left hdQ hfrac
      _ = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hQ)
  have hdet : (1 : Rat) ≤ ((v.num * u.den - u.num * v.den : Int) : Rat) := by
    change ((1 : Int) : Rat) ≤ ((v.num * u.den - u.num * v.den : Int) : Rat)
    apply Rat.intCast_le_intCast.mpr
    have := (Rat.lt_iff u v).mp h
    omega
  rw [Rat.add_comm u]
  apply Rat.le_sub_iff.mp
  rw [Rat.sub_def', Rat.mkRat_eq_div]
  change (1 : Rat) / (Q : Rat) ^ 2 ≤ ((v.num * u.den - u.num * v.den : Int) : Rat) / d
  apply Rat.le_of_mul_le_mul_right (c := (d : Rat)) _ (Rat.natCast_pos.mpr hdp)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hdp))]
  exact Rat.le_trans hscaled hdet

private theorem length_of_spaced_list {delta lo hi : Rat} (values : List Rat)
    (hInterval : lo ≤ hi)
    (hGap : values.Pairwise fun x y => x + delta ≤ y)
    (hBounds : ∀ x ∈ values, lo ≤ x ∧ x ≤ hi) :
    lo + ((values.length - 1 : Nat) : Rat) * delta ≤ hi := by
  induction values generalizing lo with
  | nil => simpa [Rat.zero_mul, Rat.add_zero] using hInterval
  | cons x tail ih =>
    have first := hBounds x (by simp)
    cases tail with
    | nil => simpa [Rat.zero_mul, Rat.add_zero] using hInterval
    | cons y tail =>
      rw [List.pairwise_cons] at hGap
      have hy : x + delta ≤ hi := Rat.le_trans (hGap.1 y (by simp)) (hBounds y (by simp)).2
      have hTail := ih (lo := x + delta) hy hGap.2 (fun z hz =>
        ⟨hGap.1 z hz, (hBounds z (by simp [hz])).2⟩)
      have hStep : lo + delta ≤ x + delta := Rat.add_le_add_right.mpr first.1
      have hAll := Rat.le_trans (Rat.add_le_add_right.mpr hStep) hTail
      simp only [List.length_cons, Nat.add_sub_cancel] at hAll ⊢
      rw [Rat.natCast_add, Rat.add_mul, Rat.add_comm ((tail.length : Rat) * delta)]
      simpa only [Rat.add_assoc, Rat.natCast_ofNat, Rat.one_mul] using hAll

/-- The exact Farey count in an interval, expressed as a bound on the number of gaps. -/
theorem count {lo hi : Rat} {Q : Nat} (values : List Rat) (hInterval : lo ≤ hi)
    (hOrder : values.Pairwise (· < ·))
    (hBounds : ∀ x ∈ values, lo ≤ x ∧ x ≤ hi ∧ x.den ≤ Q) :
    lo + ((values.length - 1 : Nat) : Rat) * (1 / ((Q : Rat) ^ 2)) ≤ hi := by
  apply length_of_spaced_list values hInterval
  · exact hOrder.imp_of_mem fun hx hy hxy => spacing hxy (hBounds _ hx).2.2 (hBounds _ hy).2.2
  · exact fun x hx => ⟨(hBounds x hx).1, (hBounds x hx).2.1⟩

end Erdos677Farey

namespace Erdos677LengthSixLocal

def product (n : Int) : Int :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)

def defect (n : Int) : Int :=
  (if n % 4 ≥ 2 then 24 else 12) * (if n % 5 = 4 then 5 else 1)

def Ratios (a b : Int) : Prop :=
  (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 5) ∨ (a = 1 ∧ b = 5) ∨ (a = 1 ∧ b = 10)

private theorem integer_witness {a b : Int} (h : Ratios a b) :
    ∃ x y : Int, -6 ≤ x ∧ x ≤ 6 ∧ -6 ≤ y ∧ y ≤ 6 ∧
      a * defect y = b * defect x ∧ a * product y = b * product x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨5, 6, by decide⟩
  · exact ⟨3, 4, by decide⟩
  · exact ⟨-5, -1, by decide⟩
  · exact ⟨-4, -1, by decide⟩

private theorem lift_mod {x y d q : Int} (hq : q ∣ d) (h : x % d = y % d) :
    x % q = y % q := by
  simpa only [Int.emod_emod_of_dvd _ hq] using congrArg (· % q) h

private theorem weight_mod {n t c q : Int} (h : n % q = t % q) :
    (c * product n) % q = (c * product t) % q := by
  have add (i : Int) : (n + i) % q = (t + i) % q := by
    rw [Int.add_emod n i q, Int.add_emod t i q, h]
  have mul {a b x y : Int} (ha : a % q = x % q) (hb : b % q = y % q) :
      (a * b) % q = (x * y) % q := by
    rw [Int.mul_emod a b q, Int.mul_emod x y q, ha, hb]
  unfold product
  exact mul rfl (mul (mul (mul (mul (mul (add 1) (add 2)) (add 3)) (add 4)) (add 5)) (add 6))

/-- Every one of the four length-six product identities has candidates
with arbitrarily large disjoint starts modulo every positive modulus. -/
theorem all_moduli {a b : Int} (h : Ratios a b) (q bound : Int)
    (hq : 0 < q) (hb : 0 ≤ bound) :
    ∃ n m : Int, bound ≤ n ∧ n + 6 ≤ m ∧
      a * defect m = b * defect n ∧ (a * product m) % q = (b * product n) % q := by
  obtain ⟨x, y, hxlo, hxhi, hylo, _, hD, hP⟩ := integer_witness h
  let step := 20 * q
  let t := bound + 10
  let n := x + t * step
  let m := y + (t + t) * step
  have hstep : 20 ≤ step := by dsimp [step]; omega
  have ht : 0 ≤ t := by dsimp [t]; omega
  have hsize : 20 * t ≤ t * step := by
    rw [Int.mul_comm 20]
    exact Int.mul_le_mul_of_nonneg_left hstep ht
  have hn : bound ≤ n := by dsimp [n, t] at *; omega
  have hm : n + 6 ≤ m := by
    change x + t * step + 6 ≤ y + (t + t) * step
    rw [Int.add_mul t t step]
    have htmin : 10 ≤ t := by dsimp [t]; omega
    omega
  have hnmod : n % step = x % step := Int.add_mul_emod_self_right ..
  have hmmod : m % step = y % step := Int.add_mul_emod_self_right ..
  have h4 : (4 : Int) ∣ step := ⟨5 * q, by dsimp [step]; omega⟩
  have h5 : (5 : Int) ∣ step := ⟨4 * q, by dsimp [step]; omega⟩
  have hqstep : q ∣ step := ⟨20, Int.mul_comm ..⟩
  refine ⟨n, m, hn, hm, ?_, ?_⟩
  · simpa only [defect, lift_mod h4 hnmod, lift_mod h5 hnmod,
      lift_mod h4 hmmod, lift_mod h5 hmmod] using hD
  · rw [weight_mod (lift_mod hqstep hmmod), weight_mod (lift_mod hqstep hnmod), hP]

end Erdos677LengthSixLocal

#print axioms Erdos677Farey.den_dvd
#print axioms Erdos677Farey.den_le_of_common_divisor
#print axioms Erdos677Farey.spacing
#print axioms Erdos677Farey.count
#print axioms Erdos677LengthSixLocal.all_moduli
