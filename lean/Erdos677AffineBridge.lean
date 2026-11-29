import Std

/-!
The affine divisibility bridge for Erdős problem 677.

The block-LCM and gcd lemmas below come from the earlier uniform-slope
proof. The coefficients r and s in the new results are arbitrary and
need not be the ratio of an actual pair of block entries.
-/

namespace Erdos677AffineBridge

/-- The LCM of the positive integers `n+1, ..., n+k`. -/
def blockLcm (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (blockLcm n k).lcm (n+k+1)

private theorem block_pos (n k : Nat) : 0 < blockLcm n k := by
  induction k with
  | zero => simp [blockLcm]
  | succ k ih => exact Nat.lcm_pos ih (by omega)

private theorem entry_dvd (n k j : Nat) (hj : 1 ≤ j) (hk : j ≤ k) : n+j ∣ blockLcm n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [blockLcm]
    by_cases endOfBlock : j = k+1
    · subst j
      rw [Nat.add_assoc]
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

private theorem lcm_gcd_right {a b c : Nat} (ha : a ≠ 0) (hc : c ≠ 0) :
    (a.lcm b).gcd c = (a.gcd c).lcm (b.gcd c) := by
  let h := a.gcd b
  let d := c.gcd h
  let A := a / h
  let B := b / h
  let C := c / d
  let H := h / d
  have hA : h * A = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hB : h * B = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hC : d * C = c := Nat.mul_div_cancel' (Nat.gcd_dvd_left c h)
  have hH : d * H = h := Nat.mul_div_cancel' (Nat.gcd_dvd_right c h)
  have hab : A.gcd B = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left (by omega : 0 < a)
  have hch : C.gcd H = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left (by omega : 0 < c)
  have hco : (C.gcd A).gcd (C.gcd B) = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro k hkA hkB
    exact Nat.gcd_eq_one_iff.mp hab k (Nat.dvd_trans hkA (Nat.gcd_dvd_right _ _))
      (Nat.dvd_trans hkB (Nat.gcd_dvd_right _ _))
  have hg : C.gcd (A * B) = (C.gcd A).lcm (C.gcd B) := by
    apply Nat.dvd_antisymm
    · rw [Nat.lcm_eq_mul_div, hco, Nat.div_one]
      exact Nat.gcd_mul_right_dvd_mul_gcd C A B
    · apply Nat.lcm_dvd
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right _ _))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ _))
  have hl : a.lcm b = (d * H) * (A * B) := by
    calc
      a.lcm b = (h * A).lcm (h * B) := by rw [hA, hB]
      _ = h * (A.lcm B) := Nat.lcm_mul_left ..
      _ = _ := by rw [Nat.lcm_eq_mul_div, hab, Nat.div_one, hH]
  have extract (v : Nat) : ((d * H) * v).gcd c = d * (C.gcd v) := by
    rw [← hC, Nat.mul_assoc, Nat.gcd_mul_left, Nat.gcd_comm (H * v) C,
      Nat.gcd_mul_right_right_of_gcd_eq_one hch]
  calc
    (a.lcm b).gcd c = d * (C.gcd (A * B)) := by rw [hl, extract]
    _ = (d * (C.gcd A)).lcm (d * (C.gcd B)) := by rw [hg, Nat.lcm_mul_left]
    _ = _ := by rw [← extract A, ← extract B, hH, hA, hB]

private theorem gcd_with_block_dvd {n k v B : Nat} (hv : 0 < v)
    (h : ∀ i, 1 ≤ i → i ≤ k → (n+i).gcd v ∣ B) : (blockLcm n k).gcd v ∣ B := by
  induction k with
  | zero => simp [blockLcm]
  | succ k ih =>
    rw [blockLcm, lcm_gcd_right (Nat.ne_of_gt (block_pos n k)) (Nat.ne_of_gt hv)]
    exact Nat.lcm_dvd (ih fun i hi hk => h i hi (by omega)) (h (k+1) (by omega) (by omega))

private theorem block_dvd_of_entries {n k target : Nat}
    (h : ∀ j, 1 ≤ j → j ≤ k → n+j ∣ target) : blockLcm n k ∣ target := by
  induction k with
  | zero => simp [blockLcm]
  | succ k ih =>
    rw [blockLcm]
    exact Nat.lcm_dvd (ih fun j hj hjk => h j hj (by omega)) (h (k+1) (by omega) (by omega))

/-- The integer linear form at a pair of block entries. -/
def linearForm (r s u v : Nat) : Int := (s : Int) * (v : Int) - (r : Int) * (u : Int)

private theorem gcd_dvd_form (r s u v : Nat) : u.gcd v ∣ (linearForm r s u v).natAbs := by
  have hu : (↑(u.gcd v) : Int) ∣ (u : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left u v)
  have hv : (↑(u.gcd v) : Int) ∣ (v : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right u v)
  have hd : (↑(u.gcd v) : Int) ∣ linearForm r s u v :=
    Int.dvd_sub (Int.dvd_mul_of_dvd_right hv) (Int.dvd_mul_of_dvd_right hu)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

private theorem entry_dvd_of_forms {n k r s v target : Nat} (hv : 0 < v)
    (early : v ∣ blockLcm n k)
    (forms : ∀ i, 1 ≤ i → i ≤ k → (linearForm r s (n+i) v).natAbs ∣ target) :
    v ∣ target := by
  have hg := gcd_with_block_dvd hv (n := n) (k := k) (B := target) (fun i hi hik =>
    Nat.dvd_trans (gcd_dvd_form r s (n+i) v) (forms i hi hik))
  simpa only [Nat.gcd_eq_right early] using hg

/-- A single integer that is divisible by every absolute linear form is
divisible by the entire later LCM under the one-way LCM hypothesis. -/
theorem block_dvd_of_forms {n m k r s target : Nat}
    (includeLater : blockLcm m k ∣ blockLcm n k)
    (forms : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k →
      (linearForm r s (n+i) (m+j)).natAbs ∣ target) : blockLcm m k ∣ target := by
  apply block_dvd_of_entries
  intro j hj hjk
  have early := Nat.dvd_trans (entry_dvd m k j hj hjk) includeLater
  exact entry_dvd_of_forms (by omega) early (fun i hi hik => forms i j hi hik hj hjk)

/-- Exact interval bridge for the nonzero absolute values of the forms. -/
theorem block_dvd_interval {n m k r s start width : Nat}
    (includeLater : blockLcm m k ∣ blockLcm n k)
    (forms : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k →
      start < (linearForm r s (n+i) (m+j)).natAbs ∧
      (linearForm r s (n+i) (m+j)).natAbs ≤ start+width) :
    blockLcm m k ∣ blockLcm start width := by
  apply block_dvd_of_forms includeLater
  intro i j hi hik hj hjk
  have limits := forms i j hi hik hj hjk
  let a := (linearForm r s (n+i) (m+j)).natAbs
  change start < a ∧ a ≤ start+width at limits
  have eq : start+(a-start) = a := by omega
  change a ∣ blockLcm start width
  rw [← eq]
  exact entry_dvd start width (a-start) (by omega) (by omega)

private theorem form_endpoints {n m k r s i j : Nat}
    (hi : 1 ≤ i) (hik : i ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k) :
    linearForm r s (n+k) (m+1) ≤ linearForm r s (n+i) (m+j) ∧
    linearForm r s (n+i) (m+j) ≤ linearForm r s (n+1) (m+k) := by
  have mulBound {a b : Nat} (c : Nat) (h : a ≤ b) : (c : Int) * a ≤ (c : Int) * b :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.natCast_nonneg c)
  constructor
  · exact Int.sub_le_sub (mulBound s (by omega)) (mulBound r (by omega))
  · exact Int.sub_le_sub (mulBound s (by omega)) (mulBound r (by omega))

private theorem form_span {n m k r s : Nat} (hk : 1 ≤ k) :
    linearForm r s (n+1) (m+k) - linearForm r s (n+k) (m+1) =
      (↑((r+s)*(k-1)) : Int) := by
  simp only [linearForm, Int.natCast_add, Int.natCast_mul, Int.natCast_sub hk, Int.cast_ofNat_Int]
  grind only

/-- If all forms are positive, the endpoint span gives a contiguous LCM
containing the later LCM. -/
theorem block_dvd_positive_span {n m k r s : Nat} (hk : 1 ≤ k)
    (includeLater : blockLcm m k ∣ blockLcm n k)
    (positive : 0 < linearForm r s (n+k) (m+1)) :
    blockLcm m k ∣ blockLcm ((linearForm r s (n+k) (m+1)).natAbs-1) ((r+s)*(k-1)+1) := by
  apply block_dvd_interval includeLater (r := r) (s := s)
  intro i j hi hik hj hjk
  have ends := form_endpoints (n := n) (m := m) (r := r) (s := s) hi hik hj hjk
  have pos : 0 ≤ linearForm r s (n+i) (m+j) := by omega
  have span := form_span (n := n) (m := m) (r := r) (s := s) hk
  have absLo := Int.natAbs_of_nonneg (Int.le_of_lt positive)
  have absMid := Int.natAbs_of_nonneg pos
  omega

/-- The corresponding interval when all forms are negative. -/
theorem block_dvd_negative_span {n m k r s : Nat} (hk : 1 ≤ k)
    (includeLater : blockLcm m k ∣ blockLcm n k)
    (negative : linearForm r s (n+1) (m+k) < 0) :
    blockLcm m k ∣ blockLcm ((linearForm r s (n+1) (m+k)).natAbs-1) ((r+s)*(k-1)+1) := by
  apply block_dvd_interval includeLater (r := r) (s := s)
  intro i j hi hik hj hjk
  have ends := form_endpoints (n := n) (m := m) (r := r) (s := s) hi hik hj hjk
  have neg : linearForm r s (n+i) (m+j) ≤ 0 := by omega
  have span := form_span (n := n) (m := m) (r := r) (s := s) hk
  have absHi := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt negative)
  have absMid := Int.ofNat_natAbs_of_nonpos neg
  omega

/-- For indices off the zero set of the reference ratio, a bounded form
forces the entire later entry into the initial-segment LCM. -/
theorem outside_numerator_dvd_initial_lcm {n m k r s j cap : Nat}
    (hj : 1 ≤ j) (hjk : j ≤ k) (coprime : r.gcd s = 1)
    (includeLater : blockLcm m k ∣ blockLcm n k) (outside : ¬ r ∣ m+j)
    (forms : ∀ i, 1 ≤ i → i ≤ k → (linearForm r s (n+i) (m+j)).natAbs ≤ cap) :
    m+j ∣ blockLcm 0 cap := by
  have early := Nat.dvd_trans (entry_dvd m k j hj hjk) includeLater
  apply entry_dvd_of_forms (r := r) (s := s) (by omega) early
  intro i hi hik
  have pos : 0 < (linearForm r s (n+i) (m+j)).natAbs := by
    apply Int.natAbs_pos.mpr
    intro hz
    have hmul : r*(n+i) = s*(m+j) := by
      apply Int.ofNat_inj.mp
      simp only [linearForm, Int.natCast_mul] at hz ⊢
      omega
    have dvd : r ∣ (m+j)*s := ⟨n+i, by rw [Nat.mul_comm (m+j) s, ← hmul]⟩
    have cancel := Nat.dvd_mul_gcd_iff_dvd_mul.mpr dvd
    rw [coprime, Nat.mul_one] at cancel
    exact outside cancel
  simpa only [Nat.zero_add] using entry_dvd 0 cap _ pos (forms i hi hik)

end Erdos677AffineBridge

#print axioms Erdos677AffineBridge.block_dvd_interval
#print axioms Erdos677AffineBridge.block_dvd_positive_span
#print axioms Erdos677AffineBridge.block_dvd_negative_span
#print axioms Erdos677AffineBridge.outside_numerator_dvd_initial_lcm
