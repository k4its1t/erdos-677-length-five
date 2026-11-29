import Std

/-!
An all-length divisibility lemma for Erdős problem 677. The proof concerns
two blocks of the same length, with arbitrary natural-number starts.
If one cross pair has reduced ratio r/s, then every later entry not divisible
by r divides lcm(1, ..., (r+s)(k-1)) whenever the later block LCM divides the
earlier one. The analytic and finite corollaries are separate from this file.
-/

namespace Erdos677UniformSlope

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

private theorem absolute_bound {z : Int} {H : Nat} (lo : -(H : Int) ≤ z) (hi : z ≤ H) :
    z.natAbs ≤ H := by
  apply Int.ofNat_le.mp
  by_cases hz : 0 ≤ z
  · rwa [Int.natAbs_of_nonneg hz]
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : z ≤ 0)]
    omega

/-- Away from the chosen cross-pair ratio, the gcd divides an integer of
absolute value at most `(r+s)*(k-1)`. -/
theorem off_line_gcd_bound {n m k r s i j i₀ j₀ : Nat}
    (hi : 1 ≤ i ∧ i ≤ k) (hj : 1 ≤ j ∧ j ≤ k)
    (hi₀ : 1 ≤ i₀ ∧ i₀ ≤ k) (hj₀ : 1 ≤ j₀ ∧ j₀ ≤ k)
    (line : r * (n+i₀) = s * (m+j₀)) (off : r * (n+i) ≠ s * (m+j)) :
    (n+i).gcd (m+j) ≤ (r+s)*(k-1) := by
  let z : Int := (s : Int) * ((m : Int)+j) - (r : Int) * ((n : Int)+i)
  let di : Int := (i : Int) - i₀
  let dj : Int := (j : Int) - j₀
  let t : Int := ((k-1 : Nat) : Int)
  have reference : (r : Int) * ((n : Int)+i₀) = (s : Int) * ((m : Int)+j₀) := by
    have hcast := congrArg Int.ofNat line
    change ((r * (n+i₀) : Nat) : Int) = ((s * (m+j₀) : Nat) : Int) at hcast
    simpa only [Int.natCast_mul, Int.natCast_add] using hcast
  have difference : z = (s : Int)*dj - (r : Int)*di := by
    dsimp [z, di, dj]
    calc
      _ = (s : Int)*((m : Int)+j₀) - (r : Int)*((n : Int)+i₀) +
          ((s : Int)*((j : Int)-j₀) - (r : Int)*((i : Int)-i₀)) := by grind only
      _ = _ := by rw [reference]; simp
  have ilow : -t ≤ di := by dsimp [t, di]; omega
  have ihigh : di ≤ t := by dsimp [t, di]; omega
  have jlow : -t ≤ dj := by dsimp [t, dj]; omega
  have jhigh : dj ≤ t := by dsimp [t, dj]; omega
  have li := Int.mul_le_mul_of_nonneg_left ilow (Int.natCast_nonneg r)
  have ui := Int.mul_le_mul_of_nonneg_left ihigh (Int.natCast_nonneg r)
  have lj := Int.mul_le_mul_of_nonneg_left jlow (Int.natCast_nonneg s)
  have uj := Int.mul_le_mul_of_nonneg_left jhigh (Int.natCast_nonneg s)
  rw [Int.mul_neg] at li lj
  have expand : (((r+s)*(k-1) : Nat) : Int) = (r : Int)*t + (s : Int)*t := by
    dsimp [t]
    exact Int.add_mul ..
  have zbound : z.natAbs ≤ (r+s)*(k-1) := by
    apply absolute_bound <;> rw [expand, difference] <;> omega
  have zpos : 0 < z.natAbs := by
    apply Int.natAbs_pos.mpr
    intro hz
    apply off
    apply Int.ofNat_inj.mp
    change ((r*(n+i) : Nat) : Int) = ((s*(m+j) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add]
    dsimp [z] at hz
    omega
  let g := (n+i).gcd (m+j)
  have gn : (g : Int) ∣ (n : Int)+i := by
    rw [← Int.natCast_add, Int.ofNat_dvd]
    exact Nat.gcd_dvd_left _ _
  have gm : (g : Int) ∣ (m : Int)+j := by
    rw [← Int.natCast_add, Int.ofNat_dvd]
    exact Nat.gcd_dvd_right _ _
  have gz : (g : Int) ∣ z :=
    Int.dvd_sub (Int.dvd_mul_of_dvd_right gm) (Int.dvd_mul_of_dvd_right gn)
  have gd : g ∣ z.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr gz
  exact Nat.le_trans (Nat.le_of_dvd zpos gd) zbound

/-- The entire later entry is confined to the short LCM when it is not a
multiple of the reduced numerator of the chosen cross-pair ratio. -/
theorem outside_numerator_dvd_short_lcm {n m k r s i₀ j₀ j : Nat}
    (hi₀ : 1 ≤ i₀ ∧ i₀ ≤ k) (hj₀ : 1 ≤ j₀ ∧ j₀ ≤ k) (hj : 1 ≤ j ∧ j ≤ k)
    (coprime : r.gcd s = 1) (line : r*(n+i₀) = s*(m+j₀))
    (includeLater : blockLcm m k ∣ blockLcm n k) (outside : ¬ r ∣ m+j) :
    m+j ∣ blockLcm 0 ((r+s)*(k-1)) := by
  have term : m+j ∣ blockLcm n k := Nat.dvd_trans (entry_dvd m k j hj.1 hj.2) includeLater
  have gcdMatch := gcd_with_block_dvd (by omega : 0 < m+j)
    (n := n) (k := k) (B := blockLcm 0 ((r+s)*(k-1))) (by
      intro i h1 h2
      have off : r*(n+i) ≠ s*(m+j) := by
        intro matchPair
        have div : r ∣ (m+j)*s := ⟨n+i, by rw [Nat.mul_comm (m+j) s, ← matchPair]⟩
        have cancel := Nat.dvd_mul_gcd_iff_dvd_mul.mpr div
        rw [coprime, Nat.mul_one] at cancel
        exact outside cancel
      have limit := off_line_gcd_bound ⟨h1,h2⟩ hj hi₀ hj₀ line off
      have positive : 1 ≤ (n+i).gcd (m+j) := by
        have h0 := Nat.gcd_pos_of_pos_right (n+i) (by omega : 0 < m+j)
        omega
      simpa only [Nat.zero_add] using entry_dvd 0 _ _ positive limit)
  simpa only [Nat.gcd_eq_right term] using gcdMatch

end Erdos677UniformSlope

#print axioms Erdos677UniformSlope.outside_numerator_dvd_short_lcm
