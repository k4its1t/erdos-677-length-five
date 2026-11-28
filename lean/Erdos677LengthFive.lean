import Std

/-!
# Erdős problem 677, blocks of length five

The product-to-LCM quotient, necessary bounds on both starts, and a finite interval
certificate. The certificate tests integer inequalities and polynomial evaluations.
-/

namespace Erdos677LengthFive

def prod5 (n : Nat) : Nat := (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private def lcm2 (n : Nat) : Nat := (n + 1).lcm (n + 2)
private def lcm3 (n : Nat) : Nat := (lcm2 n).lcm (n + 3)
private def lcm4 (n : Nat) : Nat := (lcm3 n).lcm (n + 4)

/-- The LCM of the five positive integers starting at `n+1`. -/
def lcm5 (n : Nat) : Nat := (lcm4 n).lcm (n + 5)

def defect (n : Nat) : Nat := (n + 3).gcd 2 * (n + 4).gcd 6 * (n + 5).gcd 12

private theorem gcd_later (n i j : Nat) (h : i ≤ j) :
    (n + i).gcd (n + j) = (j - i).gcd (n + j) := by
  have h₁ := Nat.gcd_sub_self_right (m := n + i) (n := n + j) (by omega)
  have h₂ := Nat.gcd_sub_self_right (m := j - i) (n := n + j) (by omega)
  rw [show n + j - (n + i) = j - i by omega] at h₁
  rw [show n + j - (j - i) = n + i by omega] at h₂
  exact h₁.symm.trans ((Nat.gcd_comm _ _).trans h₂)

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

/-- Exact product-to-LCM identity for five consecutive integers. -/
theorem lcm5_mul_defect (n : Nat) : lcm5 n * defect n = prod5 n := by
  have hp2 : 0 < (n + 1).lcm (n + 2) := Nat.lcm_pos (by omega) (by omega)
  have hn2 : (n + 1).lcm (n + 2) ≠ 0 := by omega
  have hp3 : 0 < ((n + 1).lcm (n + 2)).lcm (n + 3) := Nat.lcm_pos hp2 (by omega)
  have hn3 : ((n + 1).lcm (n + 2)).lcm (n + 3) ≠ 0 := by omega
  have h2 : lcm2 n = (n + 1) * (n + 2) := by
    have h : (n + 1).gcd (n + 2) = 1 := by
      simpa using gcd_later n 1 2 (by decide)
    simpa [lcm2, h] using Nat.lcm_mul_gcd (n + 1) (n + 2)
  have h3 : (lcm2 n).gcd (n + 3) = (n + 3).gcd 2 := by
    unfold lcm2
    rw [lcm_gcd_right (by omega) (by omega),
      gcd_later n 1 3 (by decide), gcd_later n 2 3 (by decide)]
    simp [Nat.gcd_comm]
  have h4 : (lcm3 n).gcd (n + 4) = (n + 4).gcd 6 := by
    unfold lcm3 lcm2
    rw [lcm_gcd_right hn2 (by omega), lcm_gcd_right (by omega) (by omega),
      gcd_later n 1 4 (by decide), gcd_later n 2 4 (by decide), gcd_later n 3 4 (by decide)]
    change ((Nat.gcd 3 (n + 4)).lcm (Nat.gcd 2 (n + 4))).lcm (Nat.gcd 1 (n + 4)) = _
    simp only [Nat.gcd_one_left, Nat.lcm_one_right]
    rw [← lcm_gcd_right (by decide : (3 : Nat) ≠ 0) (by omega)]
    exact Nat.gcd_comm 6 (n + 4)
  have h5 : (lcm4 n).gcd (n + 5) = (n + 5).gcd 12 := by
    unfold lcm4 lcm3 lcm2
    rw [lcm_gcd_right hn3 (by omega), lcm_gcd_right hn2 (by omega),
      lcm_gcd_right (by omega) (by omega),
      gcd_later n 1 5 (by decide), gcd_later n 2 5 (by decide),
      gcd_later n 3 5 (by decide), gcd_later n 4 5 (by decide)]
    change (((Nat.gcd 4 (n + 5)).lcm (Nat.gcd 3 (n + 5))).lcm (Nat.gcd 2 (n + 5))).lcm
      (Nat.gcd 1 (n + 5)) = _
    simp only [Nat.gcd_one_left, Nat.lcm_one_right]
    rw [← lcm_gcd_right (by decide : (4 : Nat) ≠ 0) (by omega),
      ← lcm_gcd_right (by decide : (4 : Nat).lcm 3 ≠ 0) (by omega)]
    exact Nat.gcd_comm 12 (n + 5)
  have step3 : lcm3 n * (n + 3).gcd 2 = lcm2 n * (n + 3) := by
    rw [← h3, lcm3, Nat.lcm_mul_gcd]
  have step4 : lcm4 n * (n + 4).gcd 6 = lcm3 n * (n + 4) := by
    rw [← h4, lcm4, Nat.lcm_mul_gcd]
  have step5 : lcm5 n * (n + 5).gcd 12 = lcm4 n * (n + 5) := by
    rw [← h5, lcm5, Nat.lcm_mul_gcd]
  calc
    lcm5 n * defect n = (lcm5 n * (n + 5).gcd 12) * ((n + 4).gcd 6 * (n + 3).gcd 2) := by
      unfold defect; ac_rfl
    _ = (lcm4 n * (n + 4).gcd 6) * ((n + 3).gcd 2 * (n + 5)) := by
      rw [step5]; ac_rfl
    _ = (lcm3 n * (n + 3).gcd 2) * ((n + 4) * (n + 5)) := by rw [step4]; ac_rfl
    _ = prod5 n := by rw [step3, h2]; unfold prod5; ac_rfl

private theorem gcd_reduce (n offset d : Nat) (h : d ∣ 12) :
    (n + offset).gcd d = (n % 12 + offset).gcd d := by
  obtain ⟨q, hq⟩ := h
  have he : n + offset = (n % 12 + offset) + d * (q * (n / 12)) := by
    rw [← Nat.mul_assoc, ← hq]
    have hm := Nat.mod_add_div n 12
    omega
  rw [he, Nat.gcd_add_mul_left_left]

theorem defect_mod (n : Nat) : defect n = defect (n % 12) := by
  unfold defect
  rw [gcd_reduce n 3 2 (by decide), gcd_reduce n 4 6 (by decide), gcd_reduce n 5 12 (by decide)]

theorem defect_period (n : Nat) : defect (n + 12) = defect n := by
  rw [defect_mod (n + 12), Nat.add_mod_right, ← defect_mod n]

theorem defect_table (n : Nat) :
    defect n = #[2, 12, 6, 8, 6, 12, 2, 24, 6, 4, 6, 24][n % 12]'(Nat.mod_lt _ (by decide)) := by
  have ht : ∀ r : Fin 12, defect r.val = #[2, 12, 6, 8, 6, 12, 2, 24, 6, 4, 6, 24][r.val] := by
    decide +kernel
  rw [defect_mod n]
  exact ht ⟨n % 12, Nat.mod_lt _ (by decide)⟩

/-- The pair `(a,b)` denotes the possible increasing quotient ratio `b/a`. -/
def ratio (i : Fin 7) : Nat × Nat := #[(3, 4), (2, 3), (1, 2), (1, 3), (1, 4), (1, 6), (1, 12)][i.val]

private theorem defect_increasing_ratio (n m : Nat) (h : defect n < defect m) :
    ∃ i : Fin 7, (ratio i).1 * defect m = (ratio i).2 * defect n := by
  have ht : ∀ r s : Fin 12, defect r.val < defect s.val →
      ∃ i : Fin 7, (ratio i).1 * defect s.val = (ratio i).2 * defect r.val := by
    decide +kernel
  rw [defect_mod n, defect_mod m] at h ⊢
  exact ht ⟨n % 12, Nat.mod_lt _ (by decide)⟩ ⟨m % 12, Nat.mod_lt _ (by decide)⟩ h

private theorem mul5_le {a b c d e u v w z t : Nat}
    (ha : a ≤ u) (hb : b ≤ v) (hc : c ≤ w) (hd : d ≤ z) (he : e ≤ t) :
    a * b * c * d * e ≤ u * v * w * z * t :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd) he

private theorem prod5_pos (n : Nat) : 0 < prod5 n := by
  unfold prod5
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    (by omega)) (by omega)

theorem prod5_lt {n m : Nat} (h : n < m) : prod5 n < prod5 m := by
  unfold prod5
  have h4 : (n + 1) * (n + 2) * (n + 3) * (n + 4) ≤
      (m + 1) * (m + 2) * (m + 3) * (m + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
  have hp : 0 < (n + 1) * (n + 2) * (n + 3) * (n + 4) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : n + 5 < m + 5) hp)
    (Nat.mul_le_mul_right _ h4)

theorem collision_ratio {n m : Nat} (hlt : n < m) (h : lcm5 n = lcm5 m) :
    ∃ i : Fin 7, (ratio i).1 * prod5 m = (ratio i).2 * prod5 n := by
  have hm : lcm5 n * defect m = prod5 m := by rw [h, lcm5_mul_defect]
  have hn := lcm5_mul_defect n
  have hlt' : defect n < defect m := by
    apply Nat.lt_of_not_ge
    intro hc
    have hp := Nat.mul_le_mul_left (lcm5 n) hc
    rw [hm, hn] at hp
    have hprod := prod5_lt hlt
    omega
  obtain ⟨i, hi⟩ := defect_increasing_ratio n m hlt'
  exact ⟨i, by rw [← hm, ← hn];
               calc
                 _ = lcm5 n * ((ratio i).1 * defect m) := by ac_rfl
                 _ = lcm5 n * ((ratio i).2 * defect n) := by rw [hi]
                 _ = _ := by ac_rfl⟩

private theorem ratio_bounds : ∀ i : Fin 7,
    0 < (ratio i).1 ∧ 0 < (ratio i).2 ∧
      4 * (ratio i).1 ≤ 3 * (ratio i).2 ∧ (ratio i).2 ≤ 12 * (ratio i).1 := by
  decide +kernel

theorem collision_gap_lower {n m : Nat} (hlt : n < m) (h : lcm5 n = lcm5 m) :
    n + 1 < 17 * (m - n) := by
  obtain ⟨i, hi⟩ := collision_ratio hlt h
  obtain ⟨ha, -, hab, -⟩ := ratio_bounds i
  have hratio : 4 * prod5 n ≤ 3 * prod5 m := by
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = (4 * (ratio i).1) * prod5 n := by ac_rfl
      _ ≤ (3 * (ratio i).2) * prod5 n := Nat.mul_le_mul_right _ hab
      _ = 3 * ((ratio i).2 * prod5 n) := by ac_rfl
      _ = (ratio i).1 * (3 * prod5 m) := by rw [← hi]; ac_rfl
  apply Nat.lt_of_not_ge
  intro hg
  have hscaled : 17 ^ 5 * prod5 m ≤ 18 ^ 5 * prod5 n := by
    have hi (j : Nat) (hj : 1 ≤ j) : 17 * (m + j) ≤ 18 * (n + j) := by omega
    unfold prod5
    calc
      _ = (17 * (m + 1)) * (17 * (m + 2)) * (17 * (m + 3)) * (17 * (m + 4)) * (17 * (m + 5)) := by grind only
      _ ≤ (18 * (n + 1)) * (18 * (n + 2)) * (18 * (n + 3)) * (18 * (n + 4)) * (18 * (n + 5)) := by
        exact mul5_le (hi 1 (by decide)) (hi 2 (by decide)) (hi 3 (by decide))
          (hi 4 (by decide)) (hi 5 (by decide))
      _ = _ := by grind only
  have hbad : (4 * 17 ^ 5) * prod5 n ≤ (3 * 18 ^ 5) * prod5 n := calc
    _ = 17 ^ 5 * (4 * prod5 n) := by grind only
    _ ≤ 17 ^ 5 * (3 * prod5 m) := Nat.mul_le_mul_left _ hratio
    _ = 3 * (17 ^ 5 * prod5 m) := by ac_rfl
    _ ≤ 3 * (18 ^ 5 * prod5 n) := Nat.mul_le_mul_left _ hscaled
    _ = _ := by grind only
  have hgood := Nat.mul_lt_mul_of_pos_right (by decide : 3 * 18 ^ 5 < 4 * 17 ^ 5) (prod5_pos n)
  omega

theorem collision_start_upper {n m : Nat} (hlt : n < m) (h : lcm5 n = lcm5 m) :
    m < 2 * n + 5 := by
  obtain ⟨i, hi⟩ := collision_ratio hlt h
  obtain ⟨ha, -, -, hab⟩ := ratio_bounds i
  have hratio : prod5 m ≤ 12 * prod5 n := by
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [hi]
    calc
      _ ≤ (12 * (ratio i).1) * prod5 n := Nat.mul_le_mul_right _ hab
      _ = _ := by ac_rfl
  apply Nat.lt_of_not_ge
  intro hm
  have hscaled : 2 ^ 5 * prod5 n ≤ prod5 m := by
    unfold prod5
    calc
      _ = (2 * (n + 1)) * (2 * (n + 2)) * (2 * (n + 3)) * (2 * (n + 4)) * (2 * (n + 5)) := by grind only
      _ ≤ _ := mul5_le (by omega) (by omega) (by omega) (by omega) (by omega)
  have hbad := Nat.le_trans hscaled hratio
  have hgood := Nat.mul_lt_mul_of_pos_right (by decide : 12 < 2 ^ 5) (prod5_pos n)
  omega

/-- The product expressed in terms of the middle of the interval. -/
def centerProd (x : Nat) : Nat := x * (x ^ 2 - 1) * (x ^ 2 - 4)

private theorem centered_pair {x c : Nat} (h : c ≤ x) : (x - c) * (x + c) = x ^ 2 - c ^ 2 := by
  have hc := Nat.sub_add_cancel h
  have he : (x - c) * (x + c) + c ^ 2 = x ^ 2 := calc
    _ = (x - c) * (((x - c) + c) + c) + c ^ 2 := by rw [hc]
    _ = ((x - c) + c) ^ 2 := by grind only
    _ = _ := by rw [hc]
  omega

theorem centerProd_shift (n : Nat) : centerProd (n + 3) = prod5 n := by
  unfold centerProd prod5
  rw [← centered_pair (show 1 ≤ n + 3 by omega), ← centered_pair (show 2 ≤ n + 3 by omega)]
  simp only [show n + 3 - 1 = n + 2 by omega, show n + 3 + 1 = n + 4 by omega,
    show n + 3 - 2 = n + 1 by omega, show n + 3 + 2 = n + 5 by omega]
  ac_rfl

private theorem centerProd_pos {x : Nat} (hx : 3 ≤ x) : 0 < centerProd x := by
  have hx₂ := Nat.pow_le_pow_left hx 2
  unfold centerProd
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

private theorem centerProd_le_pow (x : Nat) : centerProd x ≤ x ^ 5 := by
  unfold centerProd
  calc
    _ ≤ x * x ^ 2 * x ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (Nat.sub_le ..)
    _ = _ := by grind only

private theorem pow_le_centerProd_add {x : Nat} (hx : 3 ≤ x) :
    x ^ 5 ≤ centerProd x + 5 * x ^ 3 := by
  have hx2 := Nat.pow_le_pow_left hx 2
  have h1 : x ^ 2 - 1 + 1 = x ^ 2 := Nat.sub_add_cancel (by omega)
  have h4 : x ^ 2 - 4 + 4 = x ^ 2 := Nat.sub_add_cancel (by omega)
  calc
    _ = x * x ^ 2 * x ^ 2 := by grind only
    _ = x * ((x ^ 2 - 1) + 1) * ((x ^ 2 - 4) + 4) := by rw [h1, h4]
    _ = centerProd x + 4 * x * (x ^ 2 - 1) + x * ((x ^ 2 - 4) + 4) := by
      unfold centerProd
      grind only
    _ ≤ centerProd x + 4 * x * x ^ 2 + x * x ^ 2 := by
      rw [h4]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _) _
    _ = _ := by grind only

private theorem centerProd_cutoff {lo x : Nat} (hlo : 3 ≤ lo) (hx : lo ≤ x) :
    (lo ^ 2 - 5) * x ^ 5 ≤ lo ^ 2 * centerProd x := by
  have hv := Nat.pow_le_pow_left hlo 2
  have hp : lo ^ 2 * x ^ 5 ≤ lo ^ 2 * centerProd x + lo ^ 2 * (5 * x ^ 3) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (pow_le_centerProd_add (Nat.le_trans hlo hx))
  have hq : lo ^ 2 * (5 * x ^ 3) ≤ 5 * x ^ 5 := calc
    _ ≤ x ^ 2 * (5 * x ^ 3) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx 2)
    _ = _ := by grind only
  have he : (lo ^ 2 - 5) * x ^ 5 + 5 * x ^ 5 = lo ^ 2 * x ^ 5 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 5 ≤ lo ^ 2)]
  omega

private theorem normalized_monotone {x y : Nat} (hxy : x ≤ y) :
    y ^ 5 * centerProd x ≤ x ^ 5 * centerProd y := by
  have h2 := Nat.pow_le_pow_left hxy 2
  have scale (c : Nat) : (x ^ 2 - c) * y ^ 2 ≤ (y ^ 2 - c) * x ^ 2 := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm (y ^ 2) (x ^ 2)]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left c h2) _
  calc
    _ = x * y * ((x ^ 2 - 1) * y ^ 2) * ((x ^ 2 - 4) * y ^ 2) := by
      rw [show y ^ 5 = y * y ^ 2 * y ^ 2 by grind only]
      unfold centerProd
      ac_rfl
    _ ≤ x * y * ((y ^ 2 - 1) * x ^ 2) * ((y ^ 2 - 4) * x ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (scale 1)) (scale 4)
    _ = _ := by
      rw [show x ^ 5 = x * x ^ 2 * x ^ 2 by grind only]
      unfold centerProd
      ac_rfl

private theorem collision_powers {a b lo x y : Nat} (hlo : 3 ≤ lo) (hx : lo ≤ x) (hxy : x ≤ y)
    (h : a * centerProd y = b * centerProd x) :
    b * (lo ^ 2 - 5) * x ^ 5 ≤ a * lo ^ 2 * y ^ 5 ∧ a * y ^ 5 ≤ b * x ^ 5 := by
  constructor
  · calc
      _ = b * ((lo ^ 2 - 5) * x ^ 5) := by ac_rfl
      _ ≤ b * (lo ^ 2 * centerProd x) := Nat.mul_le_mul_left _ (centerProd_cutoff hlo hx)
      _ = lo ^ 2 * (b * centerProd x) := by ac_rfl
      _ = (a * lo ^ 2) * centerProd y := by rw [← h]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (centerProd_le_pow y)
  · apply Nat.le_of_mul_le_mul_right _ (centerProd_pos (Nat.le_trans hlo hx))
    calc
      _ = a * (y ^ 5 * centerProd x) := by ac_rfl
      _ ≤ a * (x ^ 5 * centerProd y) := Nat.mul_le_mul_left _ (normalized_monotone hxy)
      _ = x ^ 5 * (a * centerProd y) := by ac_rfl
      _ = _ := by rw [h]; ac_rfl

/-!
Each row gives a rational slope `num/den` on an interval `[lo, hi]`.
The signed remainder `num*x - den*y` lies strictly between `-below` and `above`.
The comparison certificates use fifth powers of integer numerators throughout.
-/
structure Row where
  hi : Nat
  num : Nat
  den : Nat
  inv : Nat
  below : Nat
  above : Nat

private theorem slope_bounds {a b lo x y : Nat} {r : Row} (h3 : 3 ≤ lo) (hlo : lo ≤ x)
    (hhi : x ≤ r.hi) (hxy : x ≤ y) (h : a * centerProd y = b * centerProd x)
    (hupper : b * (r.den * r.hi) ^ 5 < a * (r.num * r.hi + r.below) ^ 5)
    (hlower : a * (r.num * r.hi - r.above) ^ 5 * lo ^ 2 <
      b * (r.den * r.hi) ^ 5 * (lo ^ 2 - 5)) :
    -(r.below : Int) < (r.num : Int) * x - (r.den : Int) * y ∧
      (r.num : Int) * x - (r.den : Int) * y < (r.above : Int) := by
  obtain ⟨hloPow, hhiPow⟩ := collision_powers h3 hlo hxy h
  have hx5 : 0 < x ^ 5 := Nat.pow_pos (by omega)
  have hup : (r.den * r.hi) * y < (r.num * r.hi + r.below) * x := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    calc
      _ = (r.den * r.hi) ^ 5 * (a * y ^ 5) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ (r.den * r.hi) ^ 5 * (b * x ^ 5) := Nat.mul_le_mul_left _ hhiPow
      _ = (b * (r.den * r.hi) ^ 5) * x ^ 5 := by ac_rfl
      _ < (a * (r.num * r.hi + r.below) ^ 5) * x ^ 5 := Nat.mul_lt_mul_of_pos_right hupper hx5
      _ = _ := by rw [Nat.mul_pow]; ac_rfl
  have hdown : (r.num * r.hi - r.above) * x < (r.den * r.hi) * y := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
    apply Nat.lt_of_mul_lt_mul_left (a := a * lo ^ 2)
    calc
      _ = (a * (r.num * r.hi - r.above) ^ 5 * lo ^ 2) * x ^ 5 := by rw [Nat.mul_pow]; ac_rfl
      _ < (b * (r.den * r.hi) ^ 5 * (lo ^ 2 - 5)) * x ^ 5 := Nat.mul_lt_mul_of_pos_right hlower hx5
      _ = (r.den * r.hi) ^ 5 * (b * (lo ^ 2 - 5) * x ^ 5) := by ac_rfl
      _ ≤ (r.den * r.hi) ^ 5 * (a * lo ^ 2 * y ^ 5) := Nat.mul_le_mul_left _ hloPow
      _ = _ := by simp only [Nat.mul_pow]; ac_rfl
  have before : r.den * y < r.num * x + r.below := by
    apply Nat.lt_of_mul_lt_mul_left (a := r.hi)
    calc
      _ = (r.den * r.hi) * y := by ac_rfl
      _ < (r.num * r.hi + r.below) * x := hup
      _ = (r.hi * (r.num * x)) + r.below * x := by rw [Nat.add_mul]; ac_rfl
      _ ≤ (r.hi * (r.num * x)) + r.below * r.hi :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hhi) _
      _ = _ := by rw [Nat.mul_add, Nat.mul_comm r.hi r.below]
  have after : r.num * x < r.den * y + r.above := by
    apply Nat.lt_of_mul_lt_mul_left (a := r.hi)
    calc
      _ = (r.num * r.hi) * x := by ac_rfl
      _ ≤ ((r.num * r.hi - r.above) + r.above) * x := Nat.mul_le_mul_right _ (by omega)
      _ = (r.num * r.hi - r.above) * x + r.above * x := Nat.add_mul ..
      _ < (r.den * r.hi) * y + r.above * x := Nat.add_lt_add_right hdown _
      _ ≤ (r.den * r.hi) * y + r.above * r.hi := Nat.add_le_add_left (Nat.mul_le_mul_left _ hhi) _
      _ = _ := by rw [Nat.mul_add]; ac_rfl
  have be : (↑(r.den * y) : Int) < ↑(r.num * x + r.below) := Int.ofNat_lt.mpr before
  have af : (↑(r.num * x) : Int) < ↑(r.den * y + r.above) := Int.ofNat_lt.mpr after
  simp only [Int.natCast_mul, Int.natCast_add] at be af
  omega

/-- Enumerate the small signed remainder appearing in one row. -/
private def signedRemainder (r : Row) (i : Nat) : Int := 1 - (r.below : Int) + i

private def residue (r : Row) (k : Int) : Nat :=
  (((r.inv : Int) * k) % (r.den : Int)).toNat

private def secondCenter (r : Row) (k : Int) (x : Nat) : Nat :=
  (((r.num : Int) * x - k) / (r.den : Int)).toNat

private def checkCandidates (a b lo : Nat) (r : Row) : Bool :=
  (List.range (r.below + r.above - 1)).all fun i =>
    let k := signedRemainder r i
    (List.range' (lo / r.den) (r.hi / r.den - lo / r.den + 1)).all fun q =>
      let x := r.den * q + residue r k
      let y := secondCenter r k x
      decide (lo ≤ x ∧ x ≤ r.hi ∧ x + 5 ≤ y → a * centerProd y ≠ b * centerProd x)

/-- Check the slope bounds, the modular inverse, and all resulting candidates. -/
private def checkRow (a b lo : Nat) (r : Row) : Bool :=
  decide (3 ≤ lo ∧ lo ≤ r.hi ∧ 0 < r.den ∧ 0 < r.below ∧ 0 < r.above ∧
    ((r.inv : Int) * r.num) % (r.den : Int) = (1 : Int) % (r.den : Int) ∧
    b * (r.den * r.hi) ^ 5 < a * (r.num * r.hi + r.below) ^ 5 ∧
    a * (r.num * r.hi - r.above) ^ 5 * lo ^ 2 < b * (r.den * r.hi) ^ 5 * (lo ^ 2 - 5)) &&
  checkCandidates a b lo r

private theorem reconstruct_residue (r : Row) (x y : Nat) (k : Int)
    (hinv : ((r.inv : Int) * r.num) % (r.den : Int) = (1 : Int) % (r.den : Int))
    (hk : k = (r.num : Int) * x - (r.den : Int) * y) : x % r.den = residue r k := by
  have baseEq : ((r.num : Int) * x) % (r.den : Int) = k % (r.den : Int) := by
    rw [show (r.num : Int) * x = k + (r.den : Int) * y by omega,
      Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
  have mulEq : ((r.inv : Int) * ((r.num : Int) * x)) % (r.den : Int) =
      ((r.inv : Int) * k) % (r.den : Int) := by
    rw [Int.mul_emod (r.inv : Int) ((r.num : Int) * x), Int.mul_emod (r.inv : Int) k, baseEq]
  have remEq : ((x % r.den : Nat) : Int) = ((r.inv : Int) * k) % (r.den : Int) := calc
    _ = (x : Int) % (r.den : Int) := Int.natCast_emod ..
    _ = ((1 : Int) * x) % (r.den : Int) := by rw [Int.one_mul]
    _ = (((r.inv : Int) * r.num) * x) % (r.den : Int) := by
      rw [Int.mul_emod 1 (x : Int), Int.mul_emod ((r.inv : Int) * r.num) (x : Int), hinv]
    _ = _ := by rw [Int.mul_assoc]; exact mulEq
  unfold residue
  rw [← remEq]
  rfl

private theorem checkRow_sound {a b lo x y : Nat} {r : Row} (hcheck : checkRow a b lo r = true)
    (hlo : lo ≤ x) (hhi : x ≤ r.hi) (hgap : x + 5 ≤ y) :
    a * centerProd y ≠ b * centerProd x := by
  intro h
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨h3, _, hd, he, hf, hinv, hupper, hlower⟩, hc⟩ := hcheck
  let k : Int := (r.num : Int) * x - (r.den : Int) * y
  obtain ⟨hklo, hkhi⟩ := slope_bounds h3 hlo hhi (by omega) h hupper hlower
  change -(r.below : Int) < k at hklo
  change k < (r.above : Int) at hkhi
  let i := (k + (r.below : Int) - 1).toNat
  let q := x / r.den
  have hi : i ∈ List.range (r.below + r.above - 1) := by
    rw [List.mem_range]
    unfold i
    omega
  have hk : signedRemainder r i = k := by unfold signedRemainder i; omega
  have hq : q ∈ List.range' (lo / r.den) (r.hi / r.den - lo / r.den + 1) := by
    have hqlo := Nat.div_le_div_right (c := r.den) hlo
    have hqhi := Nat.div_le_div_right (c := r.den) hhi
    rw [List.mem_range'_1]
    dsimp [q]
    omega
  have hx : r.den * q + residue r k = x := by
    rw [← reconstruct_residue r x y k hinv rfl, Nat.add_comm]
    exact Nat.mod_add_div x r.den
  have hy : secondCenter r k x = y := by
    unfold secondCenter
    rw [show (r.num : Int) * x - k = (r.den : Int) * y by unfold k; omega,
      Int.mul_ediv_cancel_left _ (by omega : (r.den : Int) ≠ 0)]
    rfl
  unfold checkCandidates at hc
  have htest := List.all_eq_true.mp (List.all_eq_true.mp hc i hi) q hq
  dsimp only at htest
  rw [hk, hx, hy] at htest
  exact (of_decide_eq_true htest ⟨hlo, hhi, hgap⟩) h

/-- Consecutive rows certify every start from `lo` through `cap`. -/
private def checkRows (a b cap lo : Nat) : List Row → Bool
  | [] => decide (cap < lo)
  | r :: rs => checkRow a b lo r && checkRows a b cap (r.hi + 1) rs

private theorem checkRows_sound {a b cap lo x y : Nat} {rows : List Row}
    (hc : checkRows a b cap lo rows = true) (hlo : lo ≤ x) (hcap : x ≤ cap) (hgap : x + 5 ≤ y) :
    a * centerProd y ≠ b * centerProd x := by
  induction rows generalizing lo with
  | nil =>
    simp only [checkRows, decide_eq_true_eq] at hc
    omega
  | cons r rest ih =>
    simp only [checkRows, Bool.and_eq_true] at hc
    by_cases h : x ≤ r.hi
    · exact checkRow_sound hc.1 hlo h hgap
    · exact ih hc.2 (by omega)

-- Integer slope certificates, in the same order as `ratio`.
private def rows1 : List Row := [
  ⟨5, 1, 1, 0, 1, 1⟩,
  ⟨11, 1, 1, 0, 1, 1⟩,
  ⟨23, 18, 17, 1, 1, 3⟩,
  ⟨47, 18, 17, 1, 1, 2⟩,
  ⟨95, 18, 17, 1, 1, 1⟩,
  ⟨191, 161, 152, 17, 1, 3⟩,
  ⟨383, 161, 152, 17, 1, 1⟩,
  ⟨767, 465, 439, 152, 1, 3⟩,
  ⟨1535, 1091, 1030, 591, 1, 2⟩,
  ⟨3071, 1091, 1030, 591, 2, 1⟩,
  ⟨6143, 5759, 5437, 3968, 1, 4⟩,
  ⟨12287, 5759, 5437, 3968, 1, 2⟩,
  ⟨24575, 5759, 5437, 3968, 1, 1⟩,
  ⟨49151, 41869, 39528, 5437, 1, 4⟩,
  ⟨98303, 41869, 39528, 5437, 1, 3⟩,
  ⟨196607, 89497, 84493, 44965, 1, 2⟩,
  ⟨393215, 89497, 84493, 44965, 1, 1⟩,
  ⟨786431, 1247199, 1177465, 630979, 1, 6⟩,
  ⟨1572863, 1826050, 1723951, 1177465, 1, 5⟩,
  ⟨3145727, 1247199, 1177465, 630979, 2, 1⟩,
  ⟨6291455, 1826050, 1723951, 1177465, 1, 2⟩,
  ⟨12582911, 17681649, 16693024, 14969073, 1, 6⟩,
  ⟨25165823, 17681649, 16693024, 14969073, 1, 3⟩,
  ⟨50331647, 17681649, 16693024, 14969073, 1, 1⟩,
  ⟨100663295, 17681649, 16693024, 14969073, 1, 1⟩,
  ⟨201326591, 125597593, 118575119, 16693024, 1, 3⟩,
  ⟨402653183, 520072021, 490993500, 372418381, 1, 6⟩,
  ⟨805306367, 394474428, 372418381, 253843262, 2, 1⟩,
  ⟨1610612735, 914546449, 863411881, 372418381, 1, 2⟩,
  ⟨3221225471, 914546449, 863411881, 372418381, 2, 1⟩,
  ⟨6442450943, 2349164919, 2217817262, 863411881, 1, 2⟩,
  ⟨12884901887, 22057030720, 20823767239, 18605949977, 1, 7⟩,
  ⟨25769803775, 22057030720, 20823767239, 18605949977, 1, 3⟩,
  ⟨51539607551, 22057030720, 20823767239, 18605949977, 2, 1⟩,
  ⟨103079215103, 114983483438, 108554470719, 64689118979, 1, 4⟩,
  ⟨206158430207, 114983483438, 108554470719, 64689118979, 2, 2⟩,
  ⟨412316860415, 437876903032, 413394115637, 260974293178, 1, 4⟩,
  ⟨824633720831, 437876903032, 413394115637, 260974293178, 2, 2⟩,
  ⟨1649267441663, 599323612829, 565813938096, 413394115637, 1, 3⟩,
  ⟨3298534883327, 1636524128690, 1545021991829, 979208053733, 1, 2⟩,
  ⟨6597069766655, 1636524128690, 1545021991829, 979208053733, 1, 1⟩,
  ⟨13194139533311, 1636524128690, 1545021991829, 979208053733, 1, 1⟩,
  ⟨26388279066623, 43148950958769, 40736385725650, 1545021991829, 1, 7⟩,
  ⟨52776558133247, 43148950958769, 40736385725650, 1545021991829, 1, 4⟩,
  ⟨105553116266495, 43148950958769, 40736385725650, 1545021991829, 1, 3⟩,
  ⟨211106232532991, 43148950958769, 40736385725650, 1545021991829, 1, 2⟩,
  ⟨422212465065983, 217381278922535, 205226950620079, 164490564894429, 1, 2⟩,
  ⟨844424930131967, 217381278922535, 205226950620079, 164490564894429, 1, 1⟩,
  ⟨1688849860263935, 217381278922535, 205226950620079, 164490564894429, 2, 1⟩,
  ⟨3377699720527871, 1564817903416514, 1477325040066203, 205226950620079, 1, 3⟩,
  ⟨6755399441055743, 4911834989172077, 4637202070818688, 3159877030752485, 1, 3⟩,
  ⟨13510798882111487, 4911834989172077, 4637202070818688, 3159877030752485, 1, 2⟩,
  ⟨27021597764222975, 4911834989172077, 4637202070818688, 3159877030752485, 1, 1⟩,
  ⟨54043195528445951, 40859497816793130, 38574941606615707, 4637202070818688, 1, 3⟩,
  ⟨108086391056891903, 40859497816793130, 38574941606615707, 4637202070818688, 1, 2⟩,
  ⟨216172782113783807, 40859497816793130, 38574941606615707, 4637202070818688, 1, 1⟩,
  ⟨432345564227567615, 240245151911586703, 226812447568875554, 38574941606615707, 1, 3⟩,
  ⟨864691128455135231, 240245151911586703, 226812447568875554, 38574941606615707, 1, 2⟩,
  ⟨1729382256910270463, 1962820713109486754, 1853074522157620139, 1626262074588744585, 1, 5⟩,
  ⟨3458764513820540927, 1722575561197900051, 1626262074588744585, 1399449627019869031, 2, 1⟩,
  ⟨6917529027641081855, 3685396274307386805, 3479336596746364724, 1626262074588744585, 1, 2⟩,
  ⟨13835058055282163711, 3685396274307386805, 3479336596746364724, 1626262074588744585, 2, 1⟩,
  ⟨27670116110564327423, 9333613261724260364, 8811747715650349587, 3479336596746364724, 1, 1⟩,
  ⟨55340232221128654847, 9333613261724260364, 8811747715650349587, 3479336596746364724, 2, 1⟩,
  ⟨110680464442257309695, 138281623364666005409, 130549953660166499220, 89970551678661116009, 1, 5⟩,
  ⟨221360928884514619391, 138281623364666005409, 130549953660166499220, 89970551678661116009, 1, 3⟩,
  ⟨442721857769029238783, 138281623364666005409, 130549953660166499220, 89970551678661116009, 1, 1⟩,
  ⟨885443715538058477567, 596109163492977936651, 562779216622171380091, 130549953660166499220, 1, 3⟩,
  ⟨1770887431076116955135, 596109163492977936651, 562779216622171380091, 130549953660166499220, 1, 2⟩,
  ⟨3541774862152233910271, 596109163492977936651, 562779216622171380091, 130549953660166499220, 1, 1⟩,
  ⟨7083549724304467820543, 596109163492977936651, 562779216622171380091, 130549953660166499220, 1, 1⟩,
  ⟨14167099448608935641087, 20129429935396583840725, 19003943411493660423874, 562779216622171380091, 1, 6⟩,
  ⟨28334198897217871282175, 40854969034286145618101, 38570666039609492227839, 19566722628115831803965, 1, 6⟩,
  ⟨56668397794435742564351, 20129429935396583840725, 19003943411493660423874, 562779216622171380091, 1, 3⟩,
  ⟨113336795588871485128703, 40854969034286145618101, 38570666039609492227839, 19566722628115831803965, 1, 1⟩,
  ⟨226673591177742970257407, 142694337038255020695028, 134715941530322137107391, 38570666039609492227839, 1, 3⟩,
  ⟨453347182355485940514815, 142694337038255020695028, 134715941530322137107391, 38570666039609492227839, 1, 2⟩,
  ⟨906694364710971881029631, 142694337038255020695028, 134715941530322137107391, 38570666039609492227839, 1, 1⟩,
  ⟨1813388729421943762059263, 142694337038255020695028, 134715941530322137107391, 38570666039609492227839, 1, 1⟩,
  ⟨3626777458843887524118527, 142694337038255020695028, 134715941530322137107391, 38570666039609492227839, 1, 1⟩,
  ⟨7253554917687775048237055, 142694337038255020695028, 134715941530322137107391, 38570666039609492227839, 1, 1⟩,
  ⟨14507109835375550096474111, 142694337038255020695028, 134715941530322137107391, 38570666039609492227839, 1, 1⟩,
  ⟨29014219670751100192948223, 158146180407420849075709125, 149303833881636537407217067, 149169117940106215270109676, 1, 22⟩,
  ⟨58028439341502200385896447, 158146180407420849075709125, 149303833881636537407217067, 149169117940106215270109676, 1, 11⟩,
  ⟨116056878683004400771792895, 158146180407420849075709125, 149303833881636537407217067, 149169117940106215270109676, 1, 5⟩,
  ⟨232113757366008801543585791, 158146180407420849075709125, 149303833881636537407217067, 149169117940106215270109676, 2, 2⟩,
  ⟨464227514732017603087171583, 158288874744459104096404153, 149438549823166859544324458, 149303833881636537407217067, 1, 2⟩,
  ⟨928455029464035206174343167, 1107879428874175473654134043, 1045935132820637694673163815, 896496582997470835128839357, 1, 5⟩,
  ⟨1856910058928070412348686335, 1107879428874175473654134043, 1045935132820637694673163815, 896496582997470835128839357, 1, 2⟩,
  ⟨3713820117856140824697372671, 1107879428874175473654134043, 1045935132820637694673163815, 896496582997470835128839357, 2, 1⟩,
  ⟨7427640235712281649394745343, 5855974893859795576463478521, 5528552763749522192454467991, 3287243948285079943563815903, 1, 3⟩,
  ⟨14855280471424563298789490687, 5855974893859795576463478521, 5528552763749522192454467991, 3287243948285079943563815903, 1, 2⟩,
  ⟨29710560942849126597578981375, 5855974893859795576463478521, 5528552763749522192454467991, 3287243948285079943563815903, 1, 1⟩,
  ⟨59421121885698253195157962751, 80875769085162962596834565251, 76353803559672672999689388059, 40941178161711097596071928025, 1, 6⟩,
  ⟨118842243771396506390315925503, 80875769085162962596834565251, 76353803559672672999689388059, 40941178161711097596071928025, 1, 3⟩,
  ⟨237684487542793012780631851007, 80875769085162962596834565251, 76353803559672672999689388059, 40941178161711097596071928025, 1, 1⟩,
  ⟨475368975085586025561263702015, 361012973436303433897523804369, 340827839636652267402375012270, 76353803559672672999689388059, 1, 3⟩,
  ⟨950737950171172051122527404031, 361012973436303433897523804369, 340827839636652267402375012270, 76353803559672672999689388059, 1, 1⟩,
  ⟨1000000000000000000000000000003, 361012973436303433897523804369, 340827839636652267402375012270, 76353803559672672999689388059, 1, 1⟩
]

private def rows2 : List Row := [
  ⟨5, 1, 1, 0, 1, 1⟩,
  ⟨11, 13, 12, 1, 1, 5⟩,
  ⟨23, 13, 12, 1, 1, 2⟩,
  ⟨47, 13, 12, 1, 1, 1⟩,
  ⟨95, 13, 12, 1, 2, 1⟩,
  ⟨191, 77, 71, 12, 1, 3⟩,
  ⟨383, 77, 71, 12, 1, 2⟩,
  ⟨767, 398, 367, 296, 1, 2⟩,
  ⟨1535, 398, 367, 296, 2, 1⟩,
  ⟨3071, 873, 805, 367, 1, 2⟩,
  ⟨6143, 4763, 4392, 3587, 1, 3⟩,
  ⟨12287, 4763, 4392, 3587, 1, 2⟩,
  ⟨24575, 4763, 4392, 3587, 1, 1⟩,
  ⟨49151, 58029, 53509, 4392, 1, 5⟩,
  ⟨98303, 58029, 53509, 4392, 1, 2⟩,
  ⟨196607, 58029, 53509, 4392, 1, 1⟩,
  ⟨393215, 227353, 209644, 53509, 1, 2⟩,
  ⟨786431, 227353, 209644, 53509, 1, 1⟩,
  ⟨1572863, 1078736, 994711, 209644, 1, 4⟩,
  ⟨3145727, 1078736, 994711, 209644, 1, 2⟩,
  ⟨6291455, 5621033, 5183199, 4188488, 1, 3⟩,
  ⟨12582911, 5621033, 5183199, 4188488, 2, 1⟩,
  ⟨25165823, 6699769, 6177910, 5183199, 1, 2⟩,
  ⟨50331647, 39119878, 36072749, 29894839, 1, 3⟩,
  ⟨100663295, 39119878, 36072749, 29894839, 2, 1⟩,
  ⟨201326591, 84939525, 78323408, 36072749, 1, 3⟩,
  ⟨402653183, 84939525, 78323408, 36072749, 1, 2⟩,
  ⟨805306367, 378877978, 349366381, 271042973, 1, 2⟩,
  ⟨1610612735, 378877978, 349366381, 271042973, 1, 1⟩,
  ⟨3221225471, 378877978, 349366381, 271042973, 1, 1⟩,
  ⟨6442450943, 5010353239, 4620086361, 349366381, 1, 4⟩,
  ⟨12884901887, 5010353239, 4620086361, 349366381, 1, 3⟩,
  ⟨25769803775, 20420290934, 18829711825, 14209625464, 1, 3⟩,
  ⟨51539607551, 20420290934, 18829711825, 14209625464, 2, 1⟩,
  ⟨103079215103, 71281579280, 65729308197, 42279510011, 1, 3⟩,
  ⟨206158430207, 239275382013, 220637722777, 65729308197, 1, 5⟩,
  ⟨412316860415, 239275382013, 220637722777, 65729308197, 1, 2⟩,
  ⟨824633720831, 239275382013, 220637722777, 65729308197, 1, 1⟩,
  ⟨1649267441663, 2010915279557, 1854280888599, 1037459305688, 1, 5⟩,
  ⟨3298534883327, 2010915279557, 1854280888599, 1037459305688, 1, 3⟩,
  ⟨6597069766655, 2010915279557, 1854280888599, 1037459305688, 1, 1⟩,
  ⟨13194139533311, 2010915279557, 1854280888599, 1037459305688, 1, 1⟩,
  ⟨26388279066623, 25016803303456, 23068192246099, 1854280888599, 1, 5⟩,
  ⟨52776558133247, 25016803303456, 23068192246099, 1854280888599, 1, 3⟩,
  ⟨105553116266495, 127094931796837, 117195242119094, 94127049872995, 1, 5⟩,
  ⟨211106232532991, 102078128493381, 94127049872995, 71058857626896, 2, 1⟩,
  ⟨422212465065983, 127094931796837, 117195242119094, 94127049872995, 1, 2⟩,
  ⟨844424930131967, 127094931796837, 117195242119094, 94127049872995, 1, 1⟩,
  ⟨1688849860263935, 127094931796837, 117195242119094, 94127049872995, 1, 1⟩,
  ⟨3377699720527871, 127094931796837, 117195242119094, 94127049872995, 1, 1⟩,
  ⟨6755399441055743, 127094931796837, 117195242119094, 94127049872995, 1, 1⟩,
  ⟨13510798882111487, 127094931796837, 117195242119094, 94127049872995, 1, 1⟩,
  ⟨27021597764222975, 127094931796837, 117195242119094, 94127049872995, 1, 1⟩,
  ⟨54043195528445951, 127094931796837, 117195242119094, 94127049872995, 1, 1⟩,
  ⟨108086391056891903, 127094931796837, 117195242119094, 94127049872995, 1, 1⟩,
  ⟨216172782113783807, 1208520689652819577, 1114386489118218747, 1114269293876099653, 1, 23⟩,
  ⟨432345564227567615, 1208520689652819577, 1114386489118218747, 1114269293876099653, 1, 12⟩,
  ⟨864691128455135231, 1208520689652819577, 1114386489118218747, 1114269293876099653, 1, 6⟩,
  ⟨1729382256910270463, 1208520689652819577, 1114386489118218747, 1114269293876099653, 1, 3⟩,
  ⟨3458764513820540927, 1208520689652819577, 1114386489118218747, 1114269293876099653, 1, 1⟩,
  ⟨6917529027641081855, 1208520689652819577, 1114386489118218747, 1114269293876099653, 2, 1⟩,
  ⟨13835058055282163711, 6042730543195894722, 5572049640833212829, 1114386489118218747, 1, 1⟩,
  ⟨27670116110564327423, 6042730543195894722, 5572049640833212829, 1114386489118218747, 2, 1⟩,
  ⟨55340232221128654847, 16919670939934864589, 15601762433381419740, 5572049640833212829, 1, 2⟩,
  ⟨110680464442257309695, 16919670939934864589, 15601762433381419740, 5572049640833212829, 1, 1⟩,
  ⟨221360928884514619391, 16919670939934864589, 15601762433381419740, 5572049640833212829, 1, 1⟩,
  ⟨442721857769029238783, 1359616405737985061842, 1253713044311346792029, 1238111281877965372289, 1, 13⟩,
  ⟨885443715538058477567, 1359616405737985061842, 1253713044311346792029, 1238111281877965372289, 1, 6⟩,
  ⟨1770887431076116955135, 1359616405737985061842, 1253713044311346792029, 1238111281877965372289, 1, 3⟩,
  ⟨3541774862152233910271, 1359616405737985061842, 1253713044311346792029, 1238111281877965372289, 2, 1⟩,
  ⟨7083549724304467820543, 2736152482415904988273, 2523027851056075003798, 1253713044311346792029, 1, 2⟩,
  ⟨14167099448608935641087, 2736152482415904988273, 2523027851056075003798, 1253713044311346792029, 1, 1⟩,
  ⟨28334198897217871282175, 2736152482415904988273, 2523027851056075003798, 1253713044311346792029, 1, 1⟩,
  ⟨56668397794435742564351, 2736152482415904988273, 2523027851056075003798, 1253713044311346792029, 1, 1⟩,
  ⟨113336795588871485128703, 2736152482415904988273, 2523027851056075003798, 1253713044311346792029, 1, 1⟩,
  ⟨226673591177742970257407, 2736152482415904988273, 2523027851056075003798, 1253713044311346792029, 1, 1⟩,
  ⟨453347182355485940514815, 2736152482415904988273, 2523027851056075003798, 1253713044311346792029, 1, 1⟩,
  ⟨906694364710971881029631, 2736152482415904988273, 2523027851056075003798, 1253713044311346792029, 1, 1⟩,
  ⟨1813388729421943762059263, 8713286040088919402587663, 8034589992569287540304601, 2523027851056075003798, 1, 20⟩,
  ⟨3626777458843887524118527, 8713286040088919402587663, 8034589992569287540304601, 2523027851056075003798, 1, 10⟩,
  ⟨7253554917687775048237055, 8713286040088919402587663, 8034589992569287540304601, 2523027851056075003798, 1, 5⟩,
  ⟨14507109835375550096474111, 8713286040088919402587663, 8034589992569287540304601, 2523027851056075003798, 1, 3⟩,
  ⟨29014219670751100192948223, 8713286040088919402587663, 8034589992569287540304601, 2523027851056075003798, 1, 2⟩,
  ⟨58028439341502200385896447, 104562168633549448736040229, 96417602938682506558659010, 88383012946113219018354409, 1, 7⟩,
  ⟨116056878683004400771792895, 104562168633549448736040229, 96417602938682506558659010, 88383012946113219018354409, 1, 3⟩,
  ⟨232113757366008801543585791, 104562168633549448736040229, 96417602938682506558659010, 88383012946113219018354409, 2, 1⟩,
  ⟨464227514732017603087171583, 217837623307187816874668121, 200869795869934300657622621, 96417602938682506558659010, 2, 1⟩,
  ⟨928455029464035206174343167, 1211176857249666371914556160, 1116835762273492584927381317, 811513773472306490170795085, 1, 6⟩,
  ⟨1856910058928070412348686335, 1211176857249666371914556160, 1116835762273492584927381317, 811513773472306490170795085, 1, 3⟩,
  ⟨3713820117856140824697372671, 1211176857249666371914556160, 1116835762273492584927381317, 811513773472306490170795085, 1, 2⟩,
  ⟨7427640235712281649394745343, 1211176857249666371914556160, 1116835762273492584927381317, 811513773472306490170795085, 1, 1⟩,
  ⟨14855280471424563298789490687, 25765827080223819995218975373, 23758872996544530378231593889, 1116835762273492584927381317, 1, 7⟩,
  ⟨29710560942849126597578981375, 25765827080223819995218975373, 23758872996544530378231593889, 1116835762273492584927381317, 1, 4⟩,
  ⟨59421121885698253195157962751, 25765827080223819995218975373, 23758872996544530378231593889, 1116835762273492584927381317, 1, 2⟩,
  ⟨118842243771396506390315925503, 25765827080223819995218975373, 23758872996544530378231593889, 1116835762273492584927381317, 1, 2⟩,
  ⟨237684487542793012780631851007, 258869447659487866324104309890, 238705565727718796367243320207, 214946692731174265989011726318, 1, 5⟩,
  ⟨475368975085586025561263702015, 258869447659487866324104309890, 238705565727718796367243320207, 214946692731174265989011726318, 1, 2⟩,
  ⟨950737950171172051122527404031, 1061243617718175285291636214933, 978581135907419715847204874717, 238705565727718796367243320207, 1, 5⟩,
  ⟨1000000000000000000000000000003, 802374170058687418967531905043, 739875570179700919479961554510, 238705565727718796367243320207, 1, 2⟩
]

private def rows3 : List Row := [
  ⟨5, 1, 1, 0, 1, 1⟩,
  ⟨11, 7, 6, 1, 1, 4⟩,
  ⟨23, 8, 7, 1, 1, 1⟩,
  ⟨47, 31, 27, 7, 1, 2⟩,
  ⟨95, 31, 27, 7, 2, 1⟩,
  ⟨191, 85, 74, 27, 1, 2⟩,
  ⟨383, 85, 74, 27, 2, 1⟩,
  ⟨767, 309, 269, 74, 1, 2⟩,
  ⟨1535, 309, 269, 74, 1, 2⟩,
  ⟨3071, 309, 269, 74, 1, 1⟩,
  ⟨6143, 7810, 6799, 6530, 1, 5⟩,
  ⟨12287, 7810, 6799, 6530, 2, 2⟩,
  ⟨24575, 8119, 7068, 6799, 1, 2⟩,
  ⟨49151, 40286, 35071, 28003, 1, 3⟩,
  ⟨98303, 40286, 35071, 28003, 1, 1⟩,
  ⟨196607, 40286, 35071, 28003, 2, 1⟩,
  ⟨393215, 128977, 112281, 35071, 1, 3⟩,
  ⟨786431, 427217, 371914, 259633, 1, 2⟩,
  ⟨1572863, 427217, 371914, 259633, 1, 1⟩,
  ⟨3145727, 3119496, 2715679, 371914, 1, 4⟩,
  ⟨6291455, 3119496, 2715679, 371914, 1, 3⟩,
  ⟨12582911, 3119496, 2715679, 371914, 1, 2⟩,
  ⟨25165823, 3119496, 2715679, 371914, 1, 1⟩,
  ⟨50331647, 3119496, 2715679, 371914, 1, 1⟩,
  ⟨100663295, 162641009, 141587222, 138871543, 1, 6⟩,
  ⟨201326591, 162641009, 141587222, 138871543, 1, 3⟩,
  ⟨402653183, 162641009, 141587222, 138871543, 2, 1⟩,
  ⟨805306367, 494162019, 430193024, 285890123, 1, 2⟩,
  ⟨1610612735, 494162019, 430193024, 285890123, 1, 1⟩,
  ⟨3221225471, 3790655143, 3299956970, 1865074997, 1, 5⟩,
  ⟨6442450943, 3790655143, 3299956970, 1865074997, 1, 3⟩,
  ⟨12884901887, 3790655143, 3299956970, 1865074997, 1, 1⟩,
  ⟨25769803775, 3790655143, 3299956970, 1865074997, 1, 1⟩,
  ⟨51539607551, 3790655143, 3299956970, 1865074997, 1, 1⟩,
  ⟨103079215103, 120806802557, 105168430016, 54234193493, 1, 5⟩,
  ⟨206158430207, 120806802557, 105168430016, 54234193493, 1, 2⟩,
  ⟨412316860415, 120806802557, 105168430016, 54234193493, 2, 1⟩,
  ⟨824633720831, 1321293517841, 1150252816236, 888981719681, 1, 7⟩,
  ⟨1649267441663, 1321293517841, 1150252816236, 888981719681, 1, 4⟩,
  ⟨3298534883327, 1321293517841, 1150252816236, 888981719681, 1, 2⟩,
  ⟨6597069766655, 1321293517841, 1150252816236, 888981719681, 1, 1⟩,
  ⟨13194139533311, 1321293517841, 1150252816236, 888981719681, 1, 1⟩,
  ⟨26388279066623, 44202929446395, 38480885128898, 19815568972567, 1, 7⟩,
  ⟨52776558133247, 21440817964277, 18665316156331, 1150252816236, 1, 3⟩,
  ⟨105553116266495, 44202929446395, 38480885128898, 19815568972567, 1, 2⟩,
  ⟨211106232532991, 44202929446395, 38480885128898, 19815568972567, 1, 1⟩,
  ⟨422212465065983, 375064253535437, 326512397187515, 38480885128898, 1, 4⟩,
  ⟨844424930131967, 375064253535437, 326512397187515, 38480885128898, 1, 1⟩,
  ⟨1688849860263935, 1080989831159916, 941056306433647, 326512397187515, 1, 3⟩,
  ⟨3377699720527871, 1080989831159916, 941056306433647, 326512397187515, 1, 1⟩,
  ⟨6755399441055743, 1080989831159916, 941056306433647, 326512397187515, 1, 1⟩,
  ⟨13510798882111487, 11515823889223639, 10025106973582602, 941056306433647, 1, 4⟩,
  ⟨27021597764222975, 11515823889223639, 10025106973582602, 941056306433647, 1, 2⟩,
  ⟨54043195528445951, 11515823889223639, 10025106973582602, 941056306433647, 1, 2⟩,
  ⟨108086391056891903, 11515823889223639, 10025106973582602, 941056306433647, 1, 1⟩,
  ⟨216172782113783807, 254429115394079974, 221493409725250891, 211468302751668289, 1, 6⟩,
  ⟨432345564227567615, 242913291504856335, 211468302751668289, 201443195778085687, 2, 1⟩,
  ⟨864691128455135231, 497342406898936309, 432961712476919180, 211468302751668289, 2, 1⟩,
  ⟨1729382256910270463, 751771522293016283, 654455122202170071, 432961712476919180, 1, 2⟩,
  ⟨3458764513820540927, 751771522293016283, 654455122202170071, 432961712476919180, 1, 1⟩,
  ⟨6917529027641081855, 751771522293016283, 654455122202170071, 432961712476919180, 1, 1⟩,
  ⟨13835058055282163711, 751771522293016283, 654455122202170071, 432961712476919180, 1, 1⟩,
  ⟨27670116110564327423, 106497127050214232212, 92711133942982899191, 92056678820780729120, 1, 16⟩,
  ⟨55340232221128654847, 106497127050214232212, 92711133942982899191, 92056678820780729120, 1, 8⟩,
  ⟨110680464442257309695, 106497127050214232212, 92711133942982899191, 92056678820780729120, 1, 4⟩,
  ⟨221360928884514619391, 106497127050214232212, 92711133942982899191, 92056678820780729120, 2, 1⟩,
  ⟨442721857769029238783, 213746025622721480707, 186076723008167968453, 92711133942982899191, 1, 3⟩,
  ⟨885443715538058477567, 213746025622721480707, 186076723008167968453, 92711133942982899191, 1, 2⟩,
  ⟨1770887431076116955135, 961481229541100155040, 837018025975654773003, 650941302967486804550, 2, 1⟩,
  ⟨3541774862152233910271, 1175227255163821635747, 1023094748983822741456, 837018025975654773003, 1, 2⟩,
  ⟨7083549724304467820543, 5662390250196386698028, 4929397021910945738827, 3906302272927122997371, 1, 3⟩,
  ⟨14167099448608935641087, 5662390250196386698028, 4929397021910945738827, 3906302272927122997371, 2, 1⟩,
  ⟨28334198897217871282175, 12500007755556595031803, 10881888792805714219110, 4929397021910945738827, 1, 3⟩,
  ⟨56668397794435742564351, 30662405761309576761634, 26693174607522374177047, 15811285814716659957937, 1, 3⟩,
  ⟨113336795588871485128703, 30662405761309576761634, 26693174607522374177047, 15811285814716659957937, 1, 2⟩,
  ⟨226673591177742970257407, 30662405761309576761634, 26693174607522374177047, 15811285814716659957937, 1, 2⟩,
  ⟨453347182355485940514815, 539423295948015786677609, 469595254142597020967736, 442902079535074646790689, 1, 5⟩,
  ⟨906694364710971881029631, 539423295948015786677609, 469595254142597020967736, 442902079535074646790689, 2, 1⟩,
  ⟨1813388729421943762059263, 2249680401075991876995338, 1958460540392955206402085, 1462172111642835811257302, 1, 5⟩,
  ⟨3626777458843887524118527, 2249680401075991876995338, 1958460540392955206402085, 1462172111642835811257302, 1, 2⟩,
  ⟨7253554917687775048237055, 2249680401075991876995338, 1958460540392955206402085, 1462172111642835811257302, 2, 1⟩,
  ⟨14507109835375550096474111, 7319126904937300994425257, 6371670049928985014351038, 1958460540392955206402085, 1, 3⟩,
  ⟨29014219670751100192948223, 7319126904937300994425257, 6371670049928985014351038, 1958460540392955206402085, 1, 2⟩,
  ⟨58028439341502200385896447, 31526188020825195854696366, 27445140740108895263806237, 21073470690179910249455199, 2, 1⟩,
  ⟨116056878683004400771792895, 148062132798112686402061235, 128895573110222536098278062, 95078762320184655820120787, 1, 5⟩,
  ⟨232113757366008801543585791, 148062132798112686402061235, 128895573110222536098278062, 95078762320184655820120787, 2, 2⟩,
  ⟨464227514732017603087171583, 186907447723875183251182858, 162712383900260416376435337, 128895573110222536098278062, 1, 3⟩,
  ⟨928455029464035206174343167, 708784475969738236155609809, 617032724811003785227584073, 454320340910743368851148736, 1, 3⟩,
  ⟨1856910058928070412348686335, 2313260875633089891718012285, 2013810558333271772059187556, 617032724811003785227584073, 1, 5⟩,
  ⟨3713820117856140824697372671, 2313260875633089891718012285, 2013810558333271772059187556, 617032724811003785227584073, 1, 2⟩,
  ⟨7427640235712281649394745343, 2313260875633089891718012285, 2013810558333271772059187556, 617032724811003785227584073, 2, 1⟩,
  ⟨14855280471424563298789490687, 10148735426225972986278841807, 8834987342044351289840769634, 5424398950188811530949978595, 1, 3⟩,
  ⟨29710560942849126597578981375, 10148735426225972986278841807, 8834987342044351289840769634, 5424398950188811530949978595, 1, 2⟩,
  ⟨59421121885698253195157962751, 10148735426225972986278841807, 8834987342044351289840769634, 5424398950188811530949978595, 1, 1⟩,
  ⟨118842243771396506390315925503, 10148735426225972986278841807, 8834987342044351289840769634, 5424398950188811530949978595, 1, 1⟩,
  ⟨237684487542793012780631851007, 348974741766979523080761036199, 303800158021363483613476958595, 8834987342044351289840769634, 1, 6⟩,
  ⟨475368975085586025561263702015, 348974741766979523080761036199, 303800158021363483613476958595, 8834987342044351289840769634, 1, 3⟩,
  ⟨950737950171172051122527404031, 348974741766979523080761036199, 303800158021363483613476958595, 8834987342044351289840769634, 1, 2⟩,
  ⟨1000000000000000000000000000003, 348974741766979523080761036199, 303800158021363483613476958595, 8834987342044351289840769634, 1, 1⟩
]

private def rows4 : List Row := [
  ⟨5, 1, 1, 0, 2, 1⟩,
  ⟨11, 5, 4, 1, 1, 2⟩,
  ⟨23, 5, 4, 1, 1, 2⟩,
  ⟨47, 71, 57, 53, 1, 6⟩,
  ⟨95, 71, 57, 53, 1, 3⟩,
  ⟨191, 71, 57, 53, 2, 1⟩,
  ⟨383, 218, 175, 57, 2, 2⟩,
  ⟨767, 365, 293, 175, 1, 3⟩,
  ⟨1535, 1313, 1054, 761, 1, 3⟩,
  ⟨3071, 1313, 1054, 761, 2, 1⟩,
  ⟨6143, 2991, 2401, 1054, 1, 3⟩,
  ⟨12287, 2991, 2401, 1054, 1, 2⟩,
  ⟨24575, 2991, 2401, 1054, 1, 1⟩,
  ⟨49151, 88052, 70683, 68282, 1, 7⟩,
  ⟨98303, 88052, 70683, 68282, 1, 4⟩,
  ⟨196607, 88052, 70683, 68282, 1, 1⟩,
  ⟨393215, 267147, 214450, 70683, 1, 3⟩,
  ⟨786431, 267147, 214450, 70683, 1, 1⟩,
  ⟨1572863, 267147, 214450, 70683, 1, 1⟩,
  ⟨3145727, 2316271, 1859367, 214450, 1, 3⟩,
  ⟨6291455, 2316271, 1859367, 214450, 1, 1⟩,
  ⟨12582911, 2316271, 1859367, 214450, 2, 1⟩,
  ⟨25165823, 13630479, 10941752, 1859367, 1, 4⟩,
  ⟨50331647, 29577229, 23742871, 12801119, 1, 2⟩,
  ⟨100663295, 29577229, 23742871, 12801119, 2, 1⟩,
  ⟨201326591, 72784937, 58427494, 23742871, 1, 2⟩,
  ⟨402653183, 72784937, 58427494, 23742871, 1, 1⟩,
  ⟨805306367, 72784937, 58427494, 23742871, 1, 1⟩,
  ⟨1610612735, 1426121511, 1144807009, 58427494, 1, 4⟩,
  ⟨3221225471, 1426121511, 1144807009, 58427494, 1, 3⟩,
  ⟨6442450943, 1426121511, 1144807009, 58427494, 1, 2⟩,
  ⟨12884901887, 17186243069, 13796111602, 12651304593, 1, 6⟩,
  ⟨25769803775, 17186243069, 13796111602, 12651304593, 1, 3⟩,
  ⟨51539607551, 17186243069, 13796111602, 12651304593, 1, 2⟩,
  ⟨103079215103, 17186243069, 13796111602, 12651304593, 1, 1⟩,
  ⟨206158430207, 17186243069, 13796111602, 12651304593, 1, 1⟩,
  ⟨412316860415, 1324766837824, 1063445400363, 13796111602, 1, 14⟩,
  ⟨824633720831, 1324766837824, 1063445400363, 13796111602, 1, 7⟩,
  ⟨1649267441663, 2666719918717, 2140686912328, 1077241511965, 1, 7⟩,
  ⟨3298534883327, 2666719918717, 2140686912328, 1077241511965, 1, 4⟩,
  ⟨6597069766655, 2666719918717, 2140686912328, 1077241511965, 1, 2⟩,
  ⟨13194139533311, 2666719918717, 2140686912328, 1077241511965, 1, 1⟩,
  ⟨26388279066623, 2666719918717, 2140686912328, 1077241511965, 1, 1⟩,
  ⟨52776558133247, 90651290993309, 72769558907550, 37455122909939, 1, 7⟩,
  ⟨105553116266495, 43992285537296, 35314435997611, 2140686912328, 1, 3⟩,
  ⟨211106232532991, 90651290993309, 72769558907550, 37455122909939, 2, 1⟩,
  ⟨422212465065983, 225294867523914, 180853553812711, 72769558907550, 1, 2⟩,
  ⟨844424930131967, 225294867523914, 180853553812711, 72769558907550, 1, 1⟩,
  ⟨1688849860263935, 225294867523914, 180853553812711, 72769558907550, 1, 1⟩,
  ⟨3377699720527871, 3739361456913229, 3001740855908537, 180853553812711, 1, 4⟩,
  ⟨6755399441055743, 3739361456913229, 3001740855908537, 180853553812711, 1, 2⟩,
  ⟨13510798882111487, 3739361456913229, 3001740855908537, 180853553812711, 2, 1⟩,
  ⟨27021597764222975, 25499645595820861, 20469625329921626, 14646997171917263, 1, 4⟩,
  ⟨54043195528445951, 25499645595820861, 20469625329921626, 14646997171917263, 1, 2⟩,
  ⟨108086391056891903, 25499645595820861, 20469625329921626, 14646997171917263, 1, 1⟩,
  ⟨216172782113783807, 25499645595820861, 20469625329921626, 14646997171917263, 1, 1⟩,
  ⟨432345564227567615, 364248466387794598, 292397382776907127, 20469625329921626, 1, 4⟩,
  ⟨864691128455135231, 364248466387794598, 292397382776907127, 20469625329921626, 1, 3⟩,
  ⟨1729382256910270463, 2210990443922588449, 1774853921991364388, 1482456539214457261, 1, 6⟩,
  ⟨3458764513820540927, 1846741977534793851, 1482456539214457261, 1190059156437550134, 2, 1⟩,
  ⟨6917529027641081855, 2210990443922588449, 1774853921991364388, 1482456539214457261, 1, 3⟩,
  ⟨13835058055282163711, 8479713309302559198, 6807018305188550425, 5032164383197186037, 1, 2⟩,
  ⟨27670116110564327423, 8479713309302559198, 6807018305188550425, 5032164383197186037, 2, 1⟩,
  ⟨55340232221128654847, 27650130371830266043, 22195908837557015663, 6807018305188550425, 2, 1⟩,
  ⟨110680464442257309695, 74470677806188238931, 59780708207482496564, 22195908837557015663, 1, 2⟩,
  ⟨221360928884514619391, 74470677806188238931, 59780708207482496564, 22195908837557015663, 2, 1⟩,
  ⟨442721857769029238783, 195761903046734450750, 157146215784890474029, 59780708207482496564, 2, 1⟩,
  ⟨885443715538058477567, 317053128287280662569, 254511723362298451494, 157146215784890474029, 1, 2⟩,
  ⟨1770887431076116955135, 317053128287280662569, 254511723362298451494, 157146215784890474029, 1, 2⟩,
  ⟨3541774862152233910271, 1781027544483137763595, 1429704832596382731499, 1175193109234084280005, 3, 1⟩,
  ⟨7083549724304467820543, 2098080672770418426164, 1684216555958681182993, 1429704832596382731499, 1, 2⟩,
  ⟨14167099448608935641087, 2098080672770418426164, 1684216555958681182993, 1429704832596382731499, 1, 1⟩,
  ⟨28334198897217871282175, 2098080672770418426164, 1684216555958681182993, 1429704832596382731499, 1, 1⟩,
  ⟨56668397794435742564351, 2098080672770418426164, 1684216555958681182993, 1429704832596382731499, 1, 1⟩,
  ⟨113336795588871485128703, 2098080672770418426164, 1684216555958681182993, 1429704832596382731499, 1, 1⟩,
  ⟨226673591177742970257407, 973192379037186869077527, 781221970241465770457258, 779537753685507089274265, 1, 17⟩,
  ⟨453347182355485940514815, 973192379037186869077527, 781221970241465770457258, 779537753685507089274265, 1, 9⟩,
  ⟨906694364710971881029631, 973192379037186869077527, 781221970241465770457258, 779537753685507089274265, 2, 4⟩,
  ⟨1813388729421943762059263, 973192379037186869077527, 781221970241465770457258, 779537753685507089274265, 3, 1⟩,
  ⟨3626777458843887524118527, 975290459709957287503691, 782906186797424451640251, 781221970241465770457258, 1, 2⟩,
  ⟨7253554917687775048237055, 975290459709957287503691, 782906186797424451640251, 781221970241465770457258, 1, 1⟩,
  ⟨14507109835375550096474111, 975290459709957287503691, 782906186797424451640251, 781221970241465770457258, 1, 1⟩,
  ⟨29014219670751100192948223, 975290459709957287503691, 782906186797424451640251, 781221970241465770457258, 1, 1⟩,
  ⟨58028439341502200385896447, 370608276609110998832976416, 297502666766465332942112387, 296719760579667908490472136, 1, 26⟩,
  ⟨116056878683004400771792895, 370608276609110998832976416, 297502666766465332942112387, 296719760579667908490472136, 1, 13⟩,
  ⟨232113757366008801543585791, 370608276609110998832976416, 297502666766465332942112387, 296719760579667908490472136, 1, 7⟩,
  ⟨464227514732017603087171583, 370608276609110998832976416, 297502666766465332942112387, 296719760579667908490472136, 1, 3⟩,
  ⟨928455029464035206174343167, 370608276609110998832976416, 297502666766465332942112387, 296719760579667908490472136, 1, 1⟩,
  ⟨1856910058928070412348686335, 1112800120287042953786432939, 893290906486193423277977412, 297502666766465332942112387, 1, 3⟩,
  ⟨3713820117856140824697372671, 1112800120287042953786432939, 893290906486193423277977412, 297502666766465332942112387, 1, 2⟩,
  ⟨7427640235712281649394745343, 5934608878044325767765141111, 4763957199197432449331999447, 3870666292711239026054022035, 1, 3⟩,
  ⟨14855280471424563298789490687, 5934608878044325767765141111, 4763957199197432449331999447, 3870666292711239026054022035, 1, 1⟩,
  ⟨29710560942849126597578981375, 18916626754420020257081856272, 15185162504078490771273975753, 4763957199197432449331999447, 1, 3⟩,
  ⟨59421121885698253195157962751, 18916626754420020257081856272, 15185162504078490771273975753, 4763957199197432449331999447, 1, 2⟩,
  ⟨118842243771396506390315925503, 214017503176664548595665560103, 171800744744060830933345732730, 156615582239982340162071756977, 1, 7⟩,
  ⟨237684487542793012780631851007, 214017503176664548595665560103, 171800744744060830933345732730, 156615582239982340162071756977, 2, 3⟩,
  ⟨475368975085586025561263702015, 214017503176664548595665560103, 171800744744060830933345732730, 156615582239982340162071756977, 3, 1⟩,
  ⟨950737950171172051122527404031, 232934129931084568852747416375, 186985907248139321704619708483, 171800744744060830933345732730, 1, 2⟩,
  ⟨1000000000000000000000000000003, 232934129931084568852747416375, 186985907248139321704619708483, 171800744744060830933345732730, 1, 1⟩
]

private def rows5 : List Row := [
  ⟨5, 4, 3, 1, 1, 4⟩,
  ⟨11, 4, 3, 1, 1, 2⟩,
  ⟨23, 33, 25, 22, 1, 6⟩,
  ⟨47, 29, 22, 19, 2, 2⟩,
  ⟨95, 95, 72, 47, 1, 4⟩,
  ⟨191, 95, 72, 47, 1, 2⟩,
  ⟨383, 318, 241, 72, 1, 3⟩,
  ⟨767, 318, 241, 72, 2, 1⟩,
  ⟨1535, 859, 651, 241, 1, 3⟩,
  ⟨3071, 859, 651, 241, 1, 3⟩,
  ⟨6143, 3754, 2845, 2194, 1, 3⟩,
  ⟨12287, 3754, 2845, 2194, 1, 2⟩,
  ⟨24575, 3754, 2845, 2194, 1, 1⟩,
  ⟨49151, 3754, 2845, 2194, 1, 1⟩,
  ⟨98303, 214837, 162816, 2845, 1, 9⟩,
  ⟨196607, 214837, 162816, 2845, 1, 5⟩,
  ⟨393215, 214837, 162816, 2845, 1, 3⟩,
  ⟨786431, 214837, 162816, 2845, 1, 1⟩,
  ⟨1572863, 214837, 162816, 2845, 1, 1⟩,
  ⟨3145727, 6652439, 5041606, 2602211, 1, 9⟩,
  ⟨6291455, 9871240, 7481001, 5041606, 1, 7⟩,
  ⟨12582911, 6652439, 5041606, 2602211, 2, 2⟩,
  ⟨25165823, 16523679, 12522607, 5041606, 1, 3⟩,
  ⟨50331647, 16523679, 12522607, 5041606, 2, 1⟩,
  ⟨100663295, 59442277, 45048822, 12522607, 1, 3⟩,
  ⟨201326591, 313735064, 237766717, 192717895, 1, 7⟩,
  ⟨402653183, 313735064, 237766717, 192717895, 1, 3⟩,
  ⟨805306367, 313735064, 237766717, 192717895, 1, 2⟩,
  ⟨1610612735, 313735064, 237766717, 192717895, 2, 1⟩,
  ⟨3221225471, 1941852661, 1471649124, 237766717, 1, 4⟩,
  ⟨6442450943, 4197440386, 3181064965, 1709415841, 1, 2⟩,
  ⟨12884901887, 4197440386, 3181064965, 1709415841, 2, 1⟩,
  ⟨25769803775, 10336733433, 7833779054, 3181064965, 2, 1⟩,
  ⟨51539607551, 37149493346, 28154051251, 7833779054, 1, 2⟩,
  ⟨103079215103, 37149493346, 28154051251, 7833779054, 2, 1⟩,
  ⟨206158430207, 63962253259, 48474323448, 28154051251, 1, 2⟩,
  ⟨412316860415, 548847519418, 415948638835, 367474315387, 1, 5⟩,
  ⟨824633720831, 548847519418, 415948638835, 367474315387, 2, 2⟩,
  ⟨1649267441663, 1774467064772, 1344794563401, 880371601118, 1, 4⟩,
  ⟨3298534883327, 1774467064772, 1344794563401, 880371601118, 1, 2⟩,
  ⟨6597069766655, 1774467064772, 1344794563401, 880371601118, 2, 1⟩,
  ⟨13194139533311, 5936210966993, 4498806652486, 1344794563401, 1, 2⟩,
  ⟨26388279066623, 5936210966993, 4498806652486, 1344794563401, 1, 1⟩,
  ⟨52776558133247, 39779009704179, 30146852004001, 4498806652486, 1, 3⟩,
  ⟨105553116266495, 39779009704179, 30146852004001, 4498806652486, 1, 1⟩,
  ⟨211106232532991, 232737847258081, 176382305371520, 30146852004001, 1, 4⟩,
  ⟨422212465065983, 232737847258081, 176382305371520, 30146852004001, 2, 2⟩,
  ⟨844424930131967, 425696684811983, 322617758739039, 176382305371520, 1, 3⟩,
  ⟨1688849860263935, 1509827901694030, 1144235581588637, 821617822849598, 1, 4⟩,
  ⟨3377699720527871, 1509827901694030, 1144235581588637, 821617822849598, 1, 2⟩,
  ⟨6755399441055743, 11420188681482176, 8654884588598537, 4899560085093587, 1, 7⟩,
  ⟨13510798882111487, 6465008291588103, 4899560085093587, 1144235581588637, 2, 1⟩,
  ⟨27021597764222975, 40725574336034631, 30864213850889198, 22209329262290661, 1, 6⟩,
  ⟨54043195528445951, 40725574336034631, 30864213850889198, 22209329262290661, 1, 3⟩,
  ⟨108086391056891903, 40725574336034631, 30864213850889198, 22209329262290661, 1, 2⟩,
  ⟨216172782113783807, 40725574336034631, 30864213850889198, 22209329262290661, 1, 1⟩,
  ⟨432345564227567615, 296499209033724593, 224704381544822923, 30864213850889198, 1, 4⟩,
  ⟨864691128455135231, 1226722410470933003, 929681740030180890, 704977358485357967, 1, 5⟩,
  ⟨1729382256910270463, 1226722410470933003, 929681740030180890, 704977358485357967, 2, 2⟩,
  ⟨3458764513820540927, 1523221619504657596, 1154386121575003813, 929681740030180890, 1, 3⟩,
  ⟨6917529027641081855, 1523221619504657596, 1154386121575003813, 929681740030180890, 1, 2⟩,
  ⟨13835058055282163711, 16458938605517508963, 12473542955780219020, 11319156834205215207, 1, 4⟩,
  ⟨27670116110564327423, 16458938605517508963, 12473542955780219020, 11319156834205215207, 2, 1⟩,
  ⟨55340232221128654847, 52423259055561842081, 39729401110490664686, 26101472033135441853, 1, 3⟩,
  ⟨110680464442257309695, 52423259055561842081, 39729401110490664686, 26101472033135441853, 2, 1⟩,
  ⟨221360928884514619391, 70405419280584008640, 53357330187845887519, 39729401110490664686, 1, 2⟩,
  ⟨442721857769029238783, 615666613300233911201, 466588042613257764838, 413230712425411877319, 1, 6⟩,
  ⟨885443715538058477567, 615666613300233911201, 466588042613257764838, 413230712425411877319, 1, 2⟩,
  ⟨1770887431076116955135, 615666613300233911201, 466588042613257764838, 413230712425411877319, 2, 1⟩,
  ⟨3541774862152233910271, 5822621196824441235369, 4412721704270703433618, 3426188288856342016423, 1, 7⟩,
  ⟨7083549724304467820543, 5822621196824441235369, 4412721704270703433618, 3426188288856342016423, 1, 3⟩,
  ⟨14167099448608935641087, 5822621196824441235369, 4412721704270703433618, 3426188288856342016423, 2, 1⟩,
  ⟨28334198897217871282175, 12946981039529934301780, 9811976823955768284431, 4412721704270703433618, 1, 2⟩,
  ⟨56668397794435742564351, 12946981039529934301780, 9811976823955768284431, 4412721704270703433618, 1, 1⟩,
  ⟨113336795588871485128703, 260241359436479737866642, 197226069894529727105815, 103519023359242747695123, 1, 9⟩,
  ⟨226673591177742970257407, 123647189198474901782431, 93707046535286979410692, 9811976823955768284431, 1, 4⟩,
  ⟨453347182355485940514815, 260241359436479737866642, 197226069894529727105815, 103519023359242747695123, 1, 2⟩,
  ⟨906694364710971881029631, 260241359436479737866642, 197226069894529727105815, 103519023359242747695123, 2, 1⟩,
  ⟨1813388729421943762059263, 1548501175579348492898072, 1173544442543222594350459, 685385256218876160728137, 1, 3⟩,
  ⟨3626777458843887524118527, 1548501175579348492898072, 1173544442543222594350459, 685385256218876160728137, 2, 1⟩,
  ⟨7253554917687775048237055, 5933763342880914233725646, 4496951700278360650296021, 2835248071410791622323240, 1, 3⟩,
  ⟨14507109835375550096474111, 5933763342880914233725646, 4496951700278360650296021, 2835248071410791622323240, 2, 1⟩,
  ⟨29014219670751100192948223, 14060157769412611337865079, 10655607029424290328564823, 4496951700278360650296021, 2, 1⟩,
  ⟨58028439341502200385896447, 22186552195944308442004512, 16814262358570220006833625, 10655607029424290328564823, 1, 2⟩,
  ⟨116056878683004400771792895, 22186552195944308442004512, 16814262358570220006833625, 10655607029424290328564823, 1, 1⟩,
  ⟨232113757366008801543585791, 22186552195944308442004512, 16814262358570220006833625, 10655607029424290328564823, 1, 1⟩,
  ⟨464227514732017603087171583, 22186552195944308442004512, 16814262358570220006833625, 10655607029424290328564823, 1, 1⟩,
  ⟨928455029464035206174343167, 2055222959796288988002280183, 1557567744017884530957258323, 1540753481659314310950424698, 1, 9⟩,
  ⟨1856910058928070412348686335, 2055222959796288988002280183, 1557567744017884530957258323, 1540753481659314310950424698, 2, 4⟩,
  ⟨3713820117856140824697372671, 2055222959796288988002280183, 1557567744017884530957258323, 1540753481659314310950424698, 3, 1⟩,
  ⟨7427640235712281649394745343, 2077409511992233296444284695, 1574382006376454750964091948, 1557567744017884530957258323, 1, 2⟩,
  ⟨14855280471424563298789490687, 2077409511992233296444284695, 1574382006376454750964091948, 1557567744017884530957258323, 1, 1⟩,
  ⟨29710560942849126597578981375, 56067870271594354695553682253, 42491499909805708056023648971, 40917117903429253305059557023, 1, 8⟩,
  ⟨59421121885698253195157962751, 56067870271594354695553682253, 42491499909805708056023648971, 40917117903429253305059557023, 1, 4⟩,
  ⟨118842243771396506390315925503, 56067870271594354695553682253, 42491499909805708056023648971, 40917117903429253305059557023, 1, 2⟩,
  ⟨237684487542793012780631851007, 56067870271594354695553682253, 42491499909805708056023648971, 40917117903429253305059557023, 2, 1⟩,
  ⟨475368975085586025561263702015, 226348890598369652078659013707, 171540381645599286975058687832, 42491499909805708056023648971, 1, 2⟩,
  ⟨950737950171172051122527404031, 226348890598369652078659013707, 171540381645599286975058687832, 42491499909805708056023648971, 1, 2⟩,
  ⟨1000000000000000000000000000003, 226348890598369652078659013707, 171540381645599286975058687832, 42491499909805708056023648971, 1, 1⟩
]

private def rows6 : List Row := [
  ⟨5, 3, 2, 1, 1, 3⟩,
  ⟨11, 10, 7, 5, 1, 4⟩,
  ⟨23, 10, 7, 5, 1, 2⟩,
  ⟨47, 10, 7, 5, 1, 1⟩,
  ⟨95, 83, 58, 7, 1, 4⟩,
  ⟨191, 342, 239, 181, 1, 7⟩,
  ⟨383, 342, 239, 181, 1, 3⟩,
  ⟨767, 342, 239, 181, 2, 1⟩,
  ⟨1535, 767, 536, 239, 1, 3⟩,
  ⟨3071, 1876, 1311, 775, 2, 2⟩,
  ⟨6143, 12448, 8699, 6852, 1, 8⟩,
  ⟨12287, 12448, 8699, 6852, 1, 4⟩,
  ⟨24575, 12448, 8699, 6852, 1, 2⟩,
  ⟨49151, 12448, 8699, 6852, 2, 1⟩,
  ⟨98303, 39987, 27944, 8699, 1, 2⟩,
  ⟨196607, 39987, 27944, 8699, 1, 1⟩,
  ⟨393215, 587357, 410461, 27944, 1, 7⟩,
  ⟨786431, 587357, 410461, 27944, 1, 4⟩,
  ⟨1572863, 2976772, 2080249, 1669788, 1, 8⟩,
  ⟨3145727, 2976772, 2080249, 1669788, 1, 4⟩,
  ⟨6291455, 2976772, 2080249, 1669788, 1, 2⟩,
  ⟨12582911, 2976772, 2080249, 1669788, 2, 1⟩,
  ⟨25165823, 12494445, 8731457, 2080249, 2, 1⟩,
  ⟨50331647, 56518681, 39496787, 24114122, 1, 5⟩,
  ⟨100663295, 56518681, 39496787, 24114122, 1, 3⟩,
  ⟨201326591, 56518681, 39496787, 24114122, 1, 1⟩,
  ⟨402653183, 56518681, 39496787, 24114122, 1, 1⟩,
  ⟨805306367, 1265423100, 884311979, 39496787, 1, 7⟩,
  ⟨1610612735, 1321941781, 923808766, 39496787, 1, 3⟩,
  ⟨3221225471, 1321941781, 923808766, 39496787, 2, 1⟩,
  ⟨6442450943, 2587364881, 1808120745, 923808766, 1, 2⟩,
  ⟨12884901887, 2587364881, 1808120745, 923808766, 1, 2⟩,
  ⟨25769803775, 40132414996, 28045619941, 26237499196, 1, 6⟩,
  ⟨51539607551, 40132414996, 28045619941, 26237499196, 1, 3⟩,
  ⟨103079215103, 40132414996, 28045619941, 26237499196, 2, 1⟩,
  ⟨206158430207, 122984609869, 85944980568, 28045619941, 2, 1⟩,
  ⟨412316860415, 205836804742, 143844341195, 85944980568, 1, 3⟩,
  ⟨824633720831, 205836804742, 143844341195, 85944980568, 1, 2⟩,
  ⟨1649267441663, 205836804742, 143844341195, 85944980568, 1, 1⟩,
  ⟨3298534883327, 205836804742, 143844341195, 85944980568, 1, 1⟩,
  ⟨6597069766655, 23588380350457, 16484199876798, 16340355535603, 1, 15⟩,
  ⟨13194139533311, 23588380350457, 16484199876798, 16340355535603, 1, 7⟩,
  ⟨26388279066623, 23588380350457, 16484199876798, 16340355535603, 1, 3⟩,
  ⟨52776558133247, 23588380350457, 16484199876798, 16340355535603, 2, 1⟩,
  ⟨105553116266495, 47382597505656, 33112244094791, 16484199876798, 1, 2⟩,
  ⟨211106232532991, 47382597505656, 33112244094791, 16484199876798, 1, 1⟩,
  ⟨422212465065983, 47382597505656, 33112244094791, 16484199876798, 1, 1⟩,
  ⟨844424930131967, 1232153371951798, 861062190805761, 447087217450276, 1, 6⟩,
  ⟨1688849860263935, 1232153371951798, 861062190805761, 447087217450276, 1, 3⟩,
  ⟨3377699720527871, 1232153371951798, 861062190805761, 447087217450276, 1, 1⟩,
  ⟨6755399441055743, 1232153371951798, 861062190805761, 447087217450276, 2, 1⟩,
  ⟨13510798882111487, 7985305618933859, 5580348118190051, 861062190805761, 1, 3⟩,
  ⟨27021597764222975, 7985305618933859, 5580348118190051, 861062190805761, 1, 2⟩,
  ⟨54043195528445951, 7985305618933859, 5580348118190051, 861062190805761, 1, 1⟩,
  ⟨108086391056891903, 192879488226364414, 134789417027366985, 129209068909176934, 1, 7⟩,
  ⟨216172782113783807, 192879488226364414, 134789417027366985, 129209068909176934, 2, 3⟩,
  ⟨432345564227567615, 192879488226364414, 134789417027366985, 129209068909176934, 3, 1⟩,
  ⟨864691128455135231, 200864793845298273, 140369765145557036, 134789417027366985, 1, 2⟩,
  ⟨1729382256910270463, 1197203457452855779, 836638242755152165, 696268477609595129, 1, 3⟩,
  ⟨3458764513820540927, 1197203457452855779, 836638242755152165, 696268477609595129, 1, 1⟩,
  ⟨6917529027641081855, 4989678623656721389, 3486922736166165696, 836638242755152165, 1, 4⟩,
  ⟨13835058055282163711, 21155917952079741335, 14784329187419814949, 11297406451253649253, 1, 6⟩,
  ⟨27670116110564327423, 47301514527816204059, 33055581111005795594, 14784329187419814949, 1, 7⟩,
  ⟨55340232221128654847, 47301514527816204059, 33055581111005795594, 14784329187419814949, 1, 3⟩,
  ⟨110680464442257309695, 47301514527816204059, 33055581111005795594, 14784329187419814949, 2, 1⟩,
  ⟨221360928884514619391, 73447111103552666783, 51326833034591776239, 33055581111005795594, 1, 3⟩,
  ⟨442721857769029238783, 267642847838474204408, 187036080214781124311, 135709247180189348072, 1, 3⟩,
  ⟨885443715538058477567, 267642847838474204408, 187036080214781124311, 135709247180189348072, 1, 1⟩,
  ⟨1770887431076116955135, 1946947045972872097639, 1360579394538059646416, 187036080214781124311, 1, 4⟩,
  ⟨3541774862152233910271, 1946947045972872097639, 1360579394538059646416, 187036080214781124311, 1, 2⟩,
  ⟨7083549724304467820543, 1946947045972872097639, 1360579394538059646416, 187036080214781124311, 2, 1⟩,
  ⟨14167099448608935641087, 13093343626133156274657, 9149983601336855276290, 5255281497937457461353, 1, 3⟩,
  ⟨28334198897217871282175, 13093343626133156274657, 9149983601336855276290, 5255281497937457461353, 2, 1⟩,
  ⟨56668397794435742564351, 31759885542346454637823, 22194669306073108367517, 9149983601336855276290, 2, 2⟩,
  ⟨113336795588871485128703, 82186313000906207638812, 57434024316882469826261, 22194669306073108367517, 2, 2⟩,
  ⟨226673591177742970257407, 132612740459465960639801, 92673379327691831285005, 57434024316882469826261, 1, 3⟩,
  ⟨453347182355485940514815, 745250015298236010837817, 520800920955341626251286, 428127541627649794966281, 1, 7⟩,
  ⟨906694364710971881029631, 612637274838770050198016, 428127541627649794966281, 335454162299957963681276, 2, 2⟩,
  ⟨1813388729421943762059263, 1357887290137006061035833, 948928462582991421217567, 428127541627649794966281, 2, 2⟩,
  ⟨3626777458843887524118527, 2103137305435242071873650, 1469729383538333047468853, 948928462582991421217567, 1, 3⟩,
  ⟨7253554917687775048237055, 2103137305435242071873650, 1469729383538333047468853, 948928462582991421217567, 1, 2⟩,
  ⟨14507109835375550096474111, 11873573817313216420404083, 8297575380274656658561832, 6827845996736323611092979, 1, 3⟩,
  ⟨29014219670751100192948223, 11873573817313216420404083, 8297575380274656658561832, 6827845996736323611092979, 2, 1⟩,
  ⟨58028439341502200385896447, 25850284940061674912681816, 18064880144087646364592517, 8297575380274656658561832, 1, 3⟩,
  ⟨116056878683004400771792895, 192825568397744940809176795, 134751736388888181210709451, 116686856244800534846116934, 1, 7⟩,
  ⟨232113757366008801543585791, 192825568397744940809176795, 134751736388888181210709451, 116686856244800534846116934, 1, 3⟩,
  ⟨464227514732017603087171583, 192825568397744940809176795, 134751736388888181210709451, 116686856244800534846116934, 2, 1⟩,
  ⟨928455029464035206174343167, 411501421735551556531035406, 287568352921864008786011419, 134751736388888181210709451, 1, 2⟩,
  ⟨1856910058928070412348686335, 411501421735551556531035406, 287568352921864008786011419, 134751736388888181210709451, 1, 1⟩,
  ⟨3713820117856140824697372671, 3099185805486667511439106453, 2165795086986023889077381901, 287568352921864008786011419, 1, 3⟩,
  ⟨7427640235712281649394745343, 3099185805486667511439106453, 2165795086986023889077381901, 287568352921864008786011419, 2, 1⟩,
  ⟨14855280471424563298789490687, 5786870189237783466347177500, 4044021821050183769368752383, 2165795086986023889077381901, 1, 2⟩,
  ⟨29710560942849126597578981375, 5786870189237783466347177500, 4044021821050183769368752383, 2165795086986023889077381901, 1, 2⟩,
  ⟨59421121885698253195157962751, 113049719401004553372035478953, 79002209686939515507083677178, 74958187865889331737714924795, 1, 7⟩,
  ⟨118842243771396506390315925503, 113049719401004553372035478953, 79002209686939515507083677178, 74958187865889331737714924795, 2, 3⟩,
  ⟨237684487542793012780631851007, 118836589590242336838382656453, 83046231507989699276452429561, 79002209686939515507083677178, 1, 3⟩,
  ⟨475368975085586025561263702015, 118836589590242336838382656453, 83046231507989699276452429561, 79002209686939515507083677178, 1, 2⟩,
  ⟨950737950171172051122527404031, 944905846532700911240714074124, 660325830242867410442250684105, 577279598734877711165798254544, 1, 4⟩,
  ⟨1000000000000000000000000000003, 944905846532700911240714074124, 660325830242867410442250684105, 577279598734877711165798254544, 1, 1⟩
]

private def rows7 : List Row := [
  ⟨5, 5, 3, 2, 1, 5⟩,
  ⟨11, 5, 3, 2, 1, 3⟩,
  ⟨23, 23, 14, 11, 1, 4⟩,
  ⟨47, 23, 14, 11, 1, 2⟩,
  ⟨95, 23, 14, 11, 2, 1⟩,
  ⟨191, 120, 73, 14, 1, 4⟩,
  ⟨383, 263, 160, 87, 1, 3⟩,
  ⟨767, 263, 160, 87, 1, 2⟩,
  ⟨1535, 263, 160, 87, 1, 1⟩,
  ⟨3071, 5380, 3273, 160, 1, 8⟩,
  ⟨6143, 5643, 3433, 160, 1, 4⟩,
  ⟨12287, 5643, 3433, 160, 1, 2⟩,
  ⟨24575, 5643, 3433, 160, 1, 1⟩,
  ⟨49151, 56167, 34170, 3433, 1, 4⟩,
  ⟨98303, 56167, 34170, 3433, 2, 1⟩,
  ⟨196607, 106691, 64907, 34170, 1, 3⟩,
  ⟨393215, 106691, 64907, 34170, 1, 2⟩,
  ⟨786431, 1016386, 618333, 553426, 1, 5⟩,
  ⟨1572863, 1016386, 618333, 553426, 2, 2⟩,
  ⟨3145727, 2139463, 1301573, 618333, 1, 3⟩,
  ⟨6291455, 2139463, 1301573, 618333, 2, 1⟩,
  ⟨12582911, 7541466, 4587959, 1301573, 1, 3⟩,
  ⟨25165823, 7541466, 4587959, 1301573, 1, 1⟩,
  ⟨50331647, 7541466, 4587959, 1301573, 2, 1⟩,
  ⟨100663295, 73275197, 44578017, 4587959, 1, 4⟩,
  ⟨201326591, 154091860, 93743993, 49165976, 2, 3⟩,
  ⟨402653183, 381458917, 232066003, 93743993, 1, 3⟩,
  ⟨805306367, 381458917, 232066003, 93743993, 2, 1⟩,
  ⟨1610612735, 2816762813, 1713618055, 1343230042, 1, 8⟩,
  ⟨3221225471, 2207936839, 1343230042, 972842029, 2, 2⟩,
  ⟨6442450943, 2207936839, 1343230042, 972842029, 3, 1⟩,
  ⟨12884901887, 7841462465, 4770466152, 3056848097, 1, 2⟩,
  ⟨25769803775, 7841462465, 4770466152, 3056848097, 1, 1⟩,
  ⟨51539607551, 49865537603, 30336414967, 4770466152, 1, 4⟩,
  ⟨103079215103, 49865537603, 30336414967, 4770466152, 2, 1⟩,
  ⟨206158430207, 141755150344, 86238778749, 30336414967, 2, 2⟩,
  ⟨412316860415, 233644763085, 142141142531, 86238778749, 1, 4⟩,
  ⟨824633720831, 609044676514, 370521063811, 228379921280, 1, 3⟩,
  ⟨1649267441663, 609044676514, 370521063811, 228379921280, 1, 2⟩,
  ⟨3298534883327, 609044676514, 370521063811, 228379921280, 1, 1⟩,
  ⟨6597069766655, 609044676514, 370521063811, 228379921280, 1, 1⟩,
  ⟨13194139533311, 19723074411533, 11998815184483, 370521063811, 1, 7⟩,
  ⟨26388279066623, 19723074411533, 11998815184483, 370521063811, 1, 4⟩,
  ⟨52776558133247, 19723074411533, 11998815184483, 370521063811, 1, 3⟩,
  ⟨105553116266495, 59778267911113, 36366966617260, 24368151432777, 1, 3⟩,
  ⟨211106232532991, 59778267911113, 36366966617260, 24368151432777, 1, 2⟩,
  ⟨422212465065983, 59778267911113, 36366966617260, 24368151432777, 1, 1⟩,
  ⟨844424930131967, 59778267911113, 36366966617260, 24368151432777, 1, 1⟩,
  ⟨1688849860263935, 3128193005789409, 1903081079282003, 36366966617260, 1, 8⟩,
  ⟨3377699720527871, 3128193005789409, 1903081079282003, 36366966617260, 1, 4⟩,
  ⟨6755399441055743, 3128193005789409, 1903081079282003, 36366966617260, 1, 2⟩,
  ⟨13510798882111487, 3128193005789409, 1903081079282003, 36366966617260, 1, 1⟩,
  ⟨27021597764222975, 3128193005789409, 1903081079282003, 36366966617260, 1, 1⟩,
  ⟨54043195528445951, 181375416067874609, 110342335631738914, 1903081079282003, 1, 14⟩,
  ⟨108086391056891903, 181375416067874609, 110342335631738914, 1903081079282003, 1, 7⟩,
  ⟨216172782113783807, 181375416067874609, 110342335631738914, 1903081079282003, 1, 4⟩,
  ⟨432345564227567615, 910005273345162454, 553614759237976573, 443272423606237659, 1, 8⟩,
  ⟨864691128455135231, 910005273345162454, 553614759237976573, 443272423606237659, 2, 3⟩,
  ⟨1729382256910270463, 1091380689413037063, 663957094869715487, 553614759237976573, 1, 3⟩,
  ⟨3458764513820540927, 1091380689413037063, 663957094869715487, 553614759237976573, 1, 2⟩,
  ⟨6917529027641081855, 1091380689413037063, 663957094869715487, 553614759237976573, 1, 1⟩,
  ⟨13835058055282163711, 1091380689413037063, 663957094869715487, 553614759237976573, 1, 1⟩,
  ⟨27670116110564327423, 96951505941692423998, 58981839107772939429, 58317882012903223942, 1, 14⟩,
  ⟨55340232221128654847, 96951505941692423998, 58981839107772939429, 58317882012903223942, 1, 7⟩,
  ⟨110680464442257309695, 96951505941692423998, 58981839107772939429, 58317882012903223942, 1, 4⟩,
  ⟨221360928884514619391, 96951505941692423998, 58981839107772939429, 58317882012903223942, 1, 1⟩,
  ⟨442721857769029238783, 485848910397875157053, 295573152633734412632, 58981839107772939429, 1, 4⟩,
  ⟨885443715538058477567, 485848910397875157053, 295573152633734412632, 58981839107772939429, 2, 1⟩,
  ⟨1770887431076116955135, 874746314854057890108, 532164466159695885835, 295573152633734412632, 1, 3⟩,
  ⟨3541774862152233910271, 874746314854057890108, 532164466159695885835, 295573152633734412632, 1, 3⟩,
  ⟨7083549724304467820543, 4859580484668164607593, 2956395483432213841807, 2424231017272517955972, 1, 3⟩,
  ⟨14167099448608935641087, 4859580484668164607593, 2956395483432213841807, 2424231017272517955972, 1, 1⟩,
  ⟨28334198897217871282175, 4859580484668164607593, 2956395483432213841807, 2424231017272517955972, 1, 1⟩,
  ⟨56668397794435742564351, 64049292615540197788817, 38965305750778475829326, 2956395483432213841807, 1, 4⟩,
  ⟨113336795588871485128703, 64049292615540197788817, 38965305750778475829326, 2956395483432213841807, 2, 1⟩,
  ⟨226673591177742970257407, 123239004746412230970041, 74974216018124737816845, 38965305750778475829326, 1, 3⟩,
  ⟨453347182355485940514815, 123239004746412230970041, 74974216018124737816845, 38965305750778475829326, 1, 2⟩,
  ⟨906694364710971881029631, 1049961330586838045549145, 638759033895776378364086, 563784817877651640547241, 1, 4⟩,
  ⟨1813388729421943762059263, 1049961330586838045549145, 638759033895776378364086, 563784817877651640547241, 2, 1⟩,
  ⟨3626777458843887524118527, 2223161665920088322068331, 1352492283809677494545017, 638759033895776378364086, 1, 2⟩,
  ⟨7253554917687775048237055, 2223161665920088322068331, 1352492283809677494545017, 638759033895776378364086, 1, 1⟩,
  ⟨14507109835375550096474111, 12289008664933691886860841, 7476194668962288588906016, 1352492283809677494545017, 1, 4⟩,
  ⟨29014219670751100192948223, 12289008664933691886860841, 7476194668962288588906016, 1352492283809677494545017, 1, 2⟩,
  ⟨58028439341502200385896447, 12289008664933691886860841, 7476194668962288588906016, 1352492283809677494545017, 1, 1⟩,
  ⟨116056878683004400771792895, 12289008664933691886860841, 7476194668962288588906016, 1352492283809677494545017, 1, 1⟩,
  ⟨232113757366008801543585791, 919452488204106803192494744, 559362107888361966673406183, 7476194668962288588906016, 1, 16⟩,
  ⟨464227514732017603087171583, 919452488204106803192494744, 559362107888361966673406183, 7476194668962288588906016, 1, 9⟩,
  ⟨928455029464035206174343167, 919452488204106803192494744, 559362107888361966673406183, 7476194668962288588906016, 1, 5⟩,
  ⟨1856910058928070412348686335, 919452488204106803192494744, 559362107888361966673406183, 7476194668962288588906016, 1, 3⟩,
  ⟨3713820117856140824697372671, 2770646473277254101464345073, 1685562518334048188609124565, 1126200410445686221935718382, 2, 2⟩,
  ⟨7427640235712281649394745343, 13840943357721336815434864524, 8420336397001278654456716809, 6175411770778868499174186061, 1, 8⟩,
  ⟨14855280471424563298789490687, 10150844396239975910778024707, 6175411770778868499174186061, 3930487144556458343891655313, 2, 2⟩,
  ⟨29710560942849126597578981375, 23991787753961312726212889231, 14595748167780147153630902870, 6175411770778868499174186061, 1, 3⟩,
  ⟨59421121885698253195157962751, 23991787753961312726212889231, 14595748167780147153630902870, 6175411770778868499174186061, 1, 1⟩,
  ⟨118842243771396506390315925503, 23991787753961312726212889231, 14595748167780147153630902870, 6175411770778868499174186061, 2, 1⟩,
  ⟨237684487542793012780631851007, 463224165248227663607358575023, 281809064440267616229552216026, 215005735372145748960571887737, 1, 8⟩,
  ⟨475368975085586025561263702015, 463224165248227663607358575023, 281809064440267616229552216026, 215005735372145748960571887737, 1, 4⟩,
  ⟨950737950171172051122527404031, 463224165248227663607358575023, 281809064440267616229552216026, 215005735372145748960571887737, 2, 1⟩,
  ⟨1000000000000000000000000000003, 463224165248227663607358575023, 281809064440267616229552216026, 215005735372145748960571887737, 2, 1⟩
]

private def certificate (i : Fin 7) : List Row :=
  #[rows1, rows2, rows3, rows4, rows5, rows6, rows7][i.val]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem all_certificates : ∀ i : Fin 7,
    checkRows (ratio i).1 (ratio i).2 (10 ^ 30 + 3) 3 (certificate i) = true := by
  decide +kernel

/-- Full exclusion for disjoint length-five intervals with the earlier start bounded. -/
theorem no_disjoint_collision {n m : Nat} (hn : n ≤ 10 ^ 30) (hm : n + 5 ≤ m) :
    lcm5 n ≠ lcm5 m := by
  intro h
  obtain ⟨i, hi⟩ := collision_ratio (by omega) h
  have hp : (ratio i).1 * centerProd (m + 3) = (ratio i).2 * centerProd (n + 3) := by
    simpa only [centerProd_shift] using hi
  exact checkRows_sound (all_certificates i) (by omega : 3 ≤ n + 3)
    (Nat.add_le_add_right hn 3) (by omega : n + 3 + 5 ≤ m + 3) hp

/-- The usual universal property of the least common multiple of the five inputs. -/
theorem lcm5_spec (n t : Nat) : lcm5 n ∣ t ↔
    (n + 1) ∣ t ∧ (n + 2) ∣ t ∧ (n + 3) ∣ t ∧ (n + 4) ∣ t ∧ (n + 5) ∣ t := by
  simp only [lcm5, lcm4, lcm3, lcm2, Nat.lcm_dvd_iff, and_assoc]

def overlapPair (n m : Nat) : Prop :=
  (n = 0 ∧ m = 1) ∨ (n = 4 ∧ m = 5) ∨ (n = 9 ∧ m = 10) ∨ (n = 14 ∧ m = 15)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem check_small_overlaps : ∀ n m : Fin 71, n.val < m.val → m.val < n.val + 5 →
    lcm5 n.val = lcm5 m.val → overlapPair n.val m.val := by
  unfold overlapPair
  decide +kernel

/-- There are exactly four equal-LCM pairs among all overlapping length-five intervals. -/
theorem overlapping_collision_iff {n m : Nat} (hlt : n < m) (hm : m < n + 5) :
    lcm5 n = lcm5 m ↔ overlapPair n m := by
  constructor
  · intro h
    have hgap := collision_gap_lower hlt h
    have hn71 : n < 71 := by omega
    have hm71 : m < 71 := by omega
    exact check_small_overlaps ⟨n, hn71⟩ ⟨m, hm71⟩ hlt hm h
  · unfold overlapPair
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- All collisions with smaller parameter at most `10^30`, allowing overlap. -/
theorem collision_iff_bounded {n m : Nat} (hn : n ≤ 10 ^ 30) (hlt : n < m) :
    lcm5 n = lcm5 m ↔ overlapPair n m := by
  by_cases hm : m < n + 5
  · exact overlapping_collision_iff hlt hm
  · constructor
    · intro h
      exact False.elim (no_disjoint_collision hn (by omega) h)
    · unfold overlapPair
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

/-- Unbounded in both starts, with a bound on their difference. -/
theorem no_disjoint_collision_small_gap {n m : Nat} (hm : n + 5 ≤ m)
    (hg : m - n ≤ 5 * 10 ^ 28) : lcm5 n ≠ lcm5 m := by
  intro h
  have hgap := collision_gap_lower (by omega) h
  exact no_disjoint_collision (by omega) hm h

end Erdos677LengthFive

#print axioms Erdos677LengthFive.lcm5_mul_defect
#print axioms Erdos677LengthFive.no_disjoint_collision
#print axioms Erdos677LengthFive.collision_iff_bounded
#print axioms Erdos677LengthFive.no_disjoint_collision_small_gap
