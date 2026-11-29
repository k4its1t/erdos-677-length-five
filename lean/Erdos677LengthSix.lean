import Std

/-!
Reduction of length six to the integral-point classification on four cubics.
The companion Magma/Arb calculation supplies `IntegralCover`. This file checks
all algebra, the reduction from LCM equality, and the finite filtering step.
-/

namespace Erdos677LengthSix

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

private theorem gcd_previous (n k : Nat) :
    (blockLcm n k).gcd (n+k+1) = (blockLcm 0 k).gcd (n+k+1) := by
  have pos : 0 < n+k+1 := by omega
  apply Nat.dvd_antisymm
  · apply gcd_with_block_dvd pos
    intro i hi hik
    let g := (n+i).gcd (n+k+1)
    have h : g ∣ k+1-i := by
      have div := Nat.dvd_sub (Nat.gcd_dvd_right (n+i) (n+k+1))
        (Nat.gcd_dvd_left (n+i) (n+k+1))
      rw [show n+k+1-(n+i) = k+1-i by omega] at div
      exact div
    have entry : k+1-i ∣ blockLcm 0 k := by
      simpa only [Nat.zero_add] using (entry_dvd 0 k (k+1-i) (by omega) (by omega))
    exact Nat.dvd_gcd (Nat.dvd_trans h entry) (Nat.gcd_dvd_right _ _)
  · apply gcd_with_block_dvd pos
    intro i hi hik
    let j := k+1-i
    let g := (0+i).gcd (n+k+1)
    have h : g ∣ n+j := by
      have div := Nat.dvd_sub (Nat.gcd_dvd_right (0+i) (n+k+1))
        (Nat.gcd_dvd_left (0+i) (n+k+1))
      rw [show n+k+1-(0+i) = n+j by dsimp [j]; omega] at div
      exact div
    exact Nat.dvd_gcd (Nat.dvd_trans h (entry_dvd n k j (by dsimp [j]; omega)
      (by dsimp [j]; omega))) (Nat.gcd_dvd_right _ _)

def product (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => product n k * (n+k+1)

def defect (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => defect n k * (blockLcm 0 k).gcd (n+k+1)

theorem product_factorization (n k : Nat) : product n k = blockLcm n k * defect n k := by
  induction k with
  | zero => simp [product, blockLcm, defect]
  | succ k ih =>
    rw [product, ih, blockLcm, defect, ← gcd_previous]
    calc
      _ = (blockLcm n k * (n+k+1)) * defect n k := by ac_rfl
      _ = _ := by rw [← Nat.lcm_mul_gcd (blockLcm n k) (n+k+1)]; ac_rfl

private theorem defect6_exact (n : Nat) :
    defect n 6 = (((2).gcd (n+3) * (6).gcd (n+4)) * (12).gcd (n+5)) * (60).gcd (n+6) := by
  simp only [defect, blockLcm, Nat.zero_add, Nat.lcm_one_left, Nat.gcd_one_left,
    Nat.one_mul, Nat.mul_one]
  rfl

private theorem gcd_period {n offset d : Nat} (h : d ∣ 60) :
    d.gcd (n+offset) = d.gcd (n%60+offset) := by
  obtain ⟨q, hq⟩ := h
  have edit : n+offset = n%60+offset + d*(q*(n/60)) := by
    rw [← Nat.mul_assoc, ← hq]
    have := Nat.mod_add_div n 60
    omega
  rw [edit, Nat.gcd_comm d, Nat.gcd_add_mul_left_left, Nat.gcd_comm]

private theorem defect6_period (n : Nat) : defect n 6 = defect (n%60) 6 := by
  rw [defect6_exact n, defect6_exact (n%60), gcd_period (by decide : 2 ∣ 60),
    gcd_period (by decide : 6 ∣ 60), gcd_period (by decide : 12 ∣ 60),
    gcd_period (by decide : 60 ∣ 60)]

private theorem defect6_values (n : Nat) :
    defect n 6 = 12 ∨ defect n 6 = 24 ∨ defect n 6 = 60 ∨ defect n 6 = 120 := by
  have h : ∀ u : Fin 60, defect u.val 6 = 12 ∨ defect u.val 6 = 24 ∨
      defect u.val 6 = 60 ∨ defect u.val 6 = 120 := by decide +kernel
  rw [defect6_period]
  exact h ⟨n%60, Nat.mod_lt _ (by decide)⟩

private theorem defect6_ratio {n m : Nat} (h : defect n 6 < defect m 6) :
    defect m 6 = 2*defect n 6 ∨ 2*defect m 6 = 5*defect n 6 ∨
      defect m 6 = 5*defect n 6 ∨ defect m 6 = 10*defect n 6 := by
  rcases defect6_values n with hn | hn | hn | hn <;>
    rcases defect6_values m with hm | hm | hm | hm <;> omega

private theorem product_monotone {n m : Nat} (h : n ≤ m) (k : Nat) :
    product n k ≤ product m k := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    rw [product, product]
    exact Nat.mul_le_mul ih (by omega)

private theorem product6_strict {n m : Nat} (h : n < m) : product n 6 < product m 6 := by
  change product n 5*(n+5+1) < product m 5*(m+5+1)
  have pos : ∀ k, 0 < product m k := by
    intro k
    induction k with
    | zero => simp [product]
    | succ k ih => exact Nat.mul_pos ih (by omega : 0 < m+k+1)
  calc
    _ ≤ product m 5 * (n+5+1) := Nat.mul_le_mul_right _ (product_monotone (by omega) 5)
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega : n+5+1 < m+5+1) (pos 5)

def H (u : Int) : Int := (u-1)*(u-9)*(u-25)

def squareCenter (n : Nat) : Int := (2*(n : Int)+7)^2

theorem product6_center (n : Nat) : H (squareCenter n) = 64 * (product n 6 : Int) := by
  simp only [H, squareCenter, product, Int.natCast_add, Int.natCast_mul]
  grind only

private theorem cubic_from_equal_lcm {n m : Nat} (lt : n < m)
    (h : blockLcm n 6 = blockLcm m 6) :
    H (squareCenter m) = 2*H (squareCenter n) ∨
    2*H (squareCenter m) = 5*H (squareCenter n) ∨
    H (squareCenter m) = 5*H (squareCenter n) ∨
    H (squareCenter m) = 10*H (squareCenter n) := by
  have pn := product_factorization n 6
  have pm : product m 6 = blockLcm n 6 * defect m 6 := by rw [h, product_factorization]
  have hlt := product6_strict lt
  rw [pn, pm] at hlt
  have dlt := Nat.lt_of_mul_lt_mul_left hlt
  rw [product6_center, product6_center]
  have multiply (a b : Nat) (hd : a*defect m 6 = b*defect n 6) :
      (a : Int)*(64*(product m 6 : Int)) = (b : Int)*(64*(product n 6 : Int)) := by
    have hn : a*(64*product m 6) = b*(64*product n 6) := by
      rw [pm, pn]
      calc
        _ = (64*blockLcm n 6)*(a*defect m 6) := by ac_rfl
        _ = (64*blockLcm n 6)*(b*defect n 6) := by rw [hd]
        _ = _ := by ac_rfl
    have cast64 : ((64 : Nat) : Int) = 64 := rfl
    have hInt := congrArg (fun x : Nat => (x : Int)) hn
    simp only [Int.natCast_mul] at hInt
    rwa [cast64] at hInt
  rcases defect6_ratio dlt with hd | hd | hd | hd
  · exact Or.inl (by simpa using multiply 1 2 (by simpa using hd))
  · exact Or.inr (Or.inl (multiply 2 5 hd))
  · exact Or.inr (Or.inr (Or.inl (by simpa using multiply 1 5 (by simpa using hd))))
  · exact Or.inr (Or.inr (Or.inr (by simpa using multiply 1 10 (by simpa using hd))))

def integralPoints : List (Int × Int) :=
  [(1,1), (1,9), (1,25), (9,1), (9,9), (9,25), (25,1), (25,9), (25,25),
    (105,129), (289,361), (1089,1369), (169,225), (64,100), (137,281)]

/-- The union of the four certified tables of all affine integral points. -/
def IntegralCover : Prop :=
  ∀ u v : Int, (H v = 2*H u ∨ 2*H v = 5*H u ∨ H v = 5*H u ∨ H v = 10*H u) →
    (u,v) ∈ integralPoints

private theorem center_strict {n m : Nat} (h : n < m) : squareCenter n < squareCenter m := by
  have hp : (0 : Int) < 2*(n : Int)+7 := by omega
  have hl : 2*(n : Int)+7 < 2*(m : Int)+7 := by omega
  have hmul := Int.lt_trans (Int.mul_lt_mul_of_pos_left hl hp)
    (Int.mul_lt_mul_of_pos_right hl (Int.lt_trans hp hl))
  unfold squareCenter
  grind only

def OverlapPair (n m : Nat) : Prop :=
  (n = 3 ∧ m = 4) ∨ (n = 5 ∧ m = 6) ∨ (n = 13 ∧ m = 15)

private theorem finite_filter {n m : Nat} (lt : n < m)
    (mem : (squareCenter n, squareCenter m) ∈ integralPoints) : OverlapPair n m := by
  have bounds (p : Int × Int) (hp : p ∈ integralPoints) : p.1 ≤ 1089 ∧ p.2 ≤ 1369 := by
    simp only [integralPoints, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hn, hm⟩ := bounds _ mem
  change squareCenter n ≤ 1089 at hn
  change squareCenter m ≤ 1369 at hm
  have nlt : n < 14 := by
    by_cases h : n < 14
    · exact h
    · have hc := center_strict (show 13 < n by omega)
      rw [show squareCenter 13 = 1089 by decide] at hc
      omega
  have mlt : m < 16 := by
    by_cases h : m < 16
    · exact h
    · have hc := center_strict (show 15 < m by omega)
      rw [show squareCenter 15 = 1369 by decide] at hc
      omega
  have finite : ∀ i : Fin 14, ∀ j : Fin 16, i.val < j.val →
      (squareCenter i.val, squareCenter j.val) ∈ integralPoints → OverlapPair i.val j.val := by
    unfold OverlapPair
    decide +kernel
  exact finite ⟨n,nlt⟩ ⟨m,mlt⟩ lt mem

/-- The only repeated LCMs of length six in distinct increasing positions. -/
theorem classify_equal (certified : IntegralCover) {n m : Nat} (lt : n < m) :
    blockLcm n 6 = blockLcm m 6 ↔ OverlapPair n m := by
  constructor
  · intro h
    exact finite_filter lt (certified _ _ (cubic_from_equal_lcm lt h))
  · intro h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

theorem no_disjoint_collision (certified : IntegralCover) {n m : Nat} (gap : n+6 ≤ m) :
    blockLcm n 6 ≠ blockLcm m 6 := by
  intro h
  have pairs := (classify_equal certified (by omega : n < m)).mp h
  unfold OverlapPair at pairs
  omega

end Erdos677LengthSix

#print axioms Erdos677LengthSix.product_factorization
#print axioms Erdos677LengthSix.classify_equal
#print axioms Erdos677LengthSix.no_disjoint_collision
