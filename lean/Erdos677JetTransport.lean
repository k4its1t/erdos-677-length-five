import Std

/-!
Integer divisibility for Taylor jets in the primitive branches of Erdős 677.
The construction and height estimates of the auxiliary polynomials are
proved in the accompanying note.
-/

namespace Erdos677JetTransport

structure Term where
  coefficient : Int
  xPower : Nat
  yPower : Nat

def Term.eval (term : Term) (x y : Int) : Int :=
  term.coefficient * (x ^ term.xPower * y ^ term.yPower)

def eval (terms : List Term) (x y : Int) : Int :=
  (terms.map fun term => term.eval x y).sum

private theorem pow_dvd_pow_of_le (q : Int) {t e : Nat} (le : t ≤ e) :
    q ^ t ∣ q ^ e := by
  refine ⟨q ^ (e - t), ?_⟩
  rw [← Int.pow_add, show t + (e - t) = e by omega]

theorem monomial_dvd_of_totalDegree {q x y : Int} {t : Nat} (term : Term)
    (hx : q ∣ x) (hy : q ∣ y) (degree : t ≤ term.xPower + term.yPower) :
    q ^ t ∣ term.eval x y := by
  have product :
      q ^ (term.xPower + term.yPower) ∣ x ^ term.xPower * y ^ term.yPower := by
    rw [Int.pow_add]
    exact Int.mul_dvd_mul (Int.dvd_pow hx) (Int.dvd_pow hy)
  exact Int.dvd_trans (pow_dvd_pow_of_le q degree)
    (Int.dvd_mul_of_dvd_right product)

theorem remainder_dvd {q x y : Int} {t : Nat} (terms : List Term)
    (hx : q ∣ x) (hy : q ∣ y)
    (degrees : ∀ term ∈ terms, t ≤ term.xPower + term.yPower) :
    q ^ t ∣ eval terms x y := by
  induction terms with
  | nil => simp [eval]
  | cons term terms ih =>
    have head := monomial_dvd_of_totalDegree term hx hy (degrees term (by simp))
    have rest := ih (fun row mem => degrees row (List.mem_cons_of_mem _ mem))
    simpa [eval] using Int.dvd_add head rest

/-- An integral jet identity on the product curve transfers all t powers
of the packet. -/
theorem jet_identity_dvd {q x y multiplier auxiliary curve quotient : Int}
    {t : Nat} (terms : List Term)
    (hx : q ∣ x) (hy : q ∣ y)
    (degrees : ∀ term ∈ terms, t ≤ term.xPower + term.yPower)
    (onCurve : curve = 0)
    (identity : multiplier * auxiliary = curve * quotient + eval terms x y) :
    q ^ t ∣ multiplier * auxiliary := by
  rw [identity, onCurve, Int.zero_mul, Int.zero_add]
  exact remainder_dvd terms hx hy degrees

private theorem coprime_prod {q : Nat} {weights : List Nat}
    (each : ∀ w ∈ weights, q.Coprime w) : q.Coprime weights.prod := by
  induction weights with
  | nil => simp [Nat.Coprime]
  | cons w weights ih =>
    have head := each w (by simp)
    have rest := ih (fun row mem => each row (List.mem_cons_of_mem _ mem))
    simpa using head.mul_right rest

theorem packet_product_pow_dvd (weights : List Nat) {t value : Nat}
    (coprime : weights.Pairwise Nat.Coprime)
    (each : ∀ w ∈ weights, w ^ t ∣ value) :
    weights.prod ^ t ∣ value := by
  induction weights with
  | nil => simp
  | cons w weights ih =>
    obtain ⟨h, ht⟩ := List.pairwise_cons.mp coprime
    have separate := (coprime_prod h).pow t t
    have head := each w (by simp)
    have rest := ih ht (fun row mem => each row (List.mem_cons_of_mem _ mem))
    simpa only [List.prod_cons, Nat.mul_pow] using
      separate.mul_dvd_of_dvd_of_dvd head rest

end Erdos677JetTransport

#print axioms Erdos677JetTransport.jet_identity_dvd
#print axioms Erdos677JetTransport.packet_product_pow_dvd
