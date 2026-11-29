import Std

/-!
Exact divisibility used in the weighted interpolation arguments for Erdős 677.
The estimates on determinants, point counts and short intervals are in the
accompanying mathematical note.
-/

namespace Erdos677WeightedDeterminants

/-- A weight dividing both coordinates of each point contributes to the
two-point determinant. -/
theorem pair_product_dvd_determinant {a b x₁ y₁ x₂ y₂ : Int}
    (hx₁ : a ∣ x₁) (hy₁ : a ∣ y₁) (hx₂ : b ∣ x₂) (hy₂ : b ∣ y₂) :
    a * b ∣ x₁ * y₂ - x₂ * y₁ := by
  have h : a * b ∣ x₂ * y₁ := by
    rw [Int.mul_comm x₂ y₁]
    exact Int.mul_dvd_mul hy₁ hx₂
  exact Int.dvd_sub (Int.mul_dvd_mul hx₁ hy₂) h

structure Term where
  coefficient : Int
  xPower : Nat
  yPower : Nat

/-- Evaluation of an integer polynomial presented as a list of terms. -/
def eval (x y : Int) : List Term → Int
  | [] => 0
  | term :: terms =>
    term.coefficient * (x ^ term.xPower * y ^ term.yPower) + eval x y terms

private theorem dvd_mul_difference {q a b c d : Int}
    (hleft : q ∣ a-b) (hright : q ∣ c-d) : q ∣ a*c-b*d := by
  have h : a*c-b*d = (a-b)*c+b*(c-d) := by grind only
  rw [h]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left hleft) (Int.dvd_mul_of_dvd_right hright)

private theorem dvd_pow_difference {q a b : Int} (h : q ∣ a-b) (exponent : Nat) :
    q ∣ a ^ exponent-b ^ exponent := by
  induction exponent with
  | zero => simp
  | succ exponent ih =>
    simp only [Int.pow_succ]
    exact dvd_mul_difference ih h

theorem dvd_eval_difference {q x y i j : Int}
    (hx : q ∣ x-i) (hy : q ∣ y-j) (terms : List Term) :
    q ∣ eval x y terms - eval i j terms := by
  induction terms with
  | nil => simp [eval]
  | cons term terms ih =>
    have product :=
      dvd_mul_difference (dvd_pow_difference hx term.xPower) (dvd_pow_difference hy term.yPower)
    have coefficient : q ∣
        term.coefficient * (x ^ term.xPower * y ^ term.yPower) -
          term.coefficient * (i ^ term.xPower * j ^ term.yPower) := by
      rw [← Int.mul_sub]
      exact Int.dvd_mul_of_dvd_right product
    simp only [eval]
    rw [show ∀ a b c d : Int, a + b - (c + d) = (a - c) + (b - d) by intros; omega]
    exact Int.dvd_add coefficient ih

structure WeightedPoint where
  weight : Int
  x : Int
  y : Int

def weightProduct : List WeightedPoint → Int
  | [] => 1
  | point :: points => point.weight * weightProduct points

/-- Every weight is coprime to the product of the later weights. -/
def CoprimeWeights : List WeightedPoint → Prop
  | [] => True
  | point :: points =>
    (∃ u v : Int, point.weight * u + weightProduct points * v = 1) ∧ CoprimeWeights points

private theorem mul_dvd_of_bezout {a b z : Int}
    (bezout : ∃ u v : Int, a*u+b*v=1) (ha : a ∣ z) (hb : b ∣ z) : a*b ∣ z := by
  obtain ⟨u,v,h⟩ := bezout
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  refine ⟨u*d+v*c, ?_⟩
  calc
    z = (a*u+b*v)*z := by rw [h, Int.one_mul]
    _ = a*u*z+b*v*z := by rw [Int.add_mul]
    _ = a*u*(b*d)+b*v*(a*c) := by
      congr 1
      · rw [← hd]
      · rw [← hc]
    _ = a*b*(u*d+v*c) := by grind only

/-- Evaluating at a point congruent to each zero modulo its weight gives
divisibility by the full product of the weights. -/
theorem weight_product_dvd_evaluation {x y : Int} {terms : List Term}
    {points : List WeightedPoint} (coprime : CoprimeWeights points)
    (h : ∀ point ∈ points,
      point.weight ∣ x - point.x ∧ point.weight ∣ y - point.y ∧
      eval point.x point.y terms = 0) :
    weightProduct points ∣ eval x y terms := by
  induction points with
  | nil => simp [weightProduct]
  | cons point points ih =>
    obtain ⟨separate, rest⟩ := coprime
    obtain ⟨hx,hy,hzero⟩ := h point (by simp)
    have first := dvd_eval_difference hx hy terms
    rw [hzero, Int.sub_zero] at first
    exact mul_dvd_of_bezout separate first
      (ih rest (fun row hr => h row (List.mem_cons_of_mem _ hr)))

end Erdos677WeightedDeterminants

#print axioms Erdos677WeightedDeterminants.pair_product_dvd_determinant
#print axioms Erdos677WeightedDeterminants.weight_product_dvd_evaluation
