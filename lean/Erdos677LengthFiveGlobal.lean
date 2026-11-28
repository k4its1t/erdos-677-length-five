import Erdos677LengthFive

/-!
Exact identities for the genus-two reduction, and the connection between the
arithmetic certificates and the classification of length-five LCM collisions.

The accompanying continued-fraction and abelian-logarithm proofs establish
the two explicit certificate propositions used by the final theorem.
-/

namespace Erdos677LengthFiveGlobal

open Erdos677LengthFive

def centered (x : Int) : Int := x * (x*x-1) * (x*x-4)

theorem centered_product (n : Nat) : centered ((n : Int)+3) = (prod5 n : Int) := by
  simp only [centered, prod5, Int.natCast_mul, Int.natCast_add]
  grind only

def quinticPart (a b x y : Int) : Int := a*y^5-b*x^5
def cubicPart (a b x y : Int) : Int := a*y^3-b*x^3
def linearPart (a b x y : Int) : Int := a*y-b*x

def discriminantRoot (a b x y : Int) : Int :=
  5*cubicPart a b x y - 8*linearPart a b x y

def homogeneousSextic (a b x y : Int) : Int :=
  9*(cubicPart a b x y)^2 + 16*a*b*x*y*(y^2-x^2)^2

/-- The genus-two point from a product equality, with denominators cleared. -/
theorem sextic_from_product {a b x y : Int} (h : a*centered y = b*centered x) :
    (discriminantRoot a b x y)^2 = homogeneousSextic a b x y := by
  have relation : quinticPart a b x y = 5*cubicPart a b x y - 4*linearPart a b x y := by
    unfold quinticPart cubicPart linearPart
    unfold centered at h
    grind only
  have algebra :
      25*(cubicPart a b x y)^2 - 16*quinticPart a b x y*linearPart a b x y =
      homogeneousSextic a b x y := by
    simp only [quinticPart, cubicPart, linearPart, homogeneousSextic]
    grind only
  rw [← algebra, relation]
  unfold discriminantRoot
  grind only

/-- A collision supplies one of the seven exact genus-two sextic equations. -/
theorem collision_has_sextic_point {n m : Nat} (lt : n < m) (equal : lcm5 n = lcm5 m) :
    ∃ i : Fin 7,
      let a : Int := (ratio i).1
      let b : Int := (ratio i).2
      let x : Int := (n : Int) + 3
      let y : Int := (m : Int) + 3
      (discriminantRoot a b x y)^2 = homogeneousSextic a b x y := by
  obtain ⟨i, eq⟩ := collision_ratio lt equal
  refine ⟨i, sextic_from_product ?_⟩
  rw [centered_product, centered_product, ← Int.natCast_mul, ← Int.natCast_mul]
  exact congrArg Int.ofNat eq

/-- Coverage of the finite, certified continued-fraction search. -/
def ContinuedFractionCertificate : Prop :=
  ∀ n m : Nat, n ≤ 10^100000 → n+5 ≤ m → lcm5 n ≠ lcm5 m

/-- The archimedean and lattice proof excludes every higher start. -/
def AbelianLogarithmCertificate : Prop :=
  ∀ n m : Nat, 10^100000 < n → n+5 ≤ m → lcm5 n ≠ lcm5 m

theorem no_disjoint_collision (finite : ContinuedFractionCertificate)
    (tail : AbelianLogarithmCertificate) {n m : Nat} (gap : n+5 ≤ m) :
    lcm5 n ≠ lcm5 m := by
  rcases Nat.lt_or_ge (10^100000 : Nat) n with beyond | within
  · exact tail n m beyond gap
  · exact finite n m within gap

theorem classify_equal (finite : ContinuedFractionCertificate)
    (tail : AbelianLogarithmCertificate) {n m : Nat} (lt : n < m) :
    lcm5 n = lcm5 m ↔ overlapPair n m := by
  by_cases overlap : m < n+5
  · exact overlapping_collision_iff lt overlap
  · have gap := Nat.le_of_not_gt overlap
    constructor
    · intro equal
      exact False.elim (no_disjoint_collision finite tail gap equal)
    · unfold overlapPair
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> omega

end Erdos677LengthFiveGlobal

#print axioms Erdos677LengthFiveGlobal.centered_product
#print axioms Erdos677LengthFiveGlobal.sextic_from_product
#print axioms Erdos677LengthFiveGlobal.collision_has_sextic_point
#print axioms Erdos677LengthFiveGlobal.classify_equal
