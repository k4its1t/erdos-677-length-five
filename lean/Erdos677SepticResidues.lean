import Std

namespace Erdos677SepticResidues

def center (x : Int) : Int := x * (x^2 - 1) * (x^2 - 4) * (x^2 - 9)

def trimmed (u : Int) : Int := (u + 4) * (u + 3)^2 * (u - 5)^2

def shifted (u : Int) : Int := u^2 * trimmed u

def residual (p q u : Int) : Int :=
  42*p^3*(p+q)*u^3 + 44*p^2*(p^2+p*q+q^2)*u^2
    - 465*p*(p^3+p^2*q+p*q^2+q^3)*u
    - 900*(p^4+p^3*q+p^2*q^2+p*q^3+q^4)

def traceResidual (p q w : Int) : Int :=
  let r := p*q
  let s := p^2 + q^2
  42*r^3*w^3 + 44*(s+r)*r^2*w^2 - 465*s*(s+2*r)*r*w
    - 900*(s+2*r)*(s^2+s*r-r^2)

theorem square_center (x : Int) : shifted (x^2 - 4) = center x ^ 2 := by
  unfold shifted trimmed center
  grind only

theorem septic_residue (p q d : Int) :
    q^7 * shifted (d*p) - p^7 * shifted (d*q) =
      p^2 * (p-q) * (d*q)^2 * residual p q (d*q) := by
  unfold shifted trimmed residual
  grind only

theorem trace_residue (p q d : Int) :
    (p+q)^2 * residual p q (d*q) = traceResidual p q (d*(p+q)) := by
  unfold residual traceResidual
  dsimp
  grind only

theorem normalized_residue {a b p q d : Int} (nonzero : d*q ≠ 0)
    (equation : a^2 * shifted (d*p) = b^2 * shifted (d*q)) :
    a^2 * p^2 * (p-q) * residual p q (d*q) =
      (b^2*q^7 - a^2*p^7) * trimmed (d*q) := by
  have derived := congrArg (a^2 * ·) (septic_residue p q d)
  have factor : a^2 * (q^7 * shifted (d*p) - p^7 * shifted (d*q)) =
      q^7 * (a^2 * shifted (d*p)) - a^2 * p^7 * shifted (d*q) := by grind only
  rw [factor, equation, shifted] at derived
  have multiplied : (d*q)^2 * (a^2 * p^2 * (p-q) * residual p q (d*q) -
      (b^2*q^7 - a^2*p^7) * trimmed (d*q)) = 0 := by grind only
  rcases Int.mul_eq_zero.mp multiplied with impossible | difference
  · have square : (d*q)*(d*q) = 0 := by
      simpa [Int.pow_succ] using impossible
    exact False.elim (nonzero ((Int.mul_eq_zero.mp square).elim id id))
  · exact Int.sub_eq_zero.mp difference

theorem shifted_divisibility {a b p q d : Int} (nonzero : d*q ≠ 0)
    (equation : a^2 * shifted (d*p) = b^2 * shifted (d*q)) :
    b^2*q^7 - a^2*p^7 ∣ a^2 * p^2 * (p-q) * residual p q (d*q) := by
  exact ⟨trimmed (d*q), normalized_residue nonzero equation⟩

theorem residual_modulus {a b p q d r : Int} (nonzero : d*q ≠ 0)
    (equation : a^2 * shifted (d*p) = b^2 * shifted (d*q))
    (inDifference : r ∣ b^2*q^7 - a^2*p^7)
    (coprime : r.gcd (a^2 * p^2 * (p-q)) = 1) :
    r ∣ residual p q (d*q) := by
  have full := Int.dvd_trans inDifference (shifted_divisibility nonzero equation)
  have reduced := Int.dvd_gcd_mul_iff_dvd_mul.mpr full
  simpa [coprime] using reduced

theorem ratio_two_mod_37_certificate :
    (∀ z : Fin 37, ((z.val : Int)^7) % 37 = 4 → z.val = 3) ∧
    (∀ x : Fin 37, residual 3 1 ((x.val : Int)^2 - 4) % 37 ≠ 0) := by
  decide +kernel

def roots1559 : List (Nat × Nat × Nat) := [
  (1, 2, 1381), (1, 3, 1348), (1, 4, 504), (1, 5, 1311), (1, 6, 142),
  (1, 10, 492), (1, 12, 1227), (1, 15, 881), (1, 20, 1287), (1, 30, 641),
  (1, 60, 1268), (2, 3, 588), (2, 5, 632), (2, 15, 722), (3, 4, 5),
  (3, 5, 245), (3, 10, 42), (3, 20, 319), (4, 5, 49), (4, 15, 574),
  (5, 6, 12), (5, 12, 982)]

theorem roots1559_coverage : ∀ a b : Fin 61,
    0 < a.val → a.val < b.val → (60 : Nat) % (a.val*b.val) = 0 →
    Nat.gcd a.val b.val = 1 →
    roots1559.any (fun (a', b', _) => a.val == a' && b.val == b') = true := by
  decide +kernel

theorem septic_roots_mod_1559 : ∀ i : Fin roots1559.length,
    let (a,b,z) := roots1559.get i
    (a^2 * z^7) % 1559 = b^2 % 1559 := by
  decide +kernel

end Erdos677SepticResidues

#print axioms Erdos677SepticResidues.square_center
#print axioms Erdos677SepticResidues.septic_residue
#print axioms Erdos677SepticResidues.trace_residue
#print axioms Erdos677SepticResidues.normalized_residue
#print axioms Erdos677SepticResidues.shifted_divisibility
#print axioms Erdos677SepticResidues.residual_modulus
#print axioms Erdos677SepticResidues.ratio_two_mod_37_certificate
#print axioms Erdos677SepticResidues.roots1559_coverage
#print axioms Erdos677SepticResidues.septic_roots_mod_1559
