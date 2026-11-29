import Std

namespace Erdos677RadicalReduction

theorem reciprocal_seventh_identity (u v : Int) :
    (u + v) ^ 7 - 7 * (u * v) * (u + v) ^ 5 + 14 * (u * v) ^ 2 * (u + v) ^ 3
      - 7 * (u * v) ^ 3 * (u + v) = u ^ 7 + v ^ 7 := by
  grind only

theorem trace_numerator_equation {x y c z : Int}
    (square : z ^ 2 = (x ^ 2 - c) * (y ^ 2 - c)) :
    let w := 2 * (x * y - z)
    w ^ 2 - 4 * x * y * w + 4 * c * (x ^ 2 + y ^ 2 - c) = 0 := by
  dsimp
  have expansion :
      (2 * (x * y - z)) ^ 2 - 4 * x * y * (2 * (x * y - z))
        + 4 * c * (x ^ 2 + y ^ 2 - c) =
      4 * (z ^ 2 - (x ^ 2 - c) * (y ^ 2 - c)) := by
    grind only
  rw [expansion, square, Int.sub_self, Int.mul_zero]

theorem gcd_scaled_powers {a b p q : Nat} (r s : Nat) (coprime : p.Coprime q) :
    (a * p^r).gcd (b * q^s) ∣ a * b := by
  have left : (a * p^r).gcd (b * q^s) ∣ (a * b) * p^r := by
    rw [show (a * b) * p^r = (a * p^r) * b by ac_rfl]
    exact Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_mul_right ..)
  have right : (a * p^r).gcd (b * q^s) ∣ (a * b) * q^s := by
    rw [show (a * b) * q^s = (b * q^s) * a by ac_rfl]
    exact Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.dvd_mul_right ..)
  have combined := Nat.dvd_gcd left right
  have powered := Nat.Coprime.pow r s coprime
  change (p^r).gcd (q^s) = 1 at powered
  rwa [Nat.gcd_mul_left, powered, Nat.mul_one] at combined

theorem kernel_dimension :
    (7 : Nat)*(392+1)-21 = 2730 ∧ 4*679 = 2716 ∧ 195*(2730-2716) > 2716 := by
  decide +kernel

theorem packet_margin :
    (83 : Nat)*10000 - 150*5533 = 50 ∧ 26*679-45*392 = 14 := by
  decide +kernel

theorem auxiliary_height_constants :
    (8 : Nat)*19*15*11*7*3^2 > 60*4^7 ∧
      115200^10 < 10^51 ∧ 51*678+5*392 ≤ 10*3654 ∧
      7*713310+31 < 5000000 ∧ 14*5000000 > 45*723000 := by
  decide +kernel

theorem radical_exponent_comparison :
    (90203 : Nat)*1000 < 891*101269 ∧ 8*11066 < 101269 ∧
      3600 < 3^8 ∧ 1012690-90203*11 = 20457 := by
  decide +kernel

theorem radical_coefficient : (140 : Nat)*30*3600*3 < 10^8 := by
  decide +kernel

theorem explicit_abc_margin :
    (49777767 : Nat)*20457 > 1012690*(1000000+9) ∧
      448*5000000 > 45*(49777767+10) := by
  decide +kernel

end Erdos677RadicalReduction

#print axioms Erdos677RadicalReduction.reciprocal_seventh_identity
#print axioms Erdos677RadicalReduction.trace_numerator_equation
#print axioms Erdos677RadicalReduction.gcd_scaled_powers
#print axioms Erdos677RadicalReduction.explicit_abc_margin
