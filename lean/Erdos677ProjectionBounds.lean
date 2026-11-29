import Std

/-!
Integer lemmas for the projection bounds in Erdős problem 677.
The limiting measure and power-series arguments appear in the written proof.
-/

namespace Erdos677ProjectionBounds

structure Packet where
  weight : Nat
  x : Int
  y : Int
  dvd_x : (weight : Int) ∣ x
  dvd_y : (weight : Int) ∣ y

def packetProduct (packets : List Packet) : Nat :=
  (packets.map Packet.weight).prod

def listLcm : List Nat → Nat
  | [] => 1
  | value :: values => value.lcm (listLcm values)

theorem dvd_listLcm {value : Nat} {values : List Nat}
    (h : value ∈ values) : value ∣ listLcm values := by
  induction values with
  | nil => simp at h
  | cons next values ih =>
    rcases List.mem_cons.mp h with eq | mem
    · subst next
      exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih mem) (Nat.dvd_lcm_right _ _)

private theorem coprime_packetProduct {weight : Nat} {packets : List Packet}
    (h : ∀ packet ∈ packets, weight.Coprime packet.weight) :
    weight.Coprime (packetProduct packets) := by
  induction packets with
  | nil => simp [packetProduct, Nat.Coprime]
  | cons packet packets ih =>
    have head := h packet (by simp)
    have tail := ih (fun next mem => h next (List.mem_cons_of_mem _ mem))
    simpa [packetProduct] using head.mul_right tail

private theorem packetProduct_dvd {packets : List Packet} {value : Nat}
    (coprime : packets.Pairwise (fun first second => first.weight.Coprime second.weight))
    (h : ∀ packet ∈ packets, packet.weight ∣ value) : packetProduct packets ∣ value := by
  induction packets with
  | nil => simp [packetProduct]
  | cons packet packets ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp coprime
    have separate := coprime_packetProduct head
    have dvdHead := h packet (by simp)
    have dvdTail := ih tail (fun next mem => h next (List.mem_cons_of_mem _ mem))
    simpa [packetProduct] using separate.mul_dvd_of_dvd_of_dvd dvdHead dvdTail

/-- The weight of each selected packet divides its projected coordinate.
The whole product therefore divides the LCM of any covering list. -/
theorem projection_product_dvd_lcm (packets : List Packet) (values : List Nat)
    (a b : Int)
    (coprime : packets.Pairwise (fun first second => first.weight.Coprime second.weight))
    (inside : ∀ packet ∈ packets, (a * packet.x + b * packet.y).natAbs ∈ values) :
    packetProduct packets ∣ listLcm values := by
  apply packetProduct_dvd coprime
  intro packet mem
  have dvdForm : (packet.weight : Int) ∣ a * packet.x + b * packet.y :=
    Int.dvd_add (Int.dvd_mul_of_dvd_right packet.dvd_x)
      (Int.dvd_mul_of_dvd_right packet.dvd_y)
  have dvdAbs : packet.weight ∣ (a * packet.x + b * packet.y).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dvdForm
  exact Nat.dvd_trans dvdAbs (dvd_listLcm (inside packet mem))

structure WeightedIndex where
  weight : Int
  x : Int
  y : Int

def secondMoment (projection : WeightedIndex → Int) (indices : List WeightedIndex) : Int :=
  (indices.map (fun point => point.weight * projection point ^ 2)).sum

/-- The mixed terms cancel for every list of weighted indices. -/
theorem weighted_second_moment (indices : List WeightedIndex) (r s : Int) :
    secondMoment (fun point => r * point.x - s * point.y) indices +
        r * s * secondMoment (fun point => point.x + point.y) indices =
      r * (r + s) * secondMoment WeightedIndex.x indices +
        s * (r + s) * secondMoment WeightedIndex.y indices := by
  induction indices with
  | nil => simp [secondMoment]
  | cons point indices ih =>
    simp only [secondMoment, List.map_cons, List.sum_cons] at ih ⊢
    have pointIdentity :
        point.weight * (r * point.x - s * point.y) ^ 2 +
            r * s * (point.weight * (point.x + point.y) ^ 2) =
          r * (r + s) * (point.weight * point.x ^ 2) +
            s * (r + s) * (point.weight * point.y ^ 2) := by
      grind only
    have rearrange (p q u v a : Int) :
        p + q + a * (u + v) = (p + a * u) + (q + a * v) := by
      rw [Int.mul_add]
      omega
    rw [rearrange, pointIdentity, ih]
    simp only [Int.mul_add]
    omega

/-- The numerical inequality in the finite gap bound. -/
theorem finite_gap_constants :
    4 * ((501 : Rat) / 500) + 24 * (3 / 500) <
      ((497 : Rat) / 500) ^ 3 * (((20 : Rat) / 11) ^ 2 + ((500 : Rat) / 501) ^ 2) := by
  decide +kernel

end Erdos677ProjectionBounds

#print axioms Erdos677ProjectionBounds.projection_product_dvd_lcm
#print axioms Erdos677ProjectionBounds.weighted_second_moment
#print axioms Erdos677ProjectionBounds.finite_gap_constants
