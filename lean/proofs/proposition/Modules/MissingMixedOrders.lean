import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

namespace OrderDivisibility

variable {G S : Type} [Group G] [Group S] [Finite G] [Finite S]

/-- The fixed-point congruence of ElonSG's PSL₂(7) checkpoint, applied to a
prime that divides the order of the full group but not the normal subgroup.
https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/issues/3#issuecomment-7832155214 -/
theorem normal_subgroup_modEq_one (f : G ≃ S) (hf : ∀ x : G, orderOf x ∣ orderOf (f x))
    {q : ℕ} [hq : Fact q.Prime] (N : Subgroup G) [N.Normal] (hN : ¬ q ∣ Nat.card N)
    (missing : ∀ p, p.Prime → p ∣ Nat.card N → ∀ x : S, orderOf x ≠ p * q)
    (z : G) (hz : orderOf z = q) : Nat.card N ≡ 1 [MOD q] := by
  let C := Subgroup.zpowers z
  let : MulAction C N := MulAction.compHom N ((MulAut.conjNormal (H := N)).comp C.subtype)
  have hC : IsPGroup q C := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, hz, pow_one]
  have fixed (x : N) (hx : x ∈ MulAction.fixedPoints C N) : x = 1 := by
    by_contra hn
    obtain ⟨p, hp, hp_order⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hn)
    have hpN : p ∣ Nat.card N := hp_order.trans (orderOf_dvd_natCard x)
    have hcop : (orderOf x).Coprime q := by
      rw [Nat.coprime_comm]
      exact hq.out.coprime_iff_not_dvd.mpr fun hd => hN (hd.trans (orderOf_dvd_natCard x))
    let k := orderOf x / p
    let y : G := (x : G) ^ k
    have hy : orderOf y = p := by
      have h := orderOf_pow_orderOf_div (orderOf_pos x).ne' hp_order
      rw [show y = N.subtype (x ^ k) by simp [y], orderOf_injective _ N.subtype_injective]
      exact h
    have hzfix := congrArg Subtype.val (MulAction.mem_fixedPoints.mp hx ⟨z, Subgroup.mem_zpowers z⟩)
    change z * (x : G) * z⁻¹ = x at hzfix
    have hcommute : Commute z (x : G) := by
      change z * (x : G) = (x : G) * z
      simpa [mul_assoc] using congrArg (· * z) hzfix
    have hcop' : p.Coprime q := hcop.coprime_dvd_left hp_order
    have hprod : orderOf (y * z) = p * q := by
      rw [(hcommute.pow_right k).symm.orderOf_mul_eq_mul_orderOf_of_coprime, hy, hz]
      rwa [hy, hz]
    have hdiv : p * q ∣ orderOf (f (y * z)) := hprod ▸ hf (y * z)
    have hpow := orderOf_pow_orderOf_div (orderOf_pos (f (y * z))).ne' hdiv
    exact missing p hp hpN _ hpow
  have fixed_one : (1 : N) ∈ MulAction.fixedPoints C N := by
    apply MulAction.mem_fixedPoints.mpr
    intro c
    change MulAut.conjNormal (H := N) (c : G) (1 : N) = 1
    exact map_one _
  let : Unique (MulAction.fixedPoints C N) :=
    ⟨⟨⟨1, fixed_one⟩⟩,
      fun x => Subtype.ext (fixed x.val x.property)⟩
  simpa using hC.card_modEq_card_fixedPoints N

end OrderDivisibility
