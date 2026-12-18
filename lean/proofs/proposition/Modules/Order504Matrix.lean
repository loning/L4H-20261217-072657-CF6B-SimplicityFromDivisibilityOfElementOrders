import FieldEight
import Order504
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

namespace FieldEight

open Matrix

abbrev SL28 := Matrix.SpecialLinearGroup (Fin 2) F8

theorem card_SL28 : Nat.card SL28 = 504 := by
  let _ := Fintype.ofFinite F8
  have h : Fintype.card F8 = 8 := Nat.card_eq_fintype_card.symm.trans field_card
  rw [Matrix.card_SL_field, h, Fin.prod_univ_two]
  decide

theorem char_two : (2 : F8) = 0 := by
  have h : ((2 : ℕ) : ZMod 2) = 0 := by decide
  have hh := congrArg (AdjoinRoot.of poly) h
  rw [map_natCast, map_zero] at hh
  exact hh

instance : CharP F8 2 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr char_two

theorem center_SL28 : Subgroup.center SL28 = ⊥ := by
  apply le_antisymm _ bot_le
  intro A hA
  obtain ⟨a,ha,hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  rw [Fintype.card_fin] at ha
  have heq : a = 1 := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [sub_pow_char (p := 2), ha, one_pow, sub_self]
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  rw [← hscalar, heq, Matrix.SpecialLinearGroup.coe_one]
  exact map_one (Matrix.scalar (Fin 2) : F8 →+* Matrix (Fin 2) (Fin 2) F8)

#print axioms card_SL28
#print axioms center_SL28

end FieldEight
