import Order504Matrix

namespace FieldEight

open Polynomial

abbrev Raw := ZMod 2 × ZMod 2 × ZMod 2

noncomputable def α : F8 := AdjoinRoot.root poly

noncomputable def evalRaw (x : Raw) : F8 :=
  AdjoinRoot.of poly x.1 + AdjoinRoot.of poly x.2.1 * α +
    AdjoinRoot.of poly x.2.2 * α ^ 2

def rawMul (x y : Raw) : Raw :=
  let (a, b, c) := x
  let (d, e, f) := y
  (a * d + b * f + c * e, a * e + b * d + b * f + c * e + c * f,
    a * f + b * e + c * d + c * f)

theorem root_cubed : α ^ 3 = α + 1 := by
  have h := AdjoinRoot.eval₂_root poly
  change (X ^ 3 + (X + 1) : (ZMod 2)[X]).eval₂ (AdjoinRoot.of poly) α = 0 at h
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_add, eval₂_X, eval₂_one] at h
  calc
    α ^ 3 = -(α + 1) := eq_neg_of_add_eq_zero_left h
    _ = α + 1 := neg_eq_iff_add_eq_zero.mpr (CharTwo.add_self_eq_zero _)

@[simp] theorem evalRaw_zero : evalRaw 0 = 0 := by simp [evalRaw]

@[simp] theorem evalRaw_unit : evalRaw (1, 0, 0) = 1 := by simp [evalRaw]

@[simp] theorem evalRaw_add (x y : Raw) : evalRaw (x + y) = evalRaw x + evalRaw y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  simp only [evalRaw, Prod.fst_add, Prod.snd_add, map_add]
  ring

@[simp] theorem evalRaw_mul (x y : Raw) : evalRaw (rawMul x y) = evalRaw x * evalRaw y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  simp only [evalRaw, rawMul, map_add, map_mul]
  set A := AdjoinRoot.of poly a
  set B := AdjoinRoot.of poly b
  set C := AdjoinRoot.of poly c
  set D := AdjoinRoot.of poly d
  set E := AdjoinRoot.of poly e
  set F := AdjoinRoot.of poly f
  calc
    _ = A * D + (A * E + B * D) * α + (A * F + B * E + C * D) * α ^ 2 +
        (B * F + C * E) * (α + 1) + C * F * (α * (α + 1)) := by ring
    _ = A * D + (A * E + B * D) * α + (A * F + B * E + C * D) * α ^ 2 +
        (B * F + C * E) * α ^ 3 + C * F * α ^ 4 := by
      rw [show α ^ 4 = α * α ^ 3 by ring, root_cubed]
    _ = _ := by ring

theorem evalRaw_surj : Function.Surjective evalRaw := by
  intro x
  let pb := AdjoinRoot.powerBasis' poly_monic
  let b : Module.Basis (Fin 3) (ZMod 2) F8 := pb.basis.reindex (finCongr poly_deg)
  have hb (i : Fin 3) : b i = α ^ i.val := by
    rw [show b = pb.basis.reindex (finCongr poly_deg) from rfl, Module.Basis.reindex_apply,
      pb.basis_eq_pow]
    rfl
  let coeff := b.equivFun x
  refine ⟨(coeff 0, coeff 1, coeff 2), ?_⟩
  have h := b.equivFun.symm_apply_apply x
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three] at h
  exact Eq.trans (by simp [evalRaw, hb, Algebra.smul_def, AdjoinRoot.algebraMap_eq, coeff]) h

theorem evalRaw_bij : Function.Bijective evalRaw := by
  let _ := Fintype.ofFinite F8
  apply (Nat.bijective_iff_surjective_and_card evalRaw).2
  refine ⟨evalRaw_surj, ?_⟩
  rw [field_card, Nat.card_eq_fintype_card]
  decide

noncomputable def rawEquiv : Raw ≃ F8 := Equiv.ofBijective evalRaw evalRaw_bij

end FieldEight
