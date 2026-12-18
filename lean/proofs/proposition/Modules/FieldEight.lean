import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace FieldEight

open Polynomial

instance : Fact (Nat.Prime 2) := ⟨by decide⟩

noncomputable def poly : (ZMod 2)[X] := X^3 + (X + 1)

theorem poly_deg : poly.natDegree = 3 := by
  unfold poly
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · have h : (X + 1 : (ZMod 2)[X]).natDegree = 1 := natDegree_X_add_C _
    simp [h]

theorem poly_monic : poly.Monic := by
  unfold poly
  apply (monic_X_pow 3).add_of_left
  rw [show (X + 1 : (ZMod 2)[X]).degree = 1 from degree_X_add_C (1 : ZMod 2), degree_X_pow]
  decide

theorem poly_irreducible : Irreducible poly := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [poly_deg]
  · intro x
    change eval x poly ≠ 0
    have h : x = 0 ∨ x = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x
    rcases h with rfl | rfl
    · simp [poly]
    · simp only [poly, eval_add, eval_pow, eval_one, eval_X, one_pow]
      decide

instance : Fact (Irreducible poly) := ⟨poly_irreducible⟩

abbrev F8 := AdjoinRoot poly

instance : Finite F8 := by
  let basis := (AdjoinRoot.powerBasis' poly_monic).basis
  exact Finite.of_injective basis.repr basis.repr.injective

theorem field_card : Nat.card F8 = 8 := by
  let basis := (AdjoinRoot.powerBasis' poly_monic).basis
  let e : F8 ≃ (Fin poly.natDegree → ZMod 2) :=
    basis.repr.toEquiv.trans Finsupp.equivFunOnFinite
  rw [Nat.card_congr e, Nat.card_pi, poly_deg]
  simp

#print axioms field_card

end FieldEight
