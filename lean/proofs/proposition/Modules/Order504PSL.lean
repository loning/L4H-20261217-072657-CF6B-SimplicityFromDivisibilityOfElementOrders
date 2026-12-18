import Order504Table

namespace FieldEight

open Matrix

noncomputable def evalMatrix (x : RawMatrix) : Matrix (Fin 2) (Fin 2) F8 :=
  !![evalRaw x.a, evalRaw x.b; evalRaw x.c, evalRaw x.d]

noncomputable def rawMatrixEquiv : RawMatrix ≃ Matrix (Fin 2) (Fin 2) F8 where
  toFun := evalMatrix
  invFun A := ⟨rawEquiv.symm (A 0 0), rawEquiv.symm (A 0 1),
               rawEquiv.symm (A 1 0), rawEquiv.symm (A 1 1)⟩
  left_inv x := by
    have h (u : Raw) : rawEquiv.symm (evalRaw u) = u := rawEquiv.symm_apply_apply u
    cases x
    dsimp [evalMatrix]
    simp only [h]
  right_inv A := by
    have h (z : F8) : evalRaw (rawEquiv.symm z) = z := rawEquiv.apply_symm_apply z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evalMatrix, h]

theorem evalDet (x : RawMatrix) :
    (evalMatrix x).det = evalRaw (rawDet x) := by
  rw [evalMatrix, Matrix.det_fin_two_of]
  simp only [rawDet, evalRaw_add, evalRaw_mul, sub_eq_add_neg]
  rw [neg_eq_iff_add_eq_zero.mpr (CharTwo.add_self_eq_zero _)]

noncomputable def rawSLEquiv : RawSL ≃ SL28 :=
  rawMatrixEquiv.subtypeEquiv (fun x => by
    change rawDet x = (1,0,0) ↔ (evalMatrix x).det = 1
    rw [evalDet, ← evalRaw_unit]
    exact evalRaw_bij.injective.eq_iff.symm)

@[simp] theorem evalMatrix_one : evalMatrix rawIdentity = 1 := by
  simp [evalMatrix, rawIdentity, Matrix.one_fin_two]

theorem evalMatrix_mul (x y : RawMatrix) :
    evalMatrix (rawMatrixMul x y) = evalMatrix x * evalMatrix y := by
  simp [evalMatrix, rawMatrixMul]

theorem evalMatrix_pow (x : RawMatrix) (n : ℕ) :
    evalMatrix (rawPow x n) = evalMatrix x ^ n := by
  induction n with
  | zero => simp [rawPow]
  | succ n ih => rw [rawPow, evalMatrix_mul, ih, pow_succ]

theorem rawPow_eq_iff (x : RawSL) (n : ℕ) :
    rawPow x.val n = rawIdentity ↔ rawSLEquiv x ^ n = 1 := by
  have h : (rawSLEquiv x ^ n).val = (1 : SL28).val ↔ rawSLEquiv x ^ n = 1 :=
    Subtype.coe_injective.eq_iff
  rw [← h, Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  change rawPow x.val n = rawIdentity ↔ evalMatrix x.val ^ n = 1
  rw [← evalMatrix_pow, ← evalMatrix_one]
  exact rawMatrixEquiv.injective.eq_iff.symm

theorem raw_ne_one_iff (x : RawSL) : x.val ≠ rawIdentity ↔ rawSLEquiv x ≠ 1 := by
  have h : (rawSLEquiv x).val = (1 : SL28).val ↔ rawSLEquiv x = 1 :=
    Subtype.coe_injective.eq_iff
  apply Iff.not
  rw [← h, Matrix.SpecialLinearGroup.coe_one]
  change x.val = rawIdentity ↔ evalMatrix x.val = 1
  rw [← evalMatrix_one]
  exact rawMatrixEquiv.injective.eq_iff.symm

theorem slSpectrum (x : SL28) : orderOf x ∣ 2 ∨ orderOf x ∣ 9 ∨ orderOf x ∣ 7 := by
  obtain ⟨y, rfl⟩ := rawSLEquiv.surjective x
  simpa only [rawPow_eq_iff, orderOf_dvd_iff_pow_eq_one] using rawSpectrum y

private theorem primary_iff_pow (x : SL28) (p n : ℕ)
    (hp : (p = 3 ∧ n = 9) ∨ (p = 7 ∧ n = 7)) :
    (x ≠ 1 ∧ x ^ n = 1) ↔ (x ≠ 1 ∧ p ∣ orderOf x) := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  have hs := OrderDivisibility.order_dvd_504_is_primary (slSpectrum x)
  have hn : (x ≠ 1) = (orderOf x ≠ 1) := propext orderOf_eq_one_iff.not.symm
  rw [hn]
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hs with h | h | h | h | h <;> simp [h]

theorem countPrimary (p n : ℕ) (hp : (p = 3 ∧ n = 9) ∨ (p = 7 ∧ n = 7)) :
    Nat.card (OrderDivisibility.Primary SL28 p) = Fintype.card (RawClass n) := by
  rw [← Nat.card_eq_fintype_card]
  symm
  apply Nat.card_congr (rawSLEquiv.subtypeEquiv _)
  intro x
  change (x.val ≠ rawIdentity ∧ rawPow x.val n = rawIdentity) ↔
    (rawSLEquiv x ≠ 1 ∧ p ∣ orderOf (rawSLEquiv x))
  rw [raw_ne_one_iff, rawPow_eq_iff]
  exact primary_iff_pow _ _ _ hp

abbrev PSL28 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F8

noncomputable def pslSL : PSL28 ≃* SL28 :=
  (QuotientGroup.quotientMulEquivOfEq center_SL28).trans QuotientGroup.quotientBot

theorem simple_of_divisibility_psl28 {G : Type} [Group G] [Finite G]
    (f : G ≃ PSL28) (hf : ∀ g : G, orderOf g ∣ orderOf (f g)) : IsSimpleGroup G := by
  have hp (g : G) : orderOf g ∣ orderOf (pslSL (f g)) := by
    rw [MulEquiv.orderOf_eq]
    exact hf g
  exact OrderDivisibility.simple_order504_of_divisibility (f.trans pslSL.toEquiv)
    hp card_SL28 slSpectrum
    ((countPrimary 3 9 (Or.inl ⟨rfl,rfl⟩)).trans rawClassCounts.1)
    ((countPrimary 7 7 (Or.inr ⟨rfl,rfl⟩)).trans rawClassCounts.2)

#print axioms simple_of_divisibility_psl28

end FieldEight
