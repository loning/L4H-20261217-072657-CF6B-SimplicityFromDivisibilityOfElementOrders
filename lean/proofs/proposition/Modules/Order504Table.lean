import FieldEightCompute

namespace FieldEight

structure RawMatrix where
  a : Raw
  b : Raw
  c : Raw
  d : Raw
  deriving DecidableEq, Fintype

def rawIdentity : RawMatrix := ⟨(1,0,0), 0, 0, (1,0,0)⟩

def rawMatrixMul (x y : RawMatrix) : RawMatrix :=
  ⟨rawMul x.a y.a + rawMul x.b y.c, rawMul x.a y.b + rawMul x.b y.d,
    rawMul x.c y.a + rawMul x.d y.c, rawMul x.c y.b + rawMul x.d y.d⟩

def rawPow (x : RawMatrix) : ℕ → RawMatrix
  | 0 => rawIdentity
  | n + 1 => rawMatrixMul (rawPow x n) x

def rawDet (x : RawMatrix) : Raw :=
  rawMul x.a x.d + rawMul x.b x.c

abbrev RawSL := {x : RawMatrix // rawDet x = (1,0,0)}

abbrev RawClass (n : ℕ) := {x : RawSL // x.val ≠ rawIdentity ∧ rawPow x.val n = rawIdentity}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem rawSpectrum : ∀ x : RawSL,
    rawPow x.val 2 = rawIdentity ∨ rawPow x.val 9 = rawIdentity ∨
      rawPow x.val 7 = rawIdentity := by decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem rawClassCounts : Fintype.card (RawClass 9) = 224 ∧
    Fintype.card (RawClass 7) = 216 := by decide +kernel

#print axioms rawSpectrum
#print axioms rawClassCounts

end FieldEight
