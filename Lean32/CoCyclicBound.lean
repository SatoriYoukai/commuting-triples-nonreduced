import CyclicBound

noncomputable section
namespace CT

open scoped Matrix
open Module

variable {K : Type*} [Field K] {n r : ℕ}

/-- Transposition transports a simultaneous centralizer to the dual one. -/
private theorem joint_transpose_le (X Y : Matrix (Fin n) (Fin n) K) :
    finrank K (jointCentralizer K X Y) ≤ finrank K (jointCentralizer K Xᵀ Yᵀ) := by
  let e := Matrix.transposeLinearEquiv (Fin n) (Fin n) K K
  have hmap : ∀ A ∈ jointCentralizer K X Y,
      e.toLinearMap A ∈ jointCentralizer K Xᵀ Yᵀ := by
    intro A hA
    rw [mem_jointCentralizer] at hA
    change Aᵀ * Xᵀ = Xᵀ * Aᵀ ∧ Aᵀ * Yᵀ = Yᵀ * Aᵀ
    constructor
    · rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hA.1]
    · rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hA.2]
  apply LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap.restrict hmap)
  intro a b hab
  apply Subtype.ext
  apply e.injective
  exact congrArg Subtype.val hab

private theorem nilpotent_dual {X : Matrix (Fin n) (Fin n) K}
    (h : IsNilpotent X) : IsNilpotent Xᵀ := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [← Matrix.transpose_pow, hm, Matrix.transpose_zero]⟩

/-- A cyclic dual action on the kernel gives the same joint-centralizer bound. -/
theorem finrank_jointCentralizer_le_of_cocyclic
    (X Y Q : Matrix (Fin n) (Fin n) K)
    (ip : Matrix (Fin n) (Fin r) K) (pp : Matrix (Fin r) (Fin n) K)
    (hX : IsNilpotent X) (hY : IsNilpotent Y) (hXY : X * Y = Y * X)
    (hQ : X * Q * X = X) (hi : ip * pp = 1 - Q * X) (hp : pp * ip = 1)
    (hr : 0 < r) (hreg : (pp * Y * ip) ^ (r - 1) ≠ 0) :
    finrank K (jointCentralizer K X Y) ≤ n := by
  refine (joint_transpose_le X Y).trans
    (finrank_jointCentralizer_le_of_cyclic Xᵀ Yᵀ Qᵀ ppᵀ ipᵀ
      (nilpotent_dual hX) (nilpotent_dual hY) ?_ ?_ ?_ ?_ hr ?_)
  · rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hXY]
  · simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hQ
  · rw [← Matrix.transpose_mul, hi, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul]
  · rw [← Matrix.transpose_mul, hp, Matrix.transpose_one]
  · intro hz
    apply hreg
    simpa only [Matrix.transpose_pow, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero, Matrix.mul_assoc] using congrArg Matrix.transpose hz

end CT
