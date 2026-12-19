import Mathlib

noncomputable section
namespace CT

variable (K : Type*) [Field K] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) K

def jointCentralizer (X Y : M) : Submodule K M where
  carrier := {A | A * X = X * A ∧ A * Y = Y * A}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact ⟨by rw [add_mul, mul_add, ha.1, hb.1], by rw [add_mul, mul_add, ha.2, hb.2]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨by rw [Matrix.smul_mul, Matrix.mul_smul, ha.1],
      by rw [Matrix.smul_mul, Matrix.mul_smul, ha.2]⟩

theorem mem_jointCentralizer (X Y A : M) :
    A ∈ jointCentralizer K X Y ↔ A * X = X * A ∧ A * Y = Y * A := Iff.rfl
end CT
end
