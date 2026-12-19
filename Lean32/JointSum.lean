import Joint
import SpectralData

noncomputable section
namespace CT

variable {K : Type*} [Field K] {n : ℕ}

/-- Removing a scalar from either operator preserves the joint centralizer. -/
theorem jointCentralizer_shift (X Y : Matrix (Fin n) (Fin n) K) (α β : K) :
    jointCentralizer K (X - α • 1) (Y - β • 1) = jointCentralizer K X Y := by
  apply Submodule.ext
  intro A
  simp only [mem_jointCentralizer, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_left_inj]

variable {X Y : Matrix (Fin n) (Fin n) K}

theorem spectral_intertwine (d : SpectralData X) (i : Fin d.d)
    (A : Matrix (Fin n) (Fin n) K) (hA : A * X = X * A) :
    d.I i * (d.P i * A * d.I i) = A * d.I i := by
  calc
    _ = (d.I i * d.P i) * A * d.I i := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← d.comm i A hA, Matrix.mul_assoc, Matrix.mul_assoc (d.I i),
        d.PI i, Matrix.mul_one]

theorem spectral_project (d : SpectralData X) (i : Fin d.d)
    (A : Matrix (Fin n) (Fin n) K) (hA : A * X = X * A) :
    (d.P i * A * d.I i) * d.P i = d.P i * A := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, d.comm i A hA,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, d.PI i, Matrix.one_mul]

private theorem spectral_mul (d : SpectralData X) (i : Fin d.d)
    (A B : Matrix (Fin n) (Fin n) K) (hB : B * X = X * B) :
    (d.P i * A * d.I i) * (d.P i * B * d.I i) = d.P i * (A * B) * d.I i := by
  rw [Matrix.mul_assoc (d.P i * A) (d.I i), spectral_intertwine d i B hB]
  simp only [Matrix.mul_assoc]

theorem spectral_commute (d : SpectralData X) (i : Fin d.d)
    (A B : Matrix (Fin n) (Fin n) K)
    (hA : A * X = X * A) (hB : B * X = X * B) (hAB : A * B = B * A) :
    (d.P i * A * d.I i) * (d.P i * B * d.I i) =
      (d.P i * B * d.I i) * (d.P i * A * d.I i) := by
  rw [spectral_mul d i A B hB, spectral_mul d i B A hA, hAB]

/-- Restriction to all spectral blocks is injective, so the bounds add. -/
theorem finrank_jointCentralizer_le_of_spectral (hXY : X * Y = Y * X) (d : SpectralData X)
    (h : ∀ i, Module.finrank K (jointCentralizer K (d.P i * X * d.I i)
      (d.P i * Y * d.I i)) ≤ d.k i) :
    Module.finrank K (jointCentralizer K X Y) ≤ n := by
  let T := fun i => jointCentralizer K (d.P i * X * d.I i) (d.P i * Y * d.I i)
  let f : jointCentralizer K X Y →ₗ[K] (∀ i, ↥(T i)) :=
    { toFun := fun A i => ⟨d.P i * A.val * d.I i,
        spectral_commute d i A.val X A.property.1 rfl A.property.1,
        spectral_commute d i A.val Y A.property.1 hXY.symm A.property.2⟩
      map_add' := by
        intro A B
        funext i
        apply Subtype.ext
        change d.P i * (A.val + B.val) * d.I i =
          d.P i * A.val * d.I i + d.P i * B.val * d.I i
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c A
        funext i
        apply Subtype.ext
        change d.P i * (c • A.val) * d.I i = c • (d.P i * A.val * d.I i)
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  have hf : Function.Injective f := by
    intro A B hab
    apply Subtype.ext
    have hcol (i : Fin d.d) : A.val * d.I i = B.val * d.I i := by
      have hi : d.P i * A.val * d.I i = d.P i * B.val * d.I i :=
        congrArg Subtype.val (congrFun hab i)
      rw [← spectral_intertwine d i A.val A.property.1,
        ← spectral_intertwine d i B.val B.property.1, hi]
    have he : A.val * (∑ i, d.I i * d.P i) = B.val * (∑ i, d.I i * d.P i) := by
      rw [Matrix.mul_sum, Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcol i]
    simpa only [d.sum_IP, Matrix.mul_one] using he
  calc
    _ ≤ Module.finrank K (∀ i, ↥(T i)) := LinearMap.finrank_le_finrank_of_injective hf
    _ = ∑ i, Module.finrank K (T i) := Module.finrank_pi_fintype K
    _ ≤ ∑ i, d.k i := Finset.sum_le_sum fun i _ => h i
    _ = n := d.sum_k

end CT
end
