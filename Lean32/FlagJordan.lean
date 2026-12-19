import FlagMaps
import InnerNil

/-!
The coefficient differential of a matrix takes values in the sum of
the commutator space and K[X]. Instead of choosing a Jordan basis we
decompose 1 in K[X] for left multiplication by X. On a primary summand
the nilpotent calculation applies after subtracting its eigenvalue.
-/

noncomputable section
namespace CT

variable {K : Type} [Field K] {n : ℕ}
local notation "Mⱼ" => Matrix (Fin n) (Fin n) K

private def flagComm (X : Mⱼ) : Mⱼ →ₗ[K] Mⱼ :=
  LinearMap.mulRight K X - LinearMap.mulLeft K X

private theorem flagComm_ker (X : Mⱼ) :
    LinearMap.ker (flagComm X) = jointCentralizer K X X := by
  ext A
  rw [LinearMap.mem_ker, mem_jointCentralizer, and_self]
  change A * X - X * A = 0 ↔ A * X = X * A
  exact sub_eq_zero

private theorem flagAdjoinBound (X : Mⱼ) :
    Module.finrank K (Algebra.adjoin K {X}).toSubmodule ≤ n := by
  let b := fun i : Fin (minpoly K X).natDegree => X ^ (i : ℕ)
  have h : (Algebra.adjoin K {X}).toSubmodule ≤ Submodule.span K (Set.range b) := by
    intro Y hY
    change Y ∈ Algebra.adjoin K {X} at hY
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hY
    obtain ⟨p, hp⟩ := hY
    exact X.isIntegral.mem_span_pow ⟨p, hp.symm⟩
  have hb := finrank_range_le_card (R := K) b
  rw [Fintype.card_fin] at hb
  have hd := Polynomial.natDegree_le_of_dvd X.minpoly_dvd_charpoly X.charpoly_monic.ne_zero
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hd
  exact (Submodule.finrank_mono h).trans (hb.trans hd)

private theorem flagPower (X : Mⱼ) (μ : K) (B : Algebra.adjoin K {X})
    (h : B ∈ Module.End.maxGenEigenspace (LinearMap.mulLeft K
      (⟨X, Algebra.self_mem_adjoin_singleton K X⟩ : Algebra.adjoin K {X})) μ) :
    ∃ k : ℕ, (X - μ • 1) ^ k * (B : Mⱼ) = 0 := by
  let A := Algebra.adjoin K {X}
  let x : A := ⟨X, Algebra.self_mem_adjoin_singleton K X⟩
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp h
  have he : LinearMap.mulLeft K x - μ • (1 : Module.End K A) =
      LinearMap.mulLeft K (x - μ • 1) := by
    apply LinearMap.ext
    intro y
    change x * y - μ • y = (x - μ • 1) * y
    rw [sub_mul, smul_mul_assoc, one_mul]
  change ((LinearMap.mulLeft K x - μ • (1 : Module.End K A)) ^ k) B = 0 at hk
  rw [he, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply] at hk
  have hz := congrArg (fun y : A => (y : Mⱼ)) hk
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub,
    Subalgebra.coe_smul, Subalgebra.coe_one, Subalgebra.coe_zero] at hz
  exact ⟨k, hz⟩

variable [Algebra ℂ K]

private theorem flagPrimary (X : Mⱼ) (D : Derivation ℂ K K) (μ : K)
    (B : Algebra.adjoin K {X}) (k : ℕ) (hk : (X - μ • 1) ^ k * (B : Mⱼ) = 0) :
    X.map D * (B : Mⱼ) ∈ LinearMap.range (flagComm X) ⊔ (Algebra.adjoin K {X}).toSubmodule := by
  have hc : (B : Mⱼ) * X = X * (B : Mⱼ) :=
    (Algebra.commute_of_mem_adjoin_self B.property).symm
  have hy : (B : Mⱼ) * (X - μ • 1) = (X - μ • 1) * (B : Mⱼ) := by
    rw [mul_sub, sub_mul, hc, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  obtain ⟨S, hS⟩ := nil_columns D (X - μ • 1) k B.val hy hk
  have hd : (X - μ • 1).map D = X.map D - D μ • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
    sub_sub_sub_cancel_right, hd, sub_mul, Matrix.smul_mul, one_mul] at hS
  apply Submodule.mem_sup.mpr
  refine ⟨S * X - X * S, ⟨S, rfl⟩, D μ • B.val,
    (Algebra.adjoin K {X}).toSubmodule.smul_mem _ B.property, ?_⟩
  rw [hS, sub_add_cancel]

variable [IsAlgClosed K]

private theorem flagRange (X : Mⱼ) :
    LinearMap.range (flagDX X) ≤
      LinearMap.range (flagComm X) ⊔ (Algebra.adjoin K {X}).toSubmodule := by
  rintro _ ⟨D, rfl⟩
  let A := Algebra.adjoin K {X}
  let x : A := ⟨X, Algebra.self_mem_adjoin_singleton K X⟩
  let f : Module.End K A := LinearMap.mulLeft K x
  let V := LinearMap.range (flagComm X) ⊔ A.toSubmodule
  have h : (1 : A) ∈ ⨆ μ : K, f.maxGenEigenspace μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  suffices X.map D * ((1 : A) : Mⱼ) ∈ V by
    rw [Subalgebra.coe_one, mul_one] at this
    exact this
  refine Submodule.iSup_induction _ (motive := fun B : A => X.map D * (B : Mⱼ) ∈ V)
    h ?_ ?_ ?_
  · intro μ B hB
    obtain ⟨k, hk⟩ := flagPower X μ B hB
    exact flagPrimary X D μ B k hk
  · rw [Subalgebra.coe_zero, mul_zero]
    exact V.zero_mem
  · intro B C hB hC
    rw [Subalgebra.coe_add, mul_add]
    exact V.add_mem hB hC

/-- The first coordinate costs the dimension of its conjugacy orbit
plus at most the degree of the characteristic polynomial. -/
theorem flag_dX_bound (X : Mⱼ) :
    Module.finrank K (LinearMap.range (flagDX X)) +
      Module.finrank K (jointCentralizer K X X) ≤ n ^ 2 + n := by
  have h₁ := (Submodule.finrank_mono (flagRange X)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h₂ := flagAdjoinBound X
  have h₃ := (flagComm X).finrank_range_add_finrank_ker
  rw [flagComm_ker, Module.finrank_matrix, Module.finrank_self, mul_one,
    Fintype.card_fin, ← pow_two] at h₃
  omega

end CT
end

#print axioms CT.flag_dX_bound
