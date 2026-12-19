import FlagMaps
import BlockTest

/-!
# Upper bound for simultaneous derivatives of a commuting triple

Filter the image by vanishing of the first one and then the first two
coordinates. This keeps rank-nullity entirely in finite-dimensional spaces,
even when the derivation module is infinite-dimensional.
-/

noncomputable section
namespace CT

open Module

private theorem flag_projection_bound {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (S : Submodule K V) (f : V →ₗ[K] W) (U : Submodule K W)
    (h : ∀ v ∈ S, f v ∈ U) :
    finrank K S ≤ finrank K U + finrank K (S ⊓ LinearMap.ker f : Submodule K V) := by
  have hr := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype] at hr
  have hmap : S.map f ≤ U := by
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  exact hr.ge.trans (Nat.add_le_add_right (Submodule.finrank_mono hmap) _)

private theorem flag_derivative_commutes {K : Type} [Field K] [Algebra ℂ K] {n : ℕ}
    (D : Derivation ℂ K K) {X Y : Matrix (Fin n) (Fin n) K}
    (h : Y * X = X * Y) (hx : X.map D = 0) :
    Y.map D * X = X * Y.map D := by
  have he : (Y * X).map D = (X * Y).map D := congrArg (fun A : Matrix (Fin n) (Fin n) K => A.map D) h
  rwa [block_map_mul, block_map_mul, hx, mul_zero, zero_mul, zero_add, add_zero] at he

set_option maxHeartbeats 500000 in
/-- A bound on first-coordinate derivatives and a bound on the joint
centralizer of the first two matrices control the full derivative image. -/
theorem flag_dT_bound {K : Type} [Field K] [Algebra ℂ K] [CharZero K] [IsAlgClosed K]
    {n : ℕ} (T : TripleMat n K)
    (hc : ∀ s : Fin 3, T s * T (s + 1) = T (s + 1) * T s)
    (hx : finrank K (LinearMap.range (flagDX (T 0))) +
      finrank K (jointCentralizer K (T 0) (T 0)) ≤ n ^ 2 + n)
    (hxy : finrank K (jointCentralizer K (T 0) (T 1)) ≤ n) :
    finrank K (LinearMap.range (flagDT T)) ≤ n ^ 2 + 2 * n := by
  let p (s : Fin 3) : TripleMat n K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun V => V s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S := LinearMap.range (flagDT T)
  let U := S ⊓ LinearMap.ker (p 0)
  let W := U ⊓ LinearMap.ker (p 1)
  have h₀ : finrank K S ≤ finrank K (LinearMap.range (flagDX (T 0))) + finrank K U := by
    apply flag_projection_bound S (p 0)
    rintro _ ⟨D, rfl⟩
    exact ⟨D, rfl⟩
  have h₁ : finrank K U ≤ finrank K (jointCentralizer K (T 0) (T 0)) + finrank K W := by
    apply flag_projection_bound U (p 1)
    rintro _ ⟨⟨D, rfl⟩, hd⟩
    change (T 0).map D = 0 at hd
    have hy := flag_derivative_commutes D (X := T 0) (Y := T 1) (hc 0).symm hd
    exact ⟨hy, hy⟩
  have h₂ := flag_projection_bound W (p 2) (jointCentralizer K (T 0) (T 1)) (by
    rintro _ ⟨⟨⟨D, rfl⟩, hd⟩, he⟩
    change (T 0).map D = 0 at hd
    change (T 1).map D = 0 at he
    exact ⟨flag_derivative_commutes D (X := T 0) (Y := T 2) (hc 2) hd,
      flag_derivative_commutes D (X := T 1) (Y := T 2) (hc 1).symm he⟩)
  have hbot : W ⊓ LinearMap.ker (p 2) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro V ⟨⟨⟨_, hv₀⟩, hv₁⟩, hv₂⟩
    rw [Submodule.mem_bot]
    funext s
    fin_cases s
    · exact hv₀
    · exact hv₁
    · exact hv₂
  rw [hbot, finrank_bot] at h₂
  change finrank K S ≤ n ^ 2 + 2 * n
  omega

end CT
end
