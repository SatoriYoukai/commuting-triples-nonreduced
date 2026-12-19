import SpectralData

namespace CT

noncomputable section

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Retain only the nonzero summands and index them by a finite ordinal. -/
private theorem spectral_index [FiniteDimensional K V] [IsAlgClosed K] (f : End K V) :
    ∃ (d : ℕ) (μ : Fin d → K), Function.Injective μ ∧
      (∀ i, f.maxGenEigenspace (μ i) ≠ ⊥) ∧
      DirectSum.IsInternal (fun i => f.maxGenEigenspace (μ i)) := by
  classical
  let s := {a : K | f.maxGenEigenspace a ≠ ⊥}
  have hs : s.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  let _ : Fintype s := hs.fintype
  let e := (Fintype.equivFin s).symm
  let μ : Fin (Fintype.card s) → K := fun i => (e i).val
  have hi : Function.Injective μ := Subtype.val_injective.comp e.injective
  refine ⟨_, μ, hi, fun i => (e i).property, ?_⟩
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (f.independent_maxGenEigenspace.comp hi) ?_
  have hall : DirectSum.IsInternal f.maxGenEigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top
  have hsub : DirectSum.IsInternal (fun a : s => f.maxGenEigenspace a.val) :=
    DirectSum.isInternal_ne_bot_iff.mpr hall
  exact (e.surjective.iSup_comp (fun a : s => f.maxGenEigenspace a.val)).trans
    hsub.submodule_iSup_eq_top

variable {d : ℕ} {U : Fin d → Submodule K V}

private theorem spectral_ext (h : DirectSum.IsInternal U) {F G : End K V}
    (he : ∀ i, ∀ x ∈ U i, F x = G x) : F = G := by
  have hk : iSup U ≤ LinearMap.ker (F - G) := by
    refine iSup_le fun i x hx => LinearMap.mem_ker.mpr ?_
    exact sub_eq_zero.mpr (he i x hx)
  rw [h.submodule_iSup_eq_top] at hk
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hk))

/-- Projections are characterized by their action on each direct summand. -/
private theorem spectral_projections (h : DirectSum.IsInternal U) :
    ∃ Q : (i : Fin d) → V →ₗ[K] U i,
      (∀ i, (Q i).comp (U i).subtype = LinearMap.id) ∧
      (∑ i, (U i).subtype.comp (Q i)) = LinearMap.id ∧
      ∀ (i : Fin d) (g : End K V), (∀ j, Set.MapsTo g (U j) (U j)) →
        g.comp ((U i).subtype.comp (Q i)) = ((U i).subtype.comp (Q i)).comp g := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap U) h
  let Q := fun i => (DirectSum.component K (Fin d) (fun j => ↥(U j)) i).comp e.symm.toLinearMap
  have same (i : Fin d) (x : V) (hx : x ∈ U i) : Q i x = ⟨x, hx⟩ :=
    h.ofBijective_coeLinearMap_of_mem hx
  have other {i j : Fin d} (hij : i ≠ j) (x : V) (hx : x ∈ U i) : Q j x = 0 :=
    h.ofBijective_coeLinearMap_of_mem_ne hij hx
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i
    exact LinearMap.ext fun x => same i x x.property
  · apply spectral_ext h
    intro j x hx
    rw [LinearMap.sum_apply, Finset.sum_eq_single j]
    · rw [LinearMap.comp_apply, same j x hx]
      rfl
    · intro i _ hij
      rw [LinearMap.comp_apply, other hij.symm x hx, map_zero]
    · simp
  · intro i g hg
    apply spectral_ext h
    intro j x hx
    simp only [LinearMap.comp_apply]
    by_cases hji : j = i
    · subst j
      rw [same i x hx, same i (g x) (hg i hx)]
      rfl
    · rw [other hji x hx, other hji (g x) (hg j hx), map_zero, map_zero]

/-- Transfer nilpotence from the generalized eigenspace before choosing coordinates. -/
private theorem spectral_nil [FiniteDimensional K V] (f : End K V) (μ : K)
    (Q : V →ₗ[K] f.maxGenEigenspace μ)
    (hQ : Q.comp (f.maxGenEigenspace μ).subtype = LinearMap.id) :
    IsNilpotent ((Q.comp f).comp (f.maxGenEigenspace μ).subtype - μ • LinearMap.id) := by
  let g := f - algebraMap K (End K V) μ
  have hg : Set.MapsTo g (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ
  have heq : (Q.comp f).comp (f.maxGenEigenspace μ).subtype - μ • LinearMap.id =
      g.restrict hg := by
    apply LinearMap.ext
    intro x
    have hx : f x ∈ f.maxGenEigenspace μ :=
      Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ x.property
    have hfx : Q (f x) = ⟨f x, hx⟩ := LinearMap.congr_fun hQ ⟨f x, hx⟩
    change Q (f x) - μ • x = _
    rw [hfx]
    apply Subtype.ext
    change f x - μ • (x : V) = g x
    simp only [g, Module.algebraMap_end_eq_smul_id, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
  rw [heq]
  exact f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ hg

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Generalized eigenspace decomposition with equivariance for the full centralizer. -/
theorem spectral_exists [IsAlgClosed K] (X : Matrix (Fin n) (Fin n) K) :
    Nonempty (SpectralData X) := by
  let b := Pi.basisFun K (Fin n)
  let f : End K (Fin n → K) := Matrix.toLin b b X
  obtain ⟨d, μ, hμ, hne, h⟩ := spectral_index f
  let U := fun i => f.maxGenEigenspace (μ i)
  change DirectSum.IsInternal U at h
  let k := fun i => finrank K (U i)
  let c := fun i => Module.finBasis K (U i)
  obtain ⟨Q, hQ, hsum, hcomm⟩ := spectral_projections h
  let I := fun i => LinearMap.toMatrix (c i) b (U i).subtype
  let P := fun i => LinearMap.toMatrix b (c i) (Q i)
  have hIP (i : Fin d) : I i * P i = LinearMap.toMatrix b b ((U i).subtype.comp (Q i)) :=
    (LinearMap.toMatrix_comp b (c i) b _ _).symm
  refine ⟨⟨d, k, μ, I, P, ?_, hμ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (hne i))
  · have hd := (LinearEquiv.ofBijective (DirectSum.coeLinearMap U) h).finrank_eq
    rw [Module.finrank_directSum, Module.finrank_pi, Fintype.card_fin] at hd
    exact hd
  · simp_rw [hIP]
    rw [← map_sum, hsum, LinearMap.toMatrix_id]
  · intro i
    dsimp only [I, P]
    rw [← LinearMap.toMatrix_comp (c i) b (c i), hQ, LinearMap.toMatrix_id]
  · intro i
    have hn := (spectral_nil f (μ i) (Q i) (hQ i)).map (LinearMap.toMatrixAlgEquiv (c i))
    change IsNilpotent (LinearMap.toMatrix (c i) (c i)
      (((Q i).comp f).comp (U i).subtype - μ i • LinearMap.id)) at hn
    rw [map_sub (LinearMap.toMatrix (c i) (c i)) (((Q i).comp f).comp (U i).subtype)
      (μ i • LinearMap.id), map_smul (LinearMap.toMatrix (c i) (c i)) (μ i) LinearMap.id,
      LinearMap.toMatrix_id,
      LinearMap.toMatrix_comp (c i) b (c i), LinearMap.toMatrix_comp b b (c i)] at hn
    dsimp only [f] at hn
    rw [LinearMap.toMatrix_toLin] at hn
    exact hn
  · intro i A hA
    let g : End K (Fin n → K) := Matrix.toLin b b A
    have hfg : Commute f g := by
      change (Matrix.toLin b b X).comp (Matrix.toLin b b A) =
        (Matrix.toLin b b A).comp (Matrix.toLin b b X)
      rw [← Matrix.toLin_mul b b b, ← Matrix.toLin_mul b b b, hA]
    have hg := hcomm i g (fun j => Module.End.mapsTo_maxGenEigenspace_of_comm hfg (μ j))
    rw [hIP]
    apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_mul b b b, Matrix.toLin_mul b b b, Matrix.toLin_toMatrix]
    exact hg

end

end CT
