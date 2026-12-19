import Mathlib

namespace CT

noncomputable section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

variable (A B : V →ₗ[K] W)

/-- Initial vectors of terminating chains, with no equation imposed at degree zero. -/
private def chainStarts : Submodule K V where
  carrier := {x | ∃ u : ℕ → V, u 0 = x ∧ (∀ i, A (u (i + 1)) = B (u i)) ∧
    ∃ N, ∀ i ≥ N, u i = 0}
  zero_mem' := ⟨fun _ => 0, rfl, fun _ => by simp, 0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨u, hu, hstep, m, hm⟩ ⟨v, hv, hstep', n, hn⟩
    refine ⟨fun i => u i + v i, by simp only [hu, hv], ?_, max m n, ?_⟩
    · intro i
      simp only [map_add, hstep, hstep']
    · intro i hi
      simp only [hm i ((le_max_left m n).trans hi), hn i ((le_max_right m n).trans hi), add_zero]
  smul_mem' := by
    rintro c x ⟨u, hu, hstep, m, hm⟩
    refine ⟨fun i => c • u i, by simp only [hu], ?_, m, ?_⟩
    · intro i
      simp only [map_smul, hstep]
    · intro i hi
      simp only [hm i hi, smul_zero]

/-- Constant coefficients of polynomial null vectors of the pencil A − tB. -/
def centers : Submodule K V := chainStarts A B ⊓ LinearMap.ker A

theorem mem_centers {x : V} :
    x ∈ centers A B ↔ A x = 0 ∧ ∃ u : ℕ → V, u 0 = x ∧
      (∀ i, A (u (i + 1)) = B (u i)) ∧ ∃ N, ∀ i ≥ N, u i = 0 := by
  rw [centers, Submodule.mem_inf, LinearMap.mem_ker]
  exact and_comm

/-- Delete the first coefficient or prepend one to obtain the fixed point identity. -/
private theorem chainStarts_comap :
    ((chainStarts A B).map A).comap B = chainStarts A B := by
  ext x
  rw [Submodule.mem_comap, Submodule.mem_map]
  constructor
  · rintro ⟨y, ⟨u, hu, hstep, n, hn⟩, hy⟩
    refine ⟨fun i => Nat.casesOn (motive := fun _ => V) i x u, rfl, ?_, n + 1, ?_⟩
    · rintro (_ | i)
      · exact (congrArg A hu).trans hy
      · exact hstep i
    · rintro (_ | i) hi
      · omega
      · exact hn i (Nat.le_of_succ_le_succ hi)
  · rintro ⟨u, hu, hstep, n, hn⟩
    refine ⟨u 1, ⟨fun i => u (i + 1), rfl, fun i => hstep (i + 1), n, ?_⟩, ?_⟩
    · exact fun i hi => hn (i + 1) (hi.trans (Nat.le_succ i))
    · exact (hstep 0).trans (congrArg B hu)

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- The space of constant coefficients has dimension at least dim V − dim W. -/
theorem centers_bound :
    Module.finrank K V ≤ Module.finrank K (centers A B) + Module.finrank K W := by
  let E := chainStarts A B
  let F := (E.map A).mkQ.comp B
  have hker : LinearMap.ker F = E := by
    dsimp only [F]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact chainStarts_comap A B
  have hF := F.finrank_range_add_finrank_ker
  rw [hker] at hF
  have hA := (A.domRestrict E).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq E, Submodule.map_comap_subtype] at hA
  have hW := (E.map A).finrank_quotient_add_finrank
  have hr := (LinearMap.range F).finrank_le
  change Module.finrank K V ≤ Module.finrank K (E ⊓ LinearMap.ker A : Submodule K V) +
    Module.finrank K W
  omega

end

end CT
