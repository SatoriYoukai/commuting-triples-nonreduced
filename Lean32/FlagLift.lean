import Mathlib

/-!
# Independent coordinates of a rationally parametrized family

Rational recovery of independent parameters from a family of entries places
the parameters in the algebraic matroid closure of those entries.
-/

namespace CT

open scoped IntermediateField.algebraAdjoinAdjoin

/-- If every intermediate field containing the entries `y` contains the
independent parameters `x`, then one can select as many independent entries. -/
theorem flag_extract {K ι : Type} [Field K] [Algebra ℂ K] [Fintype ι] {m : ℕ}
    (y : ι → K) (x : Fin m → K) (hx : AlgebraicIndependent ℂ x)
    (h : ∀ (S : IntermediateField ℂ K), (∀ i, y i ∈ S) → ∀ i, x i ∈ S) :
    ∃ f : Fin m → ι, AlgebraicIndependent ℂ (y ∘ f) := by
  have hmem := h (IntermediateField.adjoin ℂ (Set.range y))
    (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
  have hcl : Set.range x ⊆ (AlgebraicIndependent.matroid ℂ K).closure (Set.range y) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    change IsAlgebraic (Algebra.adjoin ℂ (Set.range y)) (x i)
    have ha : IsAlgebraic (Algebra.adjoin ℂ (Set.range y))
        (⟨x i, hmem i⟩ : IntermediateField.adjoin ℂ (Set.range y)) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact IsAlgebraic.algebraMap (A := K) ha
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℂ K).exists_isBasis (Set.range y)
    (by rw [AlgebraicIndependent.matroid_e]; exact Set.subset_univ _)
  have hI : (AlgebraicIndependent.matroid ℂ K).Indep (Set.range x) :=
    AlgebraicIndependent.matroid_indep_iff.mpr hx.to_subtype_range
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp
    (hI.cardinalMk_le_isBasis hB.isBasis_closure_right hcl)
  let g : Fin m → B := fun i => e ⟨x i, Set.mem_range_self i⟩
  have hg : Function.Injective g := by
    intro i j hij
    exact hx.injective (congrArg Subtype.val (e.injective hij))
  have hb : AlgebraicIndependent ℂ ((↑) : B → K) :=
    AlgebraicIndependent.matroid_indep_iff.mp hB.indep
  have he : ∀ i, ∃ j, y j = (g i : K) := fun i => hB.subset (g i).property
  choose f hf using he
  refine ⟨f, ?_⟩
  rw [show y ∘ f = ((↑) : B → K) ∘ g from funext hf]
  exact hb.comp g hg

end CT

#print axioms CT.flag_extract
