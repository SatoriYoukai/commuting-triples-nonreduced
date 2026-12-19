import FlagParams
import Radical

/-!
# A generic commuting triple with 1091 independent parameters

The parameter field is a fraction field of a multivariate polynomial ring.
Specialization of each of the two square matrices to the identity proves
that its generic determinant is nonzero.
-/

namespace CT
noncomputable section

private abbrev FlagA := Fin 8
private abbrev FlagB := FlagA ⊕ FlagA
private abbrev FlagRows := FlagA ⊕ (FlagB ⊕ FlagA)

/-- Parameter blocks for T, (U,V,P,Q,R), C, L, M, J and the translations. -/
private abbrev FlagParameter :=
  (FlagB × FlagB) ⊕
  ((Fin 5 × FlagA × FlagA) ⊕
  ((Fin 3 × FlagA × FlagA) ⊕
  ((FlagA × FlagB) ⊕ ((FlagA × FlagA) ⊕ ((FlagB × FlagA) ⊕ Fin 3)))))

private abbrev FlagField := FractionRing (MvPolynomial FlagParameter ℂ)

private def flagVariable {ι : Type} (i : ι) : FractionRing (MvPolynomial ι ℂ) :=
  algebraMap (MvPolynomial ι ℂ) _ (MvPolynomial.X i)

private theorem flagVariable_independent :
    AlgebraicIndependent ℂ (flagVariable (ι := FlagParameter)) := by
  let f := IsScalarTower.toAlgHom ℂ (MvPolynomial FlagParameter ℂ) FlagField
  exact (MvPolynomial.algebraicIndependent_X FlagParameter ℂ).map' (f := f)
    (IsFractionRing.injective (MvPolynomial FlagParameter ℂ) FlagField)

private theorem flagVariable_det_isUnit {ι n : Type} [Fintype n] [DecidableEq n]
    (key : n → n → ι) (v : ι → ℂ)
    (hv : ∀ i j, v (key i j) = (1 : Matrix n n ℂ) i j) :
    IsUnit (Matrix.det (fun i j => flagVariable (key i j) :
      Matrix n n (FractionRing (MvPolynomial ι ℂ)))) := by
  let A : Matrix n n (MvPolynomial ι ℂ) := fun i j => MvPolynomial.X (key i j)
  let ev := MvPolynomial.eval v
  have hA : ev.mapMatrix A = 1 := by
    ext i j
    change MvPolynomial.eval v (MvPolynomial.X (key i j)) = (1 : Matrix n n ℂ) i j
    rw [MvPolynomial.eval_X, hv]
  have hdet : ev A.det = 1 := by
    rw [RingHom.map_det, hA, Matrix.det_one]
  have hne : A.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hdet
    exact zero_ne_one hdet
  let f := algebraMap (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ))
  change IsUnit (f.mapMatrix A).det
  rw [← RingHom.map_det, isUnit_iff_ne_zero]
  intro h
  apply hne
  apply IsFractionRing.injective (MvPolynomial ι ℂ) (FractionRing (MvPolynomial ι ℂ))
  rwa [map_zero]

set_option maxHeartbeats 2000000 in
/-- The entries of a commuting triple of size 32 generate a field containing
1091 elements algebraically independent over the complex numbers. -/
theorem flag_family :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K)
      (X : TripleMat 32 K) (x : Fin 1091 → K),
      tripleIdeal 32 ≤ RingHom.ker (tripleEval X) ∧
      AlgebraicIndependent ℂ x ∧
      ∀ S : IntermediateField ℂ K, (∀ s i j, X s i j ∈ S) → ∀ i, x i ∈ S := by
  let T : Matrix FlagB FlagB FlagField := fun i j => flagVariable (.inl (i, j))
  let square (s : Fin 5) : Matrix FlagA FlagA FlagField :=
    fun i j => flagVariable (.inr (.inl (s, i, j)))
  let C (s : Fin 3) : Matrix FlagA FlagA FlagField :=
    fun i j => flagVariable (.inr (.inr (.inl (s, i, j))))
  let L : Matrix FlagA FlagB FlagField :=
    fun i j => flagVariable (.inr (.inr (.inr (.inl (i, j)))))
  let M : Matrix FlagA FlagA FlagField :=
    fun i j => flagVariable (.inr (.inr (.inr (.inr (.inl (i, j))))))
  let J : Matrix FlagB FlagA FlagField :=
    fun i j => flagVariable (.inr (.inr (.inr (.inr (.inr (.inl (i, j)))))))
  let lam : Fin 3 → FlagField :=
    fun s => flagVariable (.inr (.inr (.inr (.inr (.inr (.inr s))))))
  have hT : IsUnit T.det := by
    let v : FlagParameter → ℂ
      | .inl (i, j) => (1 : Matrix FlagB FlagB ℂ) i j
      | .inr _ => 0
    exact flagVariable_det_isUnit (ι := FlagParameter) (n := FlagB)
      (fun i j => .inl (i, j)) v (fun _ _ => rfl)
  have hP : IsUnit (square 2).det := by
    let v : FlagParameter → ℂ
      | .inr (.inl (s, i, j)) => if s = 2 then (1 : Matrix FlagA FlagA ℂ) i j else 0
      | _ => 0
    exact flagVariable_det_isUnit (ι := FlagParameter) (n := FlagA)
      (fun i j => .inr (.inl (2, i, j))) v
      (by intro i j; simp [v])
  obtain ⟨X, hcomm, hrecover⟩ :=
    flag_params (a := FlagA) (K := FlagField)
      T (square 0) (square 1) (square 2) (square 3) (square 4) C L M J lam hT hP
  let e : FlagRows ≃ Fin 32 := Fintype.equivFinOfCardEq
    (by norm_num [FlagRows, FlagB, FlagA, Fintype.card_sum])
  let reindex := Matrix.reindexAlgEquiv FlagField FlagField e
  let Y : TripleMat 32 FlagField := fun s => reindex (X s)
  let q : FlagParameter ≃ Fin 1091 := Fintype.equivFinOfCardEq
    (by norm_num [FlagParameter, FlagB, FlagA, Fintype.card_sum, Fintype.card_prod])
  refine ⟨FlagField, inferInstance, inferInstance, Y, flagVariable ∘ q.symm, ?_,
    flagVariable_independent.comp _ q.symm.injective, ?_⟩
  · apply (tripleIdeal_le_ker_iff Y).mpr
    intro s
    simpa only [Y, map_mul] using congrArg reindex (hcomm s (s + 1))
  · intro S hS i
    have hX : ∀ s r c, X s r c ∈ S := by
      intro s r c
      simpa only [Y, reindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply] using hS s (e r) (e c)
    obtain ⟨hTm, hU, hV, hPm, hQ, hR, hC, hL, hM, hJ, hlam⟩ := hrecover S hX
    change flagVariable (q.symm i) ∈ S
    rcases q.symm i with ⟨r, c⟩ | ⟨s, r, c⟩ | ⟨s, r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | s
    · exact hTm r c
    · fin_cases s
      · exact hU r c
      · exact hV r c
      · exact hPm r c
      · exact hQ r c
      · exact hR r c
    · exact hC s r c
    · exact hL r c
    · exact hM r c
    · exact hJ r c
    · exact hlam s

end
end CT

#print axioms CT.flag_family
