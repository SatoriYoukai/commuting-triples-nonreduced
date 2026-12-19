import FlagBlocks

/-!
# A rationally recoverable family of commuting triples

Split the middle space into two equal halves.  On the open set where
the first two column blocks concatenate to an invertible matrix T,
the commutation equations can be solved without a dimension theorem.
-/

namespace CT
noncomputable section

open Matrix

variable {a K : Type} [Fintype a] [DecidableEq a] [Field K]

private theorem flag_split_mul (T : Matrix (a ⊕ a) (a ⊕ a) K)
    (hT : IsUnit T.det) (P Q : Matrix a a K) :
    fromCols P Q * T⁻¹ * T.toCols₁ = P ∧
    fromCols P Q * T⁻¹ * T.toCols₂ = Q := by
  apply (fromCols_ext_iff _ _ _ _).mp
  rw [← mul_fromCols, fromCols_toCols, nonsing_inv_mul_cancel_right T _ hT]

/-- Independently chosen coordinates for the commuting family of size
four times the cardinality of a, with rational recovery of every coordinate. -/
theorem flag_params [Nonempty a] [Algebra ℂ K]
    (T : Matrix (a ⊕ a) (a ⊕ a) K) (U V P Q R : Matrix a a K)
    (C : Fin 3 → Matrix a a K) (L : Matrix a (a ⊕ a) K) (M : Matrix a a K)
    (J : Matrix (a ⊕ a) a K) (lam : Fin 3 → K)
    (hT : IsUnit T.det) (hP : IsUnit P.det) :
    ∃ X : Fin 3 → Matrix (a ⊕ ((a ⊕ a) ⊕ a)) (a ⊕ ((a ⊕ a) ⊕ a)) K,
      (∀ i j, X i * X j = X j * X i) ∧
      ∀ S : IntermediateField ℂ K, (∀ i r c, X i r c ∈ S) →
        (∀ r c, T r c ∈ S) ∧ (∀ r c, U r c ∈ S) ∧ (∀ r c, V r c ∈ S) ∧
        (∀ r c, P r c ∈ S) ∧ (∀ r c, Q r c ∈ S) ∧ (∀ r c, R r c ∈ S) ∧
        (∀ i r c, C i r c ∈ S) ∧ (∀ r c, L r c ∈ S) ∧ (∀ r c, M r c ∈ S) ∧
        (∀ r c, J r c ∈ S) ∧ ∀ i, lam i ∈ S := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let A₃ := T * fromRows U V
  let B₁ := fromCols P Q * T⁻¹
  let B₂ := fromCols Q R * T⁻¹
  let B₃ := fromCols (B₁ * A₃) (B₂ * A₃) * T⁻¹
  let D : FlagData a K :=
    { A := ![T.toCols₁, T.toCols₂, A₃]
      B := ![B₁, B₂, B₃]
      C := C
      L := L
      M := M
      J := J
      lam := lam }
  have ht : fromCols (D.A 0) (D.A 1) = T := fromCols_toCols T
  have h₁ : D.B 0 * D.A 0 = P ∧ D.B 0 * D.A 1 = Q := flag_split_mul T hT P Q
  have h₂ : D.B 1 * D.A 0 = Q ∧ D.B 1 * D.A 1 = R := flag_split_mul T hT Q R
  have h₃ : D.B 2 * D.A 0 = D.B 0 * D.A 2 ∧ D.B 2 * D.A 1 = D.B 1 * D.A 2 :=
    flag_split_mul T hT (B₁ * A₃) (B₂ * A₃)
  have hcomm : ∀ i j, D.B i * D.A j = D.B j * D.A i := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact h₁.2.trans h₂.1.symm
    · exact h₃.1.symm
    · exact h₂.1.trans h₁.2.symm
    · rfl
    · exact h₃.2.symm
    · exact h₃.1
    · exact h₃.2
    · rfl
  refine ⟨D.triple, D.commute hcomm, ?_⟩
  intro S h
  obtain ⟨hA, hB, hC, hL, hM, hJ, hlam⟩ :=
    D.recover S (by rw [h₁.1]; exact hP) (by rw [ht]; exact hT) h
  have hTm : ∀ r c, T r c ∈ S := by
    intro r c
    cases c with
    | inl i => exact hA 0 r i
    | inr i => exact hA 1 r i
  have huv : ∀ r c, fromRows U V r c ∈ S := by
    have hv := FlagData.mem_mul S (FlagData.mem_inv S hTm) (hA 2)
    have he : T⁻¹ * D.A 2 = fromRows U V := nonsing_inv_mul_cancel_left T _ hT
    rw [he] at hv
    exact hv
  refine ⟨hTm, fun r c => huv (.inl r) c, fun r c => huv (.inr r) c,
    ?_, ?_, ?_, hC, hL, hM, hJ, hlam⟩
  · rw [← h₁.1]
    exact FlagData.mem_mul S (hB 0) (hA 0)
  · rw [← h₁.2]
    exact FlagData.mem_mul S (hB 0) (hA 1)
  · rw [← h₂.2]
    exact FlagData.mem_mul S (hB 1) (hA 1)

end
end CT
