import Mathlib

/-! Three-step flags. Rational recovery on the open chart of size 4a. -/
namespace CT
noncomputable section

open Matrix

structure FlagData (a K : Type) [Field K] where
  A : Fin 3 → Matrix (a ⊕ a) a K
  B : Fin 3 → Matrix a (a ⊕ a) K
  C : Fin 3 → Matrix a a K
  L : Matrix a (a ⊕ a) K
  M : Matrix a a K
  J : Matrix (a ⊕ a) a K
  lam : Fin 3 → K

namespace FlagData

variable {K a m n p : Type} [Field K]

section FieldOfDefinition
variable [Algebra ℂ K] (S : IntermediateField ℂ K)

theorem mem_mul [Fintype n] {X : Matrix m n K} {Y : Matrix n p K}
    (hX : ∀ r c, X r c ∈ S) (hY : ∀ r c, Y r c ∈ S) :
    ∀ r c, (X * Y) r c ∈ S := by
  intro r c
  rw [Matrix.mul_apply]
  exact S.sum_mem fun k _ => S.mul_mem (hX r k) (hY k c)

theorem mem_inv [Fintype n] [DecidableEq n] {X : Matrix n n K}
    (hX : ∀ r c, X r c ∈ S) : ∀ r c, X⁻¹ r c ∈ S := by
  let Y : Matrix n n S := Matrix.of fun i j => ⟨X i j, hX i j⟩
  have he : S.val.mapMatrix Y = X := rfl
  have hd : X.det ∈ S := by
    rw [← he, ← AlgHom.map_det]
    exact Y.det.property
  have ha (r c : n) : X.adjugate r c ∈ S := by
    rw [← he, ← AlgHom.map_adjugate]
    exact (Y.adjugate r c).property
  intro r c
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact S.mul_mem (S.inv_mem hd) (ha r c)

private theorem mem_cancel [Fintype n] [DecidableEq n] {X : Matrix m n K} {Y : Matrix n n K}
    (hY : ∀ r c, Y r c ∈ S) (hy : IsUnit Y.det)
    (hXY : ∀ r c, (X * Y) r c ∈ S) : ∀ r c, X r c ∈ S := by
  have h := mem_mul S hXY (mem_inv S hY)
  rw [Matrix.mul_nonsing_inv_cancel_right Y X hy] at h
  exact h

private theorem mem_sub {X Y : Matrix m n K}
    (hX : ∀ r c, X r c ∈ S) (hY : ∀ r c, Y r c ∈ S) :
    ∀ r c, (X - Y) r c ∈ S := fun r c => S.sub_mem (hX r c) (hY r c)

private theorem mem_one [DecidableEq n] (r c : n) : (1 : Matrix n n K) r c ∈ S := by
  rw [Matrix.one_apply]
  split
  · exact S.one_mem
  · exact S.zero_mem

private theorem mem_cols {X Y : Matrix m n K}
    (hX : ∀ r c, X r c ∈ S) (hY : ∀ r c, Y r c ∈ S) :
    ∀ r c, fromCols X Y r c ∈ S := by
  intro r c
  cases c with
  | inl j => exact hX r j
  | inr j => exact hY r j

end FieldOfDefinition

abbrev Idx (a : Type) := a ⊕ ((a ⊕ a) ⊕ a)

private def lower (A : Matrix (a ⊕ a) a K) (B : Matrix a (a ⊕ a) K) (C : Matrix a a K) :
    Matrix (Idx a) (Idx a) K :=
  fromBlocks 0 0 (fromRows A C) (fromBlocks 0 0 B 0)

variable [Fintype a] [DecidableEq a] (D : FlagData a K)

private def G : Matrix (Idx a) (Idx a) K :=
  fromBlocks 1 (fromCols D.L D.M) 0 (fromBlocks 1 D.J 0 1)

private def H : Matrix (Idx a) (Idx a) K :=
  fromBlocks 1 (fromCols (-D.L) (D.L * D.J - D.M)) 0 (fromBlocks 1 (-D.J) 0 1)

private theorem HG : D.H * D.G = 1 := by
  have h : fromCols D.L D.M +
      fromCols (-D.L) (-(D.L * D.J) + (D.L * D.J - D.M)) = 0 := by
    ext r c
    cases c <;> simp only [Matrix.add_apply, fromCols_apply_inl, fromCols_apply_inr,
      Matrix.neg_apply, Matrix.sub_apply, Matrix.zero_apply] <;> abel
  unfold H G
  rw [fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, h, fromBlocks_multiply, fromCols_mul_fromBlocks, Matrix.neg_mul,
    add_neg_cancel, fromBlocks_one]

private def q (A : Matrix (a ⊕ a) a K) (B : Matrix a (a ⊕ a) K) (C : Matrix a a K) :
    Matrix (Idx a) (Idx a) K :=
  D.G * lower A B C * D.H

private theorem q_mul (A A' : Matrix (a ⊕ a) a K) (B B' : Matrix a (a ⊕ a) K)
    (C C' : Matrix a a K) :
    D.q A B C * D.q A' B' C' = D.q 0 0 (B * A') := by
  have hl : lower A B C * lower A' B' C' = lower 0 0 (B * A') := by
    simp only [lower, fromBlocks_multiply, fromBlocks_mul_fromRows, Matrix.zero_mul,
      Matrix.mul_zero, zero_add, add_zero, fromBlocks_zero]
  unfold q
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ D.H, ← Matrix.mul_assoc D.H,
    D.HG, Matrix.one_mul, Matrix.mul_assoc D.G, hl]

/-- The commuting triple before reindexing to a single finite ordinal. -/
def triple (i : Fin 3) : Matrix (Idx a) (Idx a) K :=
  D.lam i • (1 : Matrix (Idx a) (Idx a) K) + D.q (D.A i) (D.B i) (D.C i)

theorem commute (h : ∀ i j, D.B i * D.A j = D.B j * D.A i) (i j : Fin 3) :
    D.triple i * D.triple j = D.triple j * D.triple i := by
  have hs (s : K) (X : Matrix (Idx a) (Idx a) K) : Commute (s • (1 : Matrix (Idx a) (Idx a) K)) X := by
    show (s • (1 : Matrix (Idx a) (Idx a) K)) * X = X * (s • (1 : Matrix (Idx a) (Idx a) K))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  change Commute (D.triple i) (D.triple j)
  unfold triple
  refine Commute.add_left (hs _ _) (Commute.add_right (hs _ _).symm ?_)
  change D.q (D.A i) (D.B i) (D.C i) * D.q (D.A j) (D.B j) (D.C j) =
    D.q (D.A j) (D.B j) (D.C j) * D.q (D.A i) (D.B i) (D.C i)
  rw [q_mul, q_mul, h i j]


private theorem tr_triple (i : Fin 3) :
    (D.triple i).trace = D.lam i * (Fintype.card (Idx a) : K) := by
  have h : (lower (D.A i) (D.B i) (D.C i)).trace = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun r _ => ?_
    rcases r with r | r | r <;> rfl
  rw [triple, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, q,
    Matrix.trace_mul_cycle, D.HG, Matrix.one_mul, h, add_zero]

variable [Algebra ℂ K]

/-- Read the first block column without having to compute a basis of the image. -/
private theorem first_column (S : IntermediateField ℂ K)
    (A : Matrix (a ⊕ a) a K) (B : Matrix a (a ⊕ a) K) (C : Matrix a a K)
    (h : ∀ r c, D.q A B C r c ∈ S) :
    (∀ r c, (D.L * A + D.M * C) r c ∈ S) ∧
    (∀ r c, (A + D.J * C) r c ∈ S) ∧ (∀ r c, C r c ∈ S) := by
  simp only [q, G, H, lower, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, zero_add, add_zero, fromCols_mul_fromRows,
    fromBlocks_mul_fromRows] at h
  exact ⟨fun r c => h (.inl r) (.inl c),
    fun r c => h (.inr (.inl r)) (.inl c), fun r c => h (.inr (.inr r)) (.inl c)⟩

omit [Fintype a] in
private theorem mem_G (S : IntermediateField ℂ K)
    (hl : ∀ r c, D.L r c ∈ S) (hm : ∀ r c, D.M r c ∈ S)
    (hj : ∀ r c, D.J r c ∈ S) : ∀ r c, D.G r c ∈ S := by
  intro r c
  rcases r with r | r | r <;> rcases c with c | c | c
  · exact mem_one S r c
  · exact hl r c
  · exact hm r c
  · exact S.zero_mem
  · exact mem_one S r c
  · exact hj r c
  · exact S.zero_mem
  · exact S.zero_mem
  · exact mem_one S r c

private theorem mem_lam [Nonempty a] (S : IntermediateField ℂ K)
    (h : ∀ i r c, D.triple i r c ∈ S) (i : Fin 3) : D.lam i ∈ S := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hn : (Fintype.card (Idx a) : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht : (D.triple i).trace ∈ S := by
    rw [Matrix.trace]
    exact S.sum_mem fun r _ => h i r r
  rw [D.tr_triple] at ht
  have hs := S.mul_mem ht (S.inv_mem (S.natCast_mem (Fintype.card (Idx a))))
  rw [mul_inv_cancel_right₀ hn] at hs
  exact hs

/-- Any field of definition of the triple contains all its flag parameters. -/
theorem recover [Nonempty a] (S : IntermediateField ℂ K)
    (hP : IsUnit (D.B 0 * D.A 0).det)
    (hT : IsUnit (fromCols (D.A 0) (D.A 1)).det)
    (h : ∀ i r c, D.triple i r c ∈ S) :
    (∀ i r c, D.A i r c ∈ S) ∧ (∀ i r c, D.B i r c ∈ S) ∧
    (∀ i r c, D.C i r c ∈ S) ∧ (∀ r c, D.L r c ∈ S) ∧
    (∀ r c, D.M r c ∈ S) ∧ (∀ r c, D.J r c ∈ S) ∧ ∀ i, D.lam i ∈ S := by
  have hl := D.mem_lam S h
  have hq (i : Fin 3) : ∀ r c, D.q (D.A i) (D.B i) (D.C i) r c ∈ S := by
    have hs : ∀ r c, (D.lam i • (1 : Matrix (Idx a) (Idx a) K)) r c ∈ S := by
      intro r c
      rw [Matrix.smul_apply, smul_eq_mul]
      exact S.mul_mem (hl i) (mem_one S r c)
    have hm := mem_sub S (h i) hs
    rw [triple, add_sub_cancel_left] at hm
    exact hm
  -- The first block column of the square is (MP, JP, P).
  have hsq := mem_mul S (hq 0) (hq 0)
  rw [q_mul] at hsq
  obtain ⟨hMP, hJP, hPm⟩ := D.first_column S _ _ _ hsq
  rw [Matrix.mul_zero, zero_add] at hMP
  rw [zero_add] at hJP
  have hM := mem_cancel S hPm hP hMP
  have hJ := mem_cancel S hPm hP hJP
  -- Subtracting the contribution of C leaves LA and A.
  have hf (i : Fin 3) := D.first_column S _ _ _ (hq i)
  have hC (i : Fin 3) := (hf i).2.2
  have hA (i : Fin 3) : ∀ r c, D.A i r c ∈ S := by
    have ha := mem_sub S (hf i).2.1 (mem_mul S hJ (hC i))
    rw [add_sub_cancel_right] at ha
    exact ha
  have hLA (i : Fin 3) : ∀ r c, (D.L * D.A i) r c ∈ S := by
    have ha := mem_sub S (hf i).1 (mem_mul S hM (hC i))
    rw [add_sub_cancel_right] at ha
    exact ha
  have hL : ∀ r c, D.L r c ∈ S := by
    apply mem_cancel S (mem_cols S (hA 0) (hA 1)) hT
    rw [mul_fromCols]
    exact mem_cols S (hLA 0) (hLA 1)
  -- The recovered change of basis gives back the remaining blocks.
  refine ⟨hA, ?_, hC, hL, hM, hJ, hl⟩
  intro i r c
  have hG := D.mem_G S hL hM hJ
  have hH := mem_inv S hG
  rw [Matrix.inv_eq_left_inv D.HG] at hH
  have hd := mem_mul S (mem_mul S hH (hq i)) hG
  rw [q, ← Matrix.mul_assoc D.H, ← Matrix.mul_assoc D.H, D.HG, Matrix.one_mul,
    Matrix.mul_assoc, D.HG, Matrix.mul_one] at hd
  exact hd (.inr (.inr r)) (.inr (.inl c))

end FlagData
end
end CT

#print axioms CT.FlagData.commute
#print axioms CT.FlagData.recover
