import Mathlib

/-!
A rank-one matrix unit supported at a nonzero entry of the last nonzero
power of Y supplies a trace test in the centralizer. The construction is
defined over the entries of Y.
-/

namespace CT

noncomputable section

variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
local notation "Mᵦ" => Matrix ι ι K

/-- The sum of Y^k U Y^(m-k) over 0 ≤ k ≤ m. -/
def blockSlice (Y U : Mᵦ) : ℕ → Mᵦ
  | 0 => U
  | m + 1 => Y * blockSlice Y U m + U * Y ^ (m + 1)

theorem blockSlice_sub (Y U : Mᵦ) (m : ℕ) :
    blockSlice Y U m * Y - Y * blockSlice Y U m = U * Y ^ (m + 1) - Y ^ (m + 1) * U := by
  induction m with
  | zero => simp [blockSlice]
  | succ m ih =>
    rw [blockSlice, add_mul, mul_add, mul_assoc Y (blockSlice Y U m) Y,
      mul_assoc U (Y ^ (m + 1)) Y, ← pow_succ, add_sub_add_comm, ← mul_sub, ih,
      mul_sub, ← mul_assoc Y (Y ^ (m + 1)) U, ← pow_succ']
    abel

theorem blockSlice_top (Y U : Mᵦ) (m : ℕ) (h : Y ^ (m + 1) = 0) :
    Y ^ m * blockSlice Y U m = Y ^ m * U * Y ^ m := by
  cases m with
  | zero => simp [blockSlice]
  | succ m =>
    rw [blockSlice, mul_add, ← mul_assoc, ← pow_succ, h, zero_mul, zero_add, mul_assoc]

private theorem blockSlice_trace (Y U W : Mᵦ) (hW : Commute W Y) (m : ℕ) :
    (W * blockSlice Y U m).trace = ((m + 1 : ℕ) : K) * (Y ^ m * W * U).trace := by
  induction m generalizing W with
  | zero => simp [blockSlice]
  | succ m ih =>
    have hWY : Y ^ m * (W * Y) = Y ^ (m + 1) * W := by
      rw [hW.eq, ← mul_assoc, pow_succ]
    have hT : (W * (U * Y ^ (m + 1))).trace = (Y ^ (m + 1) * W * U).trace := by
      rw [← mul_assoc, Matrix.trace_mul_cycle]
    rw [blockSlice, mul_add, Matrix.trace_add, ← mul_assoc W Y,
      ih (W * Y) (hW.mul_left (Commute.refl Y)), hWY, hT, Nat.cast_succ (m + 1),
      add_mul, one_mul]

variable {R : Type*} [CommRing R] [Algebra R K]

omit [DecidableEq ι] in
theorem block_map_mul (D : Derivation R K K) (A B : Mᵦ) :
    (A * B).map D = A * B.map D + A.map D * B := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem block_map_pow (D : Derivation R K K) {Y : Mᵦ}
    (hY : Y.map D = 0) (m : ℕ) : (Y ^ m).map D = 0 := by
  induction m with
  | zero =>
    rw [pow_zero]
    ext i j
    simp [Matrix.one_apply, apply_ite D]
  | succ m ih =>
    rw [pow_succ, block_map_mul, hY, ih, mul_zero, zero_mul, add_zero]

private theorem blockSlice_map (D : Derivation R K K) {Y U : Mᵦ}
    (hY : Y.map D = 0) (hU : U.map D = 0) (m : ℕ) : (blockSlice Y U m).map D = 0 := by
  induction m with
  | zero => exact hU
  | succ m ih =>
    rw [blockSlice, Matrix.map_add D (map_add D), block_map_mul, block_map_mul, ih,
      hY, hU, block_map_pow D hY]
    simp

/-- Produce both the trace test and the fact that derivations fixing Y
fix this test. Only the precise nilpotency index, strictly smaller than
the matrix size, is needed. -/
theorem endpoint_block_test (R : Type*) [CommRing R] [Algebra R K] [CharZero K]
    (Y : Mᵦ) (m : ℕ) (hm : m + 1 < Fintype.card ι)
    (hzero : Y ^ (m + 1) = 0) (hne : Y ^ m ≠ 0) :
    ∃ E : Mᵦ, E * Y = Y * E ∧ (E * E).trace = E.trace ∧
      E.trace ≠ 0 ∧ (1 : Mᵦ).trace ≠ E.trace ∧
      ∀ D : Derivation R K K, Y.map D = 0 → E.map D = 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, (Y ^ m) i j ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext fun i j => h i j)
  let U : Mᵦ := Matrix.single j i ((Y ^ m) i j)⁻¹
  let E := blockSlice Y U m
  have hU : U * Y ^ m * U = U := by
    dsimp only [U]
    rw [Matrix.single_mul_mul_single, inv_mul_cancel₀ hij, one_mul]
  have ht : (Y ^ m * U).trace = 1 := by
    dsimp only [U]
    rw [Matrix.trace_mul_comm, Matrix.trace_single_mul, smul_eq_mul, inv_mul_cancel₀ hij]
  have hEY : Commute E Y := by
    change blockSlice Y U m * Y = Y * blockSlice Y U m
    rw [← sub_eq_zero, blockSlice_sub, hzero, mul_zero, zero_mul, sub_self]
  have hEt : E.trace = ((m + 1 : ℕ) : K) := by
    have h := blockSlice_trace Y U 1 (Commute.one_left Y) m
    rw [one_mul, mul_one, ht, mul_one] at h
    exact h
  refine ⟨E, hEY, ?_, ?_, ?_, ?_⟩
  · have he : Y ^ m * E * U = Y ^ m * U := by
      rw [show Y ^ m * E = Y ^ m * U * Y ^ m from blockSlice_top Y U m hzero,
        mul_assoc (Y ^ m) U, mul_assoc (Y ^ m), hU]
    have h := blockSlice_trace Y U E hEY m
    rw [he, ht, mul_one] at h
    exact h.trans hEt.symm
  · rw [hEt]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  · rw [Matrix.trace_one, hEt]
    exact fun h => (ne_of_gt hm) (Nat.cast_injective (R := K) h)
  · intro D hD
    apply blockSlice_map D hD
    have hentry : D ((Y ^ m) i j) = 0 :=
      congrArg (fun M : Mᵦ => M i j) (block_map_pow D hD m)
    dsimp only [U]
    rw [Matrix.map_single, D.leibniz_inv, hentry, smul_zero, Matrix.single_zero]

end

end CT
