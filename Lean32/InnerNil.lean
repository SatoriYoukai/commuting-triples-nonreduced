import BlockTest

/-!
An entrywise derivation of a nilpotent matrix is an infinitesimal
conjugation. The proof eliminates rows of successive powers of the
matrix, without choosing a Jordan basis or differentiating such a basis.
-/

namespace CT

noncomputable section

variable {ι K R : Type*} [Field K] [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra R K]
local notation "Mᵢ" => Matrix ι ι K

private theorem blockSlice_right (Y U : Mᵢ) (m : ℕ) :
    blockSlice Y U (m + 1) = blockSlice Y U m * Y + Y ^ (m + 1) * U := by
  have h := blockSlice_sub Y U m
  rw [blockSlice]
  rw [sub_eq_sub_iff_add_eq_add] at h
  exact (add_comm _ _).trans h.symm

private theorem blockSlice_high (Y U : Mᵢ) (m d : ℕ) (h : Y ^ d * U = 0) :
    Y ^ d * blockSlice Y U m = 0 := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [blockSlice, mul_add, ← mul_assoc, ← pow_succ, pow_succ', mul_assoc, ih, mul_zero,
      ← mul_assoc, h, zero_mul, add_zero]

private theorem blockSlice_last (Y U : Mᵢ) (m : ℕ) (h : Y ^ (m + 1) * U = 0) :
    Y ^ m * blockSlice Y U m = Y ^ m * U * Y ^ m := by
  cases m with
  | zero => simp [blockSlice]
  | succ m =>
    rw [blockSlice, mul_add, ← mul_assoc, ← pow_succ, blockSlice_high Y U m _ h, zero_add,
      mul_assoc]

/-- Differentiate only the left factor Y^k U in each summand of blockSlice. -/
private def blockDiff (D : Derivation R K K) (Y U : Mᵢ) : ℕ → Mᵢ
  | 0 => U.map D
  | m + 1 => blockDiff D Y U m * Y + (Y ^ (m + 1) * U).map D

private theorem blockDiff_sub (D : Derivation R K K) (Y U : Mᵢ) (m : ℕ) :
    blockDiff D Y U m * Y - Y * blockDiff D Y U m =
      Y.map D * blockSlice Y U m + U.map D * Y ^ (m + 1) - (Y ^ (m + 1) * U).map D := by
  induction m with
  | zero =>
    rw [blockDiff, blockSlice, pow_one, block_map_mul]
    abel
  | succ m ih =>
    have hd : (Y ^ (m + 1 + 1) * U).map D =
        Y * (Y ^ (m + 1) * U).map D + Y.map D * (Y ^ (m + 1) * U) := by
      rw [pow_succ', mul_assoc, block_map_mul]
    rw [blockDiff, add_mul, mul_add, add_sub_add_comm, ← mul_assoc Y (blockDiff D Y U m) Y,
      ← sub_mul, ih, blockSlice_right, hd, pow_succ Y (m + 1)]
    noncomm_ring

private theorem nil_step (D : Derivation R K K) (Y A U : Mᵢ) (m : ℕ)
    (hc : A * Y = Y * A) (h0 : Y ^ (m + 1) * A = 0) :
    ∃ F S : Mᵢ, F * Y = Y * F ∧ Y ^ (m + 1) * F = 0 ∧
      Y ^ m * F = Y ^ m * A * U * (Y ^ m * A) ∧ S * Y - Y * S = Y.map D * F := by
  let V := A * U
  let F := blockSlice Y V m * A
  have hv : Y ^ (m + 1) * V = 0 := by
    dsimp only [V]
    rw [← mul_assoc, h0, zero_mul]
  have hs (T : Mᵢ) : T * A * Y - Y * (T * A) = (T * Y - Y * T) * A := by
    rw [sub_mul, mul_assoc T A Y, hc, mul_assoc T Y A, mul_assoc Y T A]
  refine ⟨F, blockDiff D Y V m * A, ?_, ?_, ?_, ?_⟩
  · dsimp only [F]
    rw [← sub_eq_zero, hs, blockSlice_sub, hv, sub_zero, mul_assoc, h0, mul_zero]
  · dsimp only [F]
    rw [← mul_assoc, blockSlice_high Y V m _ hv, zero_mul]
  · dsimp only [F]
    rw [← mul_assoc, blockSlice_last Y V m hv]
    simp only [V, mul_assoc]
  · rw [hs, blockDiff_sub, hv, Matrix.map_zero D (map_zero D), sub_zero,
      add_mul, mul_assoc _ (Y ^ (m + 1)) A, h0, mul_zero, add_zero, mul_assoc]

private theorem row_entry (B : Mᵢ) (i j a b : ι) :
    (B * Matrix.single j i (B i j)⁻¹ * B) a b = B a j * (B i j)⁻¹ * B i b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.mul_single_apply_same]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
  · intro h
    exact (h (Finset.mem_univ i)).elim

/-- The same inner-velocity statement restricted to the image of a
commuting matrix on which a power of Y vanishes. -/
theorem nil_columns (D : Derivation R K K) (Y : Mᵢ) (d : ℕ)
    (A : Mᵢ) (hc : A * Y = Y * A) (h0 : Y ^ d * A = 0) :
    ∃ S : Mᵢ, S * Y - Y * S = Y.map D * A := by
  induction d generalizing A with
  | zero =>
    rw [pow_zero, one_mul] at h0
    exact ⟨0, by rw [h0, zero_mul, mul_zero, mul_zero, sub_self]⟩
  | succ m ih =>
    suffices ∀ (s : Finset ι) (T : Mᵢ), T * Y = Y * T → Y ^ (m + 1) * T = 0 →
        (∀ a ∉ s, ∀ b, (Y ^ m * T) a b = 0) →
        ∃ S : Mᵢ, S * Y - Y * S = Y.map D * T from
      this Finset.univ A hc h0 (by simp)
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro T hT _ ht
      apply ih T hT
      exact Matrix.ext fun a b => ht a (Finset.notMem_empty _) b
    | @insert i s hi hs =>
      intro T hT hT0 ht
      by_cases hr : ∀ j, (Y ^ m * T) i j = 0
      · apply hs T hT hT0
        intro a ha b
        by_cases h : a = i
        · rw [h, hr]
        · exact ht a (by simp [ha, h]) b
      push Not at hr
      obtain ⟨j, hij⟩ := hr
      let B := Y ^ m * T
      let U := Matrix.single j i (B i j)⁻¹
      obtain ⟨F, L, hF, hF0, hB, hL⟩ := nil_step D Y T U m hT hT0
      have hTF : (T - F) * Y = Y * (T - F) := by rw [sub_mul, hT, hF, mul_sub]
      have hTF0 : Y ^ (m + 1) * (T - F) = 0 := by rw [mul_sub, hT0, hF0, sub_self]
      have hb : ∀ a ∉ s, ∀ b, (Y ^ m * (T - F)) a b = 0 := by
        intro a ha b
        rw [mul_sub, hB, Matrix.sub_apply]
        change B a b - (B * Matrix.single j i (B i j)⁻¹ * B) a b = 0
        rw [row_entry]
        by_cases h : a = i
        · have hj : B i j ≠ 0 := hij
          rw [h, mul_inv_cancel₀ hj, one_mul, sub_self]
        · have hz : ∀ k, B a k = 0 := ht a (by simp [ha, h])
          rw [hz, hz, zero_mul, zero_mul, sub_self]
      obtain ⟨S, hS⟩ := hs (T - F) hTF hTF0 hb
      refine ⟨S + L, ?_⟩
      rw [add_mul, mul_add, add_sub_add_comm, hS, hL, mul_sub, sub_add_cancel]

/-- A derivation along a nilpotent matrix is always an inner velocity. -/
theorem nilpotent_map_inner (D : Derivation R K K) (Y : Mᵢ) (hY : IsNilpotent Y) :
    ∃ S : Mᵢ, Y.map D = S * Y - Y * S := by
  obtain ⟨d, hd⟩ := hY
  obtain ⟨S, hS⟩ := nil_columns D Y d 1 (by rw [one_mul, mul_one]) (by rw [hd, zero_mul])
  rw [mul_one] at hS
  exact ⟨S, hS.symm⟩

end

end CT
