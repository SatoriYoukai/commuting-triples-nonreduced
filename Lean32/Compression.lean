import Transport

/-!
Compression to the cokernel or kernel of X preserves multiplication on its
centralizer. This transports commutation and nilpotence to either endpoint.
-/

namespace CT

variable {K : Type*} [Field K] {n r : ℕ}
local notation "Mₙ" => Matrix (Fin n) (Fin n) K

/-- Endpoint data for a frame in which the compressed Y has index below r. -/
theorem compression_data (X Y Z Q : Mₙ) (I : Matrix (Fin n) (Fin r) K)
    (P : Matrix (Fin r) (Fin n) K)
    (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X) (hYZ : Y * Z = Z * Y)
    (hZ : IsNilpotent Z) (hQ : X * Q * X = X) (hPI : P * I = 1)
    (hIP : I * P = 1 - X * Q ∨ I * P = 1 - Q * X)
    (hr : 0 < r) (hpow : (P * Y * I) ^ (r - 1) = 0) :
    (P * Y * I) * (P * Z * I) = (P * Z * I) * (P * Y * I) ∧
    IsNilpotent (P * Z * I) ∧
    ∃ m : ℕ, m + 1 < Fintype.card (Fin r) ∧
      (P * Y * I) ^ (m + 1) = 0 ∧ (P * Y * I) ^ m ≠ 0 := by
  have hm (A B : Mₙ) (ha : X * A = A * X) (hb : X * B = B * X) :
      P * (A * B) * I = P * A * I * (P * B * I) := by
    apply frame_mul I P A B hPI
    rcases hIP with h | h
    · left
      rw [h]
      have hx : (1 - X * Q) * A * X = 0 := by
        rw [mul_assoc, ← ha, ← mul_assoc, sub_mul, one_mul, hQ, sub_self, zero_mul]
      rw [mul_sub, mul_one, ← mul_assoc _ X Q, hx, zero_mul, sub_zero]
    · right
      rw [h]
      have hx : X * B * (1 - Q * X) = 0 := by
        rw [hb, mul_assoc, mul_sub, mul_one, ← mul_assoc X Q, hQ, sub_self, mul_zero]
      rw [sub_mul, one_mul, sub_mul, mul_assoc Q X B, mul_assoc Q, hx, mul_zero, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hm Y Z hXY hXZ, ← hm Z Y hXZ hXY, hYZ]
  · have hz (k : ℕ) : P * Z ^ k * I = (P * Z * I) ^ k := by
      induction k with
      | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hPI]
      | succ k ih =>
        rw [pow_succ Z, hm (Z ^ k) Z ((show Commute X Z from hXZ).pow_right k).eq hXZ,
          ih, pow_succ]
    obtain ⟨k, hk⟩ := hZ
    exact ⟨k, by rw [← hz, hk, Matrix.mul_zero, Matrix.zero_mul]⟩
  · letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hy : IsNilpotent (P * Y * I) := ⟨r - 1, hpow⟩
    obtain ⟨m, he⟩ := Nat.exists_eq_succ_of_ne_zero (pos_nilpotencyClass_iff.mpr hy).ne'
    have hlast := nilpotencyClass_eq_succ_iff.mp he
    refine ⟨m, ?_, hlast⟩
    rw [Fintype.card_fin]
    by_contra! h
    exact hlast.2 (pow_eq_zero_of_le (by omega) hpow)

end CT
