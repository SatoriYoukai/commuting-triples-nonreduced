import Endpoint

noncomputable section
namespace CT

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]

/-- Entrywise Leibniz rule for a rectangular product. -/
theorem frame_map_mul {a b c : Type*} [Fintype b]
    (D : Derivation R K K) (A : Matrix a b K) (B : Matrix b c K) :
    (A * B).map D = A * B.map D + A.map D * B := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Inserting the frame projection does not affect a product when the first
factor descends to the quotient or the second preserves the image. -/
theorem frame_mul (I : Matrix n r K) (P : Matrix r n K) (A B : Matrix n n K)
    (hPI : P * I = 1)
    (h : I * P * A * (I * P) = I * P * A ∨ I * P * B * (I * P) = B * (I * P)) :
    P * (A * B) * I = P * A * I * (P * B * I) := by
  rcases h with ha | hb
  · have hh := congrArg (fun M : Matrix n n K => P * M * B * I) ha.symm
    simpa only [← Matrix.mul_assoc, hPI, Matrix.one_mul] using hh
  · have hh := congrArg (fun M : Matrix n n K => P * A * M * I) hb.symm
    simpa only [Matrix.mul_assoc, hPI, Matrix.mul_one] using hh

/-- The derivative of the moving frame contributes the same infinitesimal
conjugation to every transported endomorphism. -/
theorem frame_transport (D : Derivation R K K) (I : Matrix n r K) (P : Matrix r n K)
    (Y S : Matrix n n K) (hPI : P * I = 1) (hD : (I * P).map D = 0)
    (hSY : P * (S * Y) * I = P * S * I * (P * Y * I))
    (hYS : P * (Y * S) * I = P * Y * I * (P * S * I)) :
    P * (Y.map D + S * Y - Y * S) * I =
      (P * Y * I).map D + (P * S * I + P * I.map D) * (P * Y * I) -
        (P * Y * I) * (P * S * I + P * I.map D) := by
  have hDI : I.map D = I * (P * I.map D) := by
    have h := frame_map_mul D (I * P) I
    rw [hD, Matrix.zero_mul, add_zero, Matrix.mul_assoc I P I, hPI,
      Matrix.mul_one, Matrix.mul_assoc] at h
    exact h
  have hDP : P.map D = -(P * I.map D * P) := by
    have h := congrArg (fun M : Matrix n n K => P * M) hD
    change P * (I * P).map D = P * (0 : Matrix n n K) at h
    rw [frame_map_mul, Matrix.mul_add, ← Matrix.mul_assoc, hPI, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hYI : P * Y * I.map D = P * Y * I * (P * I.map D) := by
    rw [Matrix.mul_assoc (P * Y) I, ← hDI]
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, hSY, hYS,
    frame_map_mul D (P * Y) I, frame_map_mul D P Y, hYI, hDP]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- A single frame transports both velocities to the endpoint direction space. -/
theorem frame_endpoint_mem (D : Derivation R K K) (I : Matrix n r K) (P : Matrix r n K)
    (Y Z S : Matrix n n K) (E : Matrix r r K) (hPI : P * I = 1)
    (hD : (I * P).map D = 0) (hDY : (P * Y * I).map D = 0) (hDE : E.map D = 0)
    (hside :
      (I * P * Y * (I * P) = I * P * Y ∧ I * P * Z * (I * P) = I * P * Z ∧
        I * P * S * (I * P) = I * P * S) ∨
      (I * P * Y * (I * P) = Y * (I * P) ∧ I * P * Z * (I * P) = Z * (I * P) ∧
        I * P * S * (I * P) = S * (I * P))) :
    (P * (Y.map D + S * Y - Y * S) * I, P * (Z.map D + S * Z - Z * S) * I) ∈
      endpointDirections R (P * Y * I) (P * Z * I) E := by
  have hm (A B : Matrix n n K) (ha : A = Y ∨ A = Z ∨ A = S)
      (hb : B = Y ∨ B = Z ∨ B = S) : P * (A * B) * I = P * A * I * (P * B * I) := by
    apply frame_mul I P A B hPI
    rcases hside with ⟨hy, hz, hs⟩ | ⟨hy, hz, hs⟩
    · left
      rcases ha with rfl | rfl | rfl <;> assumption
    · right
      rcases hb with rfl | rfl | rfl <;> assumption
  have hy := frame_transport D I P Y S hPI hD
    (hm S Y (.inr (.inr rfl)) (.inl rfl)) (hm Y S (.inl rfl) (.inr (.inr rfl)))
  have hz := frame_transport D I P Z S hPI hD
    (hm S Z (.inr (.inr rfl)) (.inr (.inl rfl))) (hm Z S (.inr (.inl rfl)) (.inr (.inr rfl)))
  refine ⟨P * S * I + P * I.map D, D, hDY, hDE, ?_, ?_⟩
  · rw [hDY, zero_add] at hy
    exact hy
  · exact hz.trans (by abel)

end CT
end
