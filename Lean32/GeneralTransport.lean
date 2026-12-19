import Transport
import AnyEndpoint

/-!
Transport to the cokernel or kernel with a moving frame. Neither the chosen
inner inverse nor the matrix X is required to be constant under the derivation.
-/

noncomputable section
namespace CT

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

private theorem moving_zero {a b : Type*} (D : Derivation R K K) :
    (0 : Matrix a b K).map D = 0 := by
  ext i j
  exact map_zero D

/-- The covariant row and column express the two independent ways to insert
the frame projection. Either endpoint suffices to transport a velocity. -/
theorem frame_transport_general (D : Derivation R K K) (I : Matrix n r K) (P : Matrix r n K)
    (X Y Q S : Matrix n n K) (hPI : P * I = 1) (hXY : X * Y = Y * X)
    (hside :
      (I * P = 1 - X * Q ∧ P * X = 0 ∧ (P * S - P.map D) * X = 0) ∨
      (I * P = 1 - Q * X ∧ X * I = 0 ∧ X * (S * I + I.map D) = 0)) :
    P * (Y.map D + S * Y - Y * S) * I =
      (P * S * I + P * I.map D) * (P * Y * I) -
        (P * Y * I) * (P * S * I + P * I.map D) + (P * Y * I).map D := by
  let L := P * S - P.map D
  let U := S * I + I.map D
  have hins : L * Y * I = L * I * (P * Y * I) ∧
      P * Y * U = P * Y * I * (P * U) := by
    rcases hside with ⟨hIP, hPX, hL⟩ | ⟨hIP, hXI, hU⟩
    · have insert (B : Matrix r n K) (hB : B * X = 0) : B * I * P = B := by
        rw [Matrix.mul_assoc, hIP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
          hB, Matrix.zero_mul, sub_zero]
      have hPY : P * Y * X = 0 := by
        rw [Matrix.mul_assoc, ← hXY, ← Matrix.mul_assoc, hPX, Matrix.zero_mul]
      constructor
      · simp only [← Matrix.mul_assoc, insert L hL]
      · simp only [← Matrix.mul_assoc, insert (P * Y) hPY]
    · have insert (B : Matrix n r K) (hB : X * B = 0) : I * (P * B) = B := by
        rw [← Matrix.mul_assoc, hIP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
          hB, Matrix.mul_zero, sub_zero]
      have hYI : X * (Y * I) = 0 := by
        rw [← Matrix.mul_assoc, hXY, Matrix.mul_assoc, hXI, Matrix.mul_zero]
      constructor
      · simp only [Matrix.mul_assoc, insert (Y * I) hYI]
      · simp only [Matrix.mul_assoc, insert U hU]
  have h1 : (1 : Matrix r r K).map D = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Derivation.map_one_eq_zero]
  have hd := frame_map_mul D P I
  rw [hPI, h1] at hd
  have hLI : L * I = P * S * I + P * I.map D := by
    rw [show L = P * S - P.map D from rfl, Matrix.sub_mul,
      eq_neg_of_add_eq_zero_right hd.symm, sub_neg_eq_add]
  have hPU : P * U = P * S * I + P * I.map D := by
    rw [show U = S * I + I.map D from rfl, Matrix.mul_add, ← Matrix.mul_assoc]
  calc
    _ = (P * Y * I).map D + L * Y * I - P * Y * U := by
      simp only [L, U, frame_map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_assoc]
      abel
    _ = _ := by rw [hins.1, hins.2, hLI, hPU]; abel

/-- Differentiate PX = 0 to obtain the moving cokernel test. -/
theorem frame_endpoint_left (D : Derivation R K K) (I : Matrix n r K) (P : Matrix r n K)
    (X Y Z Q S H : Matrix n n K) (hPI : P * I = 1) (hIP : I * P = 1 - X * Q)
    (hQ : X * Q * X = X) (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X)
    (hSH : X * S - S * X - X.map D = X * H) :
    (P * (Y.map D + S * Y - Y * S) * I, P * (Z.map D + S * Z - Z * S) * I) ∈
      endpointDirections' R (P * Y * I) (P * Z * I) := by
  have hPX : P * X = 0 := by
    have h : I * P * X = 0 := by
      rw [hIP, Matrix.sub_mul, Matrix.one_mul, hQ, sub_self]
    simpa only [← Matrix.mul_assoc, hPI, Matrix.one_mul, Matrix.mul_zero] using
      congrArg (fun A : Matrix n n K => P * A) h
  have hdX : X.map D = X * S - S * X - X * H := by rw [← hSH]; abel
  have hL : (P * S - P.map D) * X = 0 := by
    calc
      _ = -(P * X.map D + P.map D * X) := by
        simp only [hdX, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hPX, Matrix.zero_mul]
        abel
      _ = 0 := by rw [← frame_map_mul, hPX, moving_zero, neg_zero]
  exact ⟨P * S * I + P * I.map D, D,
    frame_transport_general D I P X Y Q S hPI hXY (.inl ⟨hIP, hPX, hL⟩),
    frame_transport_general D I P X Z Q S hPI hXZ (.inl ⟨hIP, hPX, hL⟩)⟩

/-- Differentiate XI = 0 to obtain the moving kernel test. -/
theorem frame_endpoint_right (D : Derivation R K K) (I : Matrix n r K) (P : Matrix r n K)
    (X Y Z Q S H : Matrix n n K) (hPI : P * I = 1) (hIP : I * P = 1 - Q * X)
    (hQ : X * Q * X = X) (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X)
    (hSH : X * S - S * X - X.map D = X * H) :
    (P * (Y.map D + (S - H) * Y - Y * (S - H)) * I,
      P * (Z.map D + (S - H) * Z - Z * (S - H)) * I) ∈
      endpointDirections' R (P * Y * I) (P * Z * I) := by
  have hXI : X * I = 0 := by
    have h : X * (I * P) = 0 := by
      rw [hIP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQ, sub_self]
    simpa only [Matrix.mul_assoc, hPI, Matrix.mul_one, Matrix.zero_mul] using
      congrArg (fun A : Matrix n n K => A * I) h
  have hdX : X.map D = X * S - S * X - X * H := by rw [← hSH]; abel
  have hU : X * ((S - H) * I + I.map D) = 0 := by
    calc
      _ = X * I.map D + X.map D * I := by
        simp only [hdX, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
          hXI, Matrix.mul_zero]
        abel
      _ = 0 := by rw [← frame_map_mul, hXI, moving_zero]
  exact ⟨P * (S - H) * I + P * I.map D, D,
    frame_transport_general D I P X Y Q (S - H) hPI hXY (.inr ⟨hIP, hXI, hU⟩),
    frame_transport_general D I P X Z Q (S - H) hPI hXZ (.inr ⟨hIP, hXI, hU⟩)⟩

end CT
end
