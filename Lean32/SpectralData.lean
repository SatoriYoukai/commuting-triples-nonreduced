import Mathlib

namespace CT

variable {K : Type*} [Field K] {n : ℕ}

/-- Generalized eigenspaces in coordinates.  The projectors commute with every
endomorphism preserving the original operator. -/
structure SpectralData (X : Matrix (Fin n) (Fin n) K) where
  d : ℕ
  k : Fin d → ℕ
  mu : Fin d → K
  I : (i : Fin d) → Matrix (Fin n) (Fin (k i)) K
  P : (i : Fin d) → Matrix (Fin (k i)) (Fin n) K
  pos : ∀ i, 0 < k i
  inj : Function.Injective mu
  sum_k : (∑ i, k i) = n
  sum_IP : (∑ i, I i * P i) = 1
  PI : ∀ i, P i * I i = 1
  nil : ∀ i, IsNilpotent (P i * X * I i - mu i • 1)
  comm : ∀ (i : Fin d) (A : Matrix (Fin n) (Fin n) K), A * X = X * A →
    A * (I i * P i) = (I i * P i) * A

end CT
