import Radical
import Joint

/-! Coordinate differentials of a matrix and a triple, over the complex numbers. -/
noncomputable section
namespace CT

variable {K : Type} [Field K] [Algebra ℂ K] {n : ℕ}

def flagDX (X : Matrix (Fin n) (Fin n) K) :
    Derivation ℂ K K →ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun D := X.map D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flagDT (T : TripleMat n K) : Derivation ℂ K K →ₗ[K] TripleMat n K where
  toFun D s := (T s).map D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem flagDX_apply (X : Matrix (Fin n) (Fin n) K) (D : Derivation ℂ K K) :
    flagDX X D = X.map D := rfl

@[simp] theorem flagDT_apply (T : TripleMat n K) (D : Derivation ℂ K K) (s : Fin 3) :
    flagDT T D s = (T s).map D := rfl

end CT
end
