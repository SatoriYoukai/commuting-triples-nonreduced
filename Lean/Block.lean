import Radical
import Actors
import Obstruction

/-!
# Passing the generic tangent property to a split invariant block

Let I include a direct summand, with projection P satisfying P I = 1.
The tangent V on the summand extends by I V P. Differentiation of T I = I A
then produces just one change-of-basis term, with matrix P (D I), common
to all three compressed matrices.
-/

noncomputable section
namespace CT

variable {N : ℕ} {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [Algebra ℂ K]

local notation "Mᵦ" => Matrix n n K

/-- The three scalar shifts of a block in the ambient triple. -/
def blockTriple (X Y Z : Mᵦ) (α β γ : K) : Fin 3 → Mᵦ :=
  ![X + α • (1 : Mᵦ), Y + β • (1 : Mᵦ), Z + γ • (1 : Mᵦ)]

private theorem block_pair_shift (A B V W : Mᵦ) (a b : K)
    (h : V * B + A * W = W * A + B * V) :
    V * (B + b • (1 : Mᵦ)) + (A + a • (1 : Mᵦ)) * W =
      W * (A + a • (1 : Mᵦ)) + (B + b • (1 : Mᵦ)) * V := by
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  calc
    _ = V * B + A * W + (b • V + a • W) := by abel
    _ = _ := by rw [h]; abel

/-- Convert the signed triple used in the pencil argument into an ordinary
velocity and check its cyclic commutator equations. -/
private theorem block_signed_tangent (X Y Z u v w : Mᵦ) (α β γ : K)
    (ht : differential X Y Z (u, v, w) = 0) :
    let A := blockTriple X Y Z α β γ
    let V : Fin 3 → Mᵦ := ![-u, v, w]
    ∀ s : Fin 3, V s * A (s + 1) + A s * V (s + 1) =
      V (s + 1) * A s + A (s + 1) * V s := by
  have h₁ : X * v - v * X + (Y * u - u * Y) = 0 := congrArg Prod.fst ht
  have h₂ : X * w - w * X + (Z * u - u * Z) = 0 :=
    congrArg (fun d => d.2.1) ht
  have h₃ : v * Z - Z * v + (Y * w - w * Y) = 0 :=
    congrArg (fun d => d.2.2) ht
  intro A V s
  fin_cases s
  · refine block_pair_shift X Y (-u) v α β ?_
    rw [neg_mul, mul_neg]
    calc
      _ = v * X + -(Y * u) + (X * v - v * X + (Y * u - u * Y)) := by abel
      _ = _ := by rw [h₁, add_zero]
  · refine block_pair_shift Y Z v w β γ ?_
    calc
      _ = w * Y + Z * v + (v * Z - Z * v + (Y * w - w * Y)) := by abel
      _ = _ := by rw [h₃, add_zero]
  · refine block_pair_shift Z X w (-u) γ α ?_
    rw [mul_neg, neg_mul]
    calc
      _ = -(u * Z) + X * w - (X * w - w * X + (Z * u - u * Z)) := by abel
      _ = _ := by rw [h₂, sub_zero]

private theorem block_map_mul {a b c : Type*} [Fintype b]
    (D : Derivation ℂ K K) (A : Matrix a b K) (B : Matrix b c K) :
    (A * B).map D = A * B.map D + A.map D * B := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  exact congrArg (fun x => (∑ k, A i k * D (B k j)) + x)
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- Differentiate just the inclusion relation. The projection need not be
fixed by the derivation. -/
private theorem block_compress (D : Derivation ℂ K K)
    (T : Matrix (Fin N) (Fin N) K) (A V : Mᵦ)
    (I : Matrix (Fin N) n K) (P : Matrix n (Fin N) K)
    (hPI : P * I = 1) (hi : T * I = I * A) (hp : P * T = A * P)
    (hD : T.map D = I * V * P) :
    V = P * I.map D * A - A * (P * I.map D) + A.map D := by
  have e := congrArg (fun M : Matrix (Fin N) n K => P * M.map D) hi
  change P * (T * I).map D = P * (I * A).map D at e
  have hv : P * (I * V * P * I) = V := by
    rw [Matrix.mul_assoc (I * V) P I, hPI, Matrix.mul_one,
      ← Matrix.mul_assoc P I, hPI, Matrix.one_mul]
  rw [block_map_mul, block_map_mul, hD, Matrix.mul_add, Matrix.mul_add, hv,
    ← Matrix.mul_assoc P T, hp, Matrix.mul_assoc A P,
    ← Matrix.mul_assoc P I, hPI, Matrix.one_mul, ← Matrix.mul_assoc P (I.map D)] at e
  calc
    V = (A * (P * I.map D) + V) - A * (P * I.map D) := by abel
    _ = _ := by rw [e]; abel

private theorem block_unshift (D : Derivation ℂ K K) (S A : Mᵦ) (c : K) :
    S * (A + c • (1 : Mᵦ)) - (A + c • (1 : Mᵦ)) * S + (A + c • (1 : Mᵦ)).map D =
      S * A - A * S + A.map D + D c • (1 : Mᵦ) := by
  have hd : (A + c • (1 : Mᵦ)).map D = A.map D + D c • (1 : Mᵦ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hd, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  abel

/-- The compressed velocity of a split block is a simultaneous derivation
plus the same infinitesimal conjugation in all three coordinates. -/
theorem block_velocity (T : TripleMat N K) (A V : Fin 3 → Mᵦ)
    (I : Matrix (Fin N) n K) (P : Matrix n (Fin N) K)
    (hP : RingHom.ker (tripleEval T) ∈ (tripleIdeal N).minimalPrimes)
    (hI : LocalEquality (tripleIdeal N) (RingHom.ker (tripleEval T)) hP.isPrime)
    (hPI : P * I = 1) (hi : ∀ s, T s * I = I * A s) (hp : ∀ s, P * T s = A s * P)
    (hV : ∀ s : Fin 3, V s * A (s + 1) + A s * V (s + 1) =
      V (s + 1) * A s + A (s + 1) * V s) :
    ∃ (S : Mᵦ) (D : Derivation ℂ K K), ∀ s, V s = S * A s - A s * S + (A s).map D := by
  let U : TripleMat N K := fun s => I * V s * P
  have hR (s t : Fin 3) : U s * T t = I * (V s * A t) * P := by
    change I * V s * P * T t = _
    rw [Matrix.mul_assoc (I * V s) P, hp, ← Matrix.mul_assoc (I * V s),
      Matrix.mul_assoc I (V s)]
  have hL (s t : Fin 3) : T s * U t = I * (A s * V t) * P := by
    change T s * (I * V t * P) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.mul_assoc I (A s)]
  have hU : ∀ s : Fin 3, U s * T (s + 1) + T s * U (s + 1) =
      U (s + 1) * T s + T (s + 1) * U s := by
    intro s
    rw [hR, hL, hR, hL, ← Matrix.add_mul, ← Matrix.mul_add, hV,
      Matrix.mul_add, Matrix.add_mul]
  obtain ⟨D, hD⟩ := tangent_derivation_local T U hP hI hU
  refine ⟨P * I.map D, D, fun s => ?_⟩
  exact block_compress D (T s) (A s) (V s) I P hPI (hi s) (hp s) (Matrix.ext (hD s))

/-- The precise spanning hypothesis contradicted by the pencil argument. -/
theorem block_cover (T : TripleMat N K) (X Y Z : Mᵦ)
    (I : Matrix (Fin N) n K) (P : Matrix n (Fin N) K) (α β γ : K)
    (hP : RingHom.ker (tripleEval T) ∈ (tripleIdeal N).minimalPrimes)
    (hI : LocalEquality (tripleIdeal N) (RingHom.ker (tripleEval T)) hP.isPrime)
    (hPI : P * I = 1)
    (hi : ∀ s, T s * I = I * blockTriple X Y Z α β γ s)
    (hp : ∀ s, P * T s = blockTriple X Y Z α β γ s * P)
    (hX : ∀ D : Derivation ℂ K K, X.map D = 0) :
    ∀ t : Three Mᵦ, differential X Y Z t = 0 →
      ∃ b ∈ actors X Y Z, ∃ a : Three K, t = b + shifts K a := by
  rintro ⟨u,v,w⟩ ht
  obtain ⟨S, D, h⟩ := block_velocity T (blockTriple X Y Z α β γ) ![-u,v,w]
    I P hP hI hPI hi hp (block_signed_tangent X Y Z u v w α β γ ht)
  have hx : -u = S * X - X * S + X.map D + D α • (1 : Mᵦ) :=
    (h 0).trans (block_unshift D S X α)
  have hy : v = S * Y - Y * S + Y.map D + D β • (1 : Mᵦ) :=
    (h 1).trans (block_unshift D S Y β)
  have hz : w = S * Z - Z * S + Z.map D + D γ • (1 : Mᵦ) :=
    (h 2).trans (block_unshift D S Z γ)
  rw [hX D, add_zero] at hx
  have hu : u = X * S - S * X + (-D α) • (1 : Mᵦ) := by
    rw [neg_smul, ← neg_neg u, hx]
    abel
  refine ⟨(X * S - S * X, S * Y - Y * S + Y.map D, S * Z - Z * S + Z.map D),
    ?_, (-D α, D β, D γ), ?_⟩
  · exact (mem_actors _ _ _ _).mpr ⟨S, D, hX D, rfl, rfl, rfl⟩
  · exact Prod.ext hu (Prod.ext hy hz)

end CT
