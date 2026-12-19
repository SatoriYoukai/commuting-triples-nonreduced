import Block
import InnerNil

/-!
# Scalar shifts of the other two matrices on a split block

The first coordinate of the block is a scalar plus a nilpotent matrix X.
A tangent in that coordinate alone is, modulo scalars, a commutator
with X. If it commutes with X, it is therefore nilpotent modulo scalars.
-/

noncomputable section
namespace CT

variable {N : ℕ} {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
local notation "Mₛ" => Matrix n n K

private theorem shift_comm_pow (S X U : Mₛ) (hSX : S * X - X * S = U)
    (hUX : Commute U X) (a : ℕ) :
    S * X ^ (a + 1) - X ^ (a + 1) * S = ((a + 1 : ℕ) : K) • (X ^ a * U) := by
  induction a with
  | zero => simp [hSX]
  | succ a ih =>
    calc
      _ = (S * X ^ (a + 1) - X ^ (a + 1) * S) * X +
          X ^ (a + 1) * (S * X - X * S) := by
        rw [pow_succ X (a + 1), sub_mul, mul_sub, mul_assoc S, mul_assoc (X ^ (a + 1)) S,
          mul_assoc (X ^ (a + 1)) X]
        abel
      _ = _ := by
        rw [ih, hSX, Matrix.smul_mul, mul_assoc (X ^ a) U X, hUX.eq,
          ← mul_assoc (X ^ a) X U, ← pow_succ, Nat.cast_succ (a + 1), add_smul, one_smul]

/-- Sandwich the commutator with U^b to descend in the exponent of X.
No commutation of S and U is needed. -/
private theorem shift_comm_nil [CharZero K] (S X U : Mₛ) (hSX : S * X - X * S = U)
    (hUX : Commute U X) (hX : IsNilpotent X) : IsNilpotent U := by
  obtain ⟨m, hm⟩ := hX
  suffices ∀ a b : ℕ, X ^ a * U ^ b = 0 → IsNilpotent U from
    this m 0 (by rw [hm, zero_mul])
  intro a
  induction a with
  | zero =>
    intro b hb
    rw [pow_zero, one_mul] at hb
    exact ⟨b, hb⟩
  | succ a ih =>
    intro b hb
    have he : U ^ b * (S * X ^ (a + 1) - X ^ (a + 1) * S) * U ^ b = 0 := by
      rw [mul_sub, sub_mul, mul_assoc (U ^ b) (S * X ^ (a + 1)), mul_assoc S, hb,
        mul_zero, mul_zero, ← mul_assoc (U ^ b) (X ^ (a + 1)), (hUX.pow_pow b (a + 1)).eq,
        hb, zero_mul, zero_mul, sub_self]
    rw [shift_comm_pow S X U hSX hUX, Matrix.mul_smul, Matrix.smul_mul,
      ← mul_assoc (U ^ b) (X ^ a), (hUX.pow_pow b a).eq, mul_assoc (X ^ a) (U ^ b) U,
      ← pow_succ, mul_assoc, ← pow_add] at he
    have hn : ((a + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    exact ih (b + 1 + b) ((smul_eq_zero_iff_right hn).mp he)

variable [Algebra ℂ K]

/-- The two tangent directions (Y,0,0) and (Z,0,0) force both remaining
coordinates of the split block to be scalar translates of nilpotents. -/
theorem block_shift_nil (T : TripleMat N K) (X Y Z : Mₛ)
    (I : Matrix (Fin N) n K) (P : Matrix n (Fin N) K) (α : K)
    (hP : RingHom.ker (tripleEval T) ∈ (tripleIdeal N).minimalPrimes)
    (hI : LocalEquality (tripleIdeal N) (RingHom.ker (tripleEval T)) hP.isPrime)
    (hPI : P * I = 1)
    (hi : ∀ s, T s * I = I * blockTriple X Y Z α 0 0 s)
    (hp : ∀ s, P * T s = blockTriple X Y Z α 0 0 s * P)
    (hXY : X * Y = Y * X) (hYZ : Y * Z = Z * Y) (hZX : Z * X = X * Z)
    (hX : IsNilpotent X) :
    ∃ β γ : K, IsNilpotent (Y - β • (1 : Mₛ)) ∧ IsNilpotent (Z - γ • (1 : Mₛ)) := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let A := blockTriple X Y Z α 0 0
  have single (W : Mₛ) (hx : W * X = X * W) (hy : W * Y = Y * W)
      (hz : W * Z = Z * W) : ∃ c : K, IsNilpotent (W - c • (1 : Mₛ)) := by
    let V : Fin 3 → Mₛ := ![W, 0, 0]
    have hv : ∀ s : Fin 3, V s * A (s + 1) + A s * V (s + 1) =
        V (s + 1) * A s + A (s + 1) * V s := by
      intro s
      fin_cases s
      · change W * (Y + (0 : K) • (1 : Mₛ)) + A 0 * 0 =
          0 * A 0 + (Y + (0 : K) • (1 : Mₛ)) * W
        simp [hy]
      · change (0 : Mₛ) * A 2 + A 1 * 0 = 0 * A 1 + A 2 * 0
        simp
      · change (0 : Mₛ) * A 0 + (Z + (0 : K) • (1 : Mₛ)) * W =
          W * (Z + (0 : K) • (1 : Mₛ)) + A 0 * 0
        simp [hz]
    obtain ⟨S, D, h⟩ := block_velocity T A V I P hP hI hPI hi hp hv
    obtain ⟨L, hL⟩ := nilpotent_map_inner D X hX
    have hd : (X + α • (1 : Mₛ)).map D = X.map D + D α • (1 : Mₛ) := by
      ext i j
      by_cases he : i = j <;> simp [he]
    have hw : W = S * (X + α • (1 : Mₛ)) - (X + α • (1 : Mₛ)) * S +
        (X + α • (1 : Mₛ)).map D := h 0
    rw [hd, hL, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul] at hw
    refine ⟨D α, shift_comm_nil (S + L) X _ ?_ ?_ hX⟩
    · rw [hw, add_mul, mul_add]
      abel
    · show (W - D α • (1 : Mₛ)) * X = X * (W - D α • (1 : Mₛ))
      rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hx]
  obtain ⟨β, hβ⟩ := single Y hXY.symm rfl hYZ
  obtain ⟨γ, hγ⟩ := single Z hZX hYZ.symm rfl
  exact ⟨β, γ, hβ, hγ⟩

end CT
