import Reduction

namespace CT

noncomputable section

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [Algebra ℂ K]
local notation "Mₐ" => Matrix n n K

private theorem actor_map_zero (A : Mₐ) :
    A.map (0 : Derivation ℂ K K) = 0 := by
  ext i j
  rfl

private theorem actor_map_add (A : Mₐ) (D F : Derivation ℂ K K) :
    A.map (D + F) = A.map D + A.map F := by
  ext i j
  rfl

private theorem actor_map_smul (A : Mₐ) (c : K) (D : Derivation ℂ K K) :
    A.map (c • D) = c • A.map D := by
  ext i j
  rfl

/-- Infinitesimal conjugations and coefficient derivations fixing X.
The first component uses the opposite sign, as in `differential`. -/
def actors (X Y Z : Mₐ) : Submodule K (Three Mₐ) where
  carrier := {t | ∃ (S : Mₐ) (D : Derivation ℂ K K), X.map D = 0 ∧
    t.1 = X * S - S * X ∧ t.2.1 = S * Y - Y * S + Y.map D ∧
    t.2.2 = S * Z - Z * S + Z.map D}
  zero_mem' := by
    refine ⟨0, 0, actor_map_zero X, ?_, ?_, ?_⟩
    · change (0 : Mₐ) = _
      rw [mul_zero, zero_mul, sub_self]
    · change (0 : Mₐ) = _
      rw [zero_mul, mul_zero, sub_self, actor_map_zero, add_zero]
    · change (0 : Mₐ) = _
      rw [zero_mul, mul_zero, sub_self, actor_map_zero, add_zero]
  add_mem' := by
    rintro t u ⟨S, D, hD, ht, htY, htZ⟩ ⟨T, F, hF, hu, huY, huZ⟩
    refine ⟨S + T, D + F, ?_, ?_, ?_, ?_⟩
    · rw [actor_map_add, hD, hF, add_zero]
    · change t.1 + u.1 = _
      rw [ht, hu, mul_add, add_mul]
      abel
    · change t.2.1 + u.2.1 = _
      rw [htY, huY, add_mul, mul_add, actor_map_add]
      abel
    · change t.2.2 + u.2.2 = _
      rw [htZ, huZ, add_mul, mul_add, actor_map_add]
      abel
  smul_mem' := by
    rintro c t ⟨S, D, hD, ht, htY, htZ⟩
    refine ⟨c • S, c • D, ?_, ?_, ?_, ?_⟩
    · rw [actor_map_smul, hD, smul_zero]
    · change c • t.1 = _
      rw [ht, smul_sub, Matrix.mul_smul, Matrix.smul_mul]
    · change c • t.2.1 = _
      rw [htY, smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul, actor_map_smul]
    · change c • t.2.2 = _
      rw [htZ, smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul, actor_map_smul]

theorem mem_actors (X Y Z : Mₐ) (t : Three Mₐ) :
    t ∈ actors X Y Z ↔ ∃ (S : Mₐ) (D : Derivation ℂ K K), X.map D = 0 ∧
      t.1 = X * S - S * X ∧ t.2.1 = S * Y - Y * S + Y.map D ∧
      t.2.2 = S * Z - Z * S + Z.map D := Iff.rfl

private theorem actor_map_mul (D : Derivation ℂ K K) (A B : Mₐ) :
    (A * B).map D = A * B.map D + A.map D * B := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  exact congrArg (fun x => (∑ k, A i k * D (B k j)) + x)
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private def actorDelta (S : Mₐ) (D : Derivation ℂ K K) (A : Mₐ) : Mₐ :=
  S * A - A * S + A.map D

private theorem actor_leibniz (S : Mₐ) (D : Derivation ℂ K K) (A B : Mₐ) :
    actorDelta S D (A * B) = A * actorDelta S D B + actorDelta S D A * B := by
  unfold actorDelta
  rw [actor_map_mul]
  noncomm_ring

private theorem actor_pair (S : Mₐ) (D : Derivation ℂ K K) {A B : Mₐ}
    (h : A * B = B * A) :
    actorDelta S D A * B - B * actorDelta S D A +
      (A * actorDelta S D B - actorDelta S D B * A) = 0 := by
  calc
    _ = (A * actorDelta S D B + actorDelta S D A * B) -
        (B * actorDelta S D A + actorDelta S D B * A) := by abel
    _ = 0 := by rw [← actor_leibniz, ← actor_leibniz, h, sub_self]

private theorem actor_pair_neg (S : Mₐ) (D : Derivation ℂ K K) {A B : Mₐ}
    (h : A * B = B * A) :
    A * actorDelta S D B - actorDelta S D B * A +
      (B * (-actorDelta S D A) - (-actorDelta S D A) * B) = 0 := by
  rw [mul_neg, neg_mul]
  calc
    _ = actorDelta S D A * B - B * actorDelta S D A +
        (A * actorDelta S D B - actorDelta S D B * A) := by abel
    _ = 0 := actor_pair S D h

/-- Each actor is tangent to all three commutation equations. -/
theorem differential_of_mem_actors {X Y Z : Mₐ}
    (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X) (hYZ : Y * Z = Z * Y)
    {t : Three Mₐ} (ht : t ∈ actors X Y Z) : differential X Y Z t = 0 := by
  obtain ⟨S, D, hD, hx, hy, hz⟩ := (mem_actors X Y Z t).mp ht
  have hx' : t.1 = -actorDelta S D X := by
    rw [hx, actorDelta, hD, add_zero, neg_sub]
  change t.2.1 = actorDelta S D Y at hy
  change t.2.2 = actorDelta S D Z at hz
  rw [differential, hx', hy, hz]
  exact Prod.ext (actor_pair_neg S D hXY)
    (Prod.ext (actor_pair_neg S D hXZ) (actor_pair S D hYZ))

end

end CT
