import Block

/-!
# Simultaneous conjugation and derivation without fixing a matrix

The signed first coordinate records the negative of the full velocity,
including the field derivation of the first matrix.
-/

namespace CT

noncomputable section

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [Algebra ℂ K]
local notation "Mₐ" => Matrix n n K

omit [Fintype n] [DecidableEq n] in
private theorem allActor_map_zero (A : Mₐ) :
    A.map (0 : Derivation ℂ K K) = 0 := by
  ext i j
  rfl

omit [Fintype n] [DecidableEq n] in
private theorem allActor_map_add (A : Mₐ) (D F : Derivation ℂ K K) :
    A.map (D + F) = A.map D + A.map F := by
  ext i j
  rfl

omit [Fintype n] [DecidableEq n] in
private theorem allActor_map_smul (A : Mₐ) (c : K) (D : Derivation ℂ K K) :
    A.map (c • D) = c • A.map D := by
  ext i j
  rfl

/-- Infinitesimal conjugations and coefficient derivations on all three matrices.
The first component uses the opposite sign, as in `differential`. -/
def allActors (X Y Z : Mₐ) : Submodule K (Three Mₐ) where
  carrier := {t | ∃ (S : Mₐ) (D : Derivation ℂ K K),
    t.1 = X * S - S * X - X.map D ∧ t.2.1 = S * Y - Y * S + Y.map D ∧
    t.2.2 = S * Z - Z * S + Z.map D}
  zero_mem' := by
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · change (0 : Mₐ) = _
      rw [mul_zero, zero_mul, sub_self, allActor_map_zero, sub_zero]
    · change (0 : Mₐ) = _
      rw [zero_mul, mul_zero, sub_self, allActor_map_zero, add_zero]
    · change (0 : Mₐ) = _
      rw [zero_mul, mul_zero, sub_self, allActor_map_zero, add_zero]
  add_mem' := by
    rintro t u ⟨S, D, ht, htY, htZ⟩ ⟨T, F, hu, huY, huZ⟩
    refine ⟨S + T, D + F, ?_, ?_, ?_⟩
    · change t.1 + u.1 = _
      rw [ht, hu, mul_add, add_mul, allActor_map_add]
      abel
    · change t.2.1 + u.2.1 = _
      rw [htY, huY, add_mul, mul_add, allActor_map_add]
      abel
    · change t.2.2 + u.2.2 = _
      rw [htZ, huZ, add_mul, mul_add, allActor_map_add]
      abel
  smul_mem' := by
    rintro c t ⟨S, D, ht, htY, htZ⟩
    refine ⟨c • S, c • D, ?_, ?_, ?_⟩
    · change c • t.1 = _
      rw [ht, smul_sub, smul_sub, Matrix.mul_smul, Matrix.smul_mul, allActor_map_smul]
    · change c • t.2.1 = _
      rw [htY, smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul, allActor_map_smul]
    · change c • t.2.2 = _
      rw [htZ, smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul, allActor_map_smul]

theorem mem_allActors (X Y Z : Mₐ) (t : Three Mₐ) :
    t ∈ allActors X Y Z ↔ ∃ (S : Mₐ) (D : Derivation ℂ K K),
      t.1 = X * S - S * X - X.map D ∧ t.2.1 = S * Y - Y * S + Y.map D ∧
      t.2.2 = S * Z - Z * S + Z.map D := Iff.rfl

omit [DecidableEq n] in
private theorem allActor_map_mul (D : Derivation ℂ K K) (A B : Mₐ) :
    (A * B).map D = A * B.map D + A.map D * B := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  exact congrArg (fun x => (∑ k, A i k * D (B k j)) + x)
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private def allActorDelta (S : Mₐ) (D : Derivation ℂ K K) (A : Mₐ) : Mₐ :=
  S * A - A * S + A.map D

private theorem allActor_leibniz (S : Mₐ) (D : Derivation ℂ K K) (A B : Mₐ) :
    allActorDelta S D (A * B) = A * allActorDelta S D B + allActorDelta S D A * B := by
  unfold allActorDelta
  rw [allActor_map_mul]
  noncomm_ring

private theorem allActor_pair (S : Mₐ) (D : Derivation ℂ K K) {A B : Mₐ}
    (h : A * B = B * A) :
    allActorDelta S D A * B - B * allActorDelta S D A +
      (A * allActorDelta S D B - allActorDelta S D B * A) = 0 := by
  calc
    _ = (A * allActorDelta S D B + allActorDelta S D A * B) -
        (B * allActorDelta S D A + allActorDelta S D B * A) := by abel
    _ = 0 := by rw [← allActor_leibniz, ← allActor_leibniz, h, sub_self]

private theorem allActor_pair_neg (S : Mₐ) (D : Derivation ℂ K K) {A B : Mₐ}
    (h : A * B = B * A) :
    A * allActorDelta S D B - allActorDelta S D B * A +
      (B * (-allActorDelta S D A) - (-allActorDelta S D A) * B) = 0 := by
  rw [mul_neg, neg_mul]
  calc
    _ = allActorDelta S D A * B - B * allActorDelta S D A +
        (A * allActorDelta S D B - allActorDelta S D B * A) := by abel
    _ = 0 := allActor_pair S D h

/-- Each actor is tangent to all three commutation equations. -/
theorem differential_of_mem_allActors {X Y Z : Mₐ}
    (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X) (hYZ : Y * Z = Z * Y)
    {t : Three Mₐ} (ht : t ∈ allActors X Y Z) : differential X Y Z t = 0 := by
  obtain ⟨S, D, hx, hy, hz⟩ := (mem_allActors X Y Z t).mp ht
  have hx' : t.1 = -allActorDelta S D X := by
    rw [hx, allActorDelta]
    abel
  change t.2.1 = allActorDelta S D Y at hy
  change t.2.2 = allActorDelta S D Z at hz
  rw [differential, hx', hy, hz]
  exact Prod.ext (allActor_pair_neg S D hXY)
    (Prod.ext (allActor_pair_neg S D hXZ) (allActor_pair S D hYZ))

omit [Algebra ℂ K] in
private theorem general_pair_shift (A B V W : Mₐ) (a b : K)
    (h : V * B + A * W = W * A + B * V) :
    V * (B + b • (1 : Mₐ)) + (A + a • (1 : Mₐ)) * W =
      W * (A + a • (1 : Mₐ)) + (B + b • (1 : Mₐ)) * V := by
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  calc
    _ = V * B + A * W + (b • V + a • W) := by abel
    _ = _ := by rw [h]; abel

omit [Algebra ℂ K] in
/-- Convert the signed triple used in the pencil argument into an ordinary
velocity and check its cyclic commutator equations. -/
private theorem general_signed_tangent (X Y Z u v w : Mₐ) (α β γ : K)
    (ht : differential X Y Z (u, v, w) = 0) :
    let A := blockTriple X Y Z α β γ
    let V : Fin 3 → Mₐ := ![-u, v, w]
    ∀ s : Fin 3, V s * A (s + 1) + A s * V (s + 1) =
      V (s + 1) * A s + A (s + 1) * V s := by
  have h₁ : X * v - v * X + (Y * u - u * Y) = 0 := congrArg Prod.fst ht
  have h₂ : X * w - w * X + (Z * u - u * Z) = 0 :=
    congrArg (fun d => d.2.1) ht
  have h₃ : v * Z - Z * v + (Y * w - w * Y) = 0 :=
    congrArg (fun d => d.2.2) ht
  intro A V s
  fin_cases s
  · refine general_pair_shift X Y (-u) v α β ?_
    rw [neg_mul, mul_neg]
    calc
      _ = v * X + -(Y * u) + (X * v - v * X + (Y * u - u * Y)) := by abel
      _ = _ := by rw [h₁, add_zero]
  · refine general_pair_shift Y Z v w β γ ?_
    calc
      _ = w * Y + Z * v + (v * Z - Z * v + (Y * w - w * Y)) := by abel
      _ = _ := by rw [h₃, add_zero]
  · refine general_pair_shift Z X w (-u) γ α ?_
    rw [mul_neg, neg_mul]
    calc
      _ = -(u * Z) + X * w - (X * w - w * X + (Z * u - u * Z)) := by abel
      _ = _ := by rw [h₂, sub_zero]

private theorem general_unshift (D : Derivation ℂ K K) (S A : Mₐ) (c : K) :
    S * (A + c • (1 : Mₐ)) - (A + c • (1 : Mₐ)) * S + (A + c • (1 : Mₐ)).map D =
      S * A - A * S + A.map D + D c • (1 : Mₐ) := by
  have hd : (A + c • (1 : Mₐ)).map D = A.map D + D c • (1 : Mₐ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hd, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  abel

/-- Spanning by the full derivations and translations for a split summand. -/
theorem block_cover' {N : ℕ} (T : TripleMat N K) (X Y Z : Mₐ)
    (I : Matrix (Fin N) n K) (P : Matrix n (Fin N) K) (α β γ : K)
    (hP : RingHom.ker (tripleEval T) ∈ (tripleIdeal N).minimalPrimes)
    (hI : LocalEquality (tripleIdeal N) (RingHom.ker (tripleEval T)) hP.isPrime)
    (hPI : P * I = 1)
    (hi : ∀ s, T s * I = I * blockTriple X Y Z α β γ s)
    (hp : ∀ s, P * T s = blockTriple X Y Z α β γ s * P) :
    ∀ t : Three Mₐ, differential X Y Z t = 0 →
      ∃ b ∈ allActors X Y Z, ∃ a : Three K, t = b + shifts K a := by
  rintro ⟨u,v,w⟩ ht
  obtain ⟨S, D, h⟩ := block_velocity T (blockTriple X Y Z α β γ) ![-u,v,w]
    I P hP hI hPI hi hp (general_signed_tangent X Y Z u v w α β γ ht)
  have hx : -u = S * X - X * S + X.map D + D α • (1 : Mₐ) :=
    (h 0).trans (general_unshift D S X α)
  have hy : v = S * Y - Y * S + Y.map D + D β • (1 : Mₐ) :=
    (h 1).trans (general_unshift D S Y β)
  have hz : w = S * Z - Z * S + Z.map D + D γ • (1 : Mₐ) :=
    (h 2).trans (general_unshift D S Z γ)
  have hu : u = X * S - S * X - X.map D + (-D α) • (1 : Mₐ) := by
    rw [neg_smul, ← neg_neg u, hx]
    abel
  refine ⟨(X * S - S * X - X.map D, S * Y - Y * S + Y.map D, S * Z - Z * S + Z.map D),
    ?_, (-D α, D β, D γ), ?_⟩
  · exact (mem_allActors _ _ _ _).mpr ⟨S, D, rfl, rfl, rfl⟩
  · exact Prod.ext hu (Prod.ext hy hz)

/-- The velocity of X has zero projection from its kernel to its cokernel.
Apply the total derivation to the inner inverse identity X Q X = X. -/
theorem pProj_allActors {X Y Z Q : Mₐ} (hQ : X * Q * X = X)
    (u v w : Mₐ) (h : (u,v,w) ∈ allActors X Y Z) : pProj K X Q u = 0 := by
  obtain ⟨S, D, hu, _, _⟩ := (mem_allActors _ _ _ _).mp h
  change u = X * S - S * X - X.map D at hu
  have ht : u = -allActorDelta S D X := by rw [hu, allActorDelta]; abel
  have hd : allActorDelta S D X =
      X * (Q * allActorDelta S D X) + allActorDelta S D (X * Q) * X := by
    rw [← mul_assoc X Q, ← allActor_leibniz, hQ]
  have hL (A : Mₐ) : pProj K X Q (X * A) = 0 := by
    have he : (1 - X * Q) * X = 0 := by rw [sub_mul, one_mul, hQ, sub_self]
    rw [pProj_apply, ← mul_assoc (1 - X * Q) X, he, zero_mul, zero_mul]
  have hR (A : Mₐ) : pProj K X Q (A * X) = 0 := by
    have he : X * (1 - Q * X) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc X Q, hQ, sub_self]
    rw [pProj_apply, mul_assoc (1 - X * Q), mul_assoc A X, he, mul_zero, mul_zero]
  rw [ht, map_neg, hd, map_add, hL, hR, add_zero, neg_zero]

end
end CT
