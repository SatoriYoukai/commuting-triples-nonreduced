import InnerNil

/-!
Dimension of the infinitesimal conjugation and derivation directions
of a commuting nilpotent pair in an arbitrary basis. In the fiber
where the first velocity vanishes, the combined derivation preserves
the centralizer and differentiates both trace tests.
-/

namespace CT

noncomputable section

variable {ι K : Type*} [Field K]
local notation "Mₑ" => Matrix ι ι K

variable {R : Type*} [CommRing R] [Algebra R K]

private theorem anyep_map_zero (R : Type*) [CommRing R] [Algebra R K] (A : Mₑ) :
    A.map (0 : Derivation R K K) = 0 := by
  ext i j
  rfl

private theorem anyep_map_add (A : Mₑ) (D D' : Derivation R K K) :
    A.map (D + D') = A.map D + A.map D' := by
  ext i j
  rfl

private theorem anyep_map_smul (A : Mₑ) (c : K) (D : Derivation R K K) :
    A.map (c • D) = c • A.map D := by
  ext i j
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- The possible velocities of an ordered pair in arbitrary coordinates. -/
def endpointDirections' (R : Type*) [CommRing R] [Algebra R K] (Y Z : Mₑ) :
    Submodule K (Mₑ × Mₑ) where
  carrier := {x | ∃ (S : Mₑ) (D : Derivation R K K),
    x.1 = S * Y - Y * S + Y.map D ∧ x.2 = S * Z - Z * S + Z.map D}
  zero_mem' := by
    refine ⟨0, 0, ?_, ?_⟩
    all_goals
      change (0 : Mₑ) = _
      rw [zero_mul, mul_zero, sub_self, anyep_map_zero, add_zero]
  add_mem' := by
    rintro x y ⟨S, D, hx, hx'⟩ ⟨T, F, hy, hy'⟩
    refine ⟨S + T, D + F, ?_, ?_⟩
    · change x.1 + y.1 = _
      rw [hx, hy, add_mul, mul_add, anyep_map_add]
      abel
    · change x.2 + y.2 = _
      rw [hx', hy', add_mul, mul_add, anyep_map_add]
      abel
  smul_mem' := by
    rintro c x ⟨S, D, hx, hx'⟩
    refine ⟨c • S, c • D, ?_, ?_⟩
    · change c • x.1 = _
      rw [hx, smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul, anyep_map_smul]
    · change c • x.2 = _
      rw [hx', smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul, anyep_map_smul]

theorem mem_endpointDirections' (Y Z : Mₑ) (x : Mₑ × Mₑ) :
    x ∈ endpointDirections' R Y Z ↔ ∃ (S : Mₑ) (D : Derivation R K K),
      x.1 = S * Y - Y * S + Y.map D ∧ x.2 = S * Z - Z * S + Z.map D := Iff.rfl

private def anyepComm (Y : Mₑ) : Mₑ →ₗ[K] Mₑ :=
  LinearMap.mulRight K Y - LinearMap.mulLeft K Y

private theorem anyep_mem {Y A : Mₑ} :
    A ∈ LinearMap.ker (anyepComm Y) ↔ Commute A Y := by
  rw [LinearMap.mem_ker]
  change A * Y - Y * A = 0 ↔ A * Y = Y * A
  exact sub_eq_zero

private def epDelta (S : Mₑ) (D : Derivation R K K) (A : Mₑ) : Mₑ :=
  S * A - A * S + A.map D

private theorem epDelta_mul (S : Mₑ) (D : Derivation R K K) (A B : Mₑ) :
    epDelta S D (A * B) = A * epDelta S D B + epDelta S D A * B := by
  unfold epDelta
  rw [block_map_mul]
  noncomm_ring

omit [DecidableEq ι] in
private theorem epDelta_trace (S : Mₑ) (D : Derivation R K K) (A : Mₑ) :
    (epDelta S D A).trace = D A.trace := by
  rw [epDelta, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm S A, sub_self,
    zero_add, AddMonoidHom.map_trace]

private theorem epDelta_comm {S Y A : Mₑ} {D : Derivation R K K} (hy : epDelta S D Y = 0)
    (hc : Commute A Y) : Commute (epDelta S D A) Y := by
  have h := congrArg (epDelta S D) hc.eq
  rw [epDelta_mul, epDelta_mul, hy, mul_zero, zero_add, zero_mul, add_zero] at h
  exact h

private theorem anyep_trace_Z [CharZero K] {S Z : Mₑ} (hZ : IsNilpotent Z)
    (D : Derivation R K K) :
    (Z * epDelta S D Z).trace = 0 := by
  have hZZ : IsNilpotent (Z * Z) := (Commute.refl Z).isNilpotent_mul_left hZ
  have hd := epDelta_trace S D (Z * Z)
  rw [epDelta_mul, Matrix.trace_add, Matrix.trace_mul_comm (epDelta S D Z) Z,
    ← two_mul, (Matrix.isNilpotent_trace_of_isNilpotent hZZ).eq_zero, map_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_left two_ne_zero

private theorem anyep_trace_E {Y Z E S : Mₑ} {D : Derivation R K K}
    (hEY : Commute E Y) (hy : epDelta S D Y = 0)
    (hrad : ∀ A : Mₑ, Commute A Y → (A * Z).trace = 0) :
    (E * epDelta S D Z).trace = 0 := by
  have hd := epDelta_trace S D (E * Z)
  rw [epDelta_mul, Matrix.trace_add, hrad _ (epDelta_comm hy hEY), add_zero,
    hrad E hEY, map_zero] at hd
  exact hd

/-- Subtracting the trace part of T witnesses strict inclusion in the
trace-zero centralizer whenever the second test B separates T and I. -/
private theorem anyep_second_test (C W : Submodule K Mₑ)
    (hle : W ≤ C ⊓ LinearMap.ker (Matrix.traceLinearMap ι K K))
    (hI : (1 : Mₑ) ∈ C) (B T : Mₑ) (hT : T ∈ C)
    (htest : ∀ A ∈ W, (B * A).trace = 0)
    (hne : (1 : Mₑ).trace * (B * T).trace - T.trace * B.trace ≠ 0) :
    W < C ⊓ LinearMap.ker (Matrix.traceLinearMap ι K K) := by
  refine lt_of_le_not_ge hle ?_
  intro h
  let U := (1 : Mₑ).trace • T - T.trace • (1 : Mₑ)
  have hu : U ∈ C := C.sub_mem (C.smul_mem _ hT) (C.smul_mem _ hI)
  have hu' : U ∈ LinearMap.ker (Matrix.traceLinearMap ι K K) := by
    rw [LinearMap.mem_ker]
    change U.trace = 0
    dsimp only [U]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  have ht := htest U (h ⟨hu, hu'⟩)
  dsimp only [U] at ht
  rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at ht
  exact hne ht

private theorem anyep_fiber_bound [CharZero K] (Y Z E : Mₑ)
    (hYZ : Y * Z = Z * Y) (hZ : IsNilpotent Z) (hEY : E * Y = Y * E)
    (hEE : (E * E).trace = E.trace) (hE : E.trace ≠ 0) (hEI : (1 : Mₑ).trace ≠ E.trace)
    (W : Submodule K Mₑ)
    (hw : ∀ A ∈ W, ∃ (S : Mₑ) (D : Derivation R K K),
      epDelta S D Y = 0 ∧ A = epDelta S D Z) :
    Module.finrank K W + 2 ≤ Module.finrank K (LinearMap.ker (anyepComm Y)) := by
  let C := LinearMap.ker (anyepComm Y)
  let C₀ := C ⊓ LinearMap.ker (Matrix.traceLinearMap ι K K)
  have hI : (1 : Mₑ) ∈ C := anyep_mem.mpr (Commute.one_left Y)
  have hIn : (1 : Mₑ).trace ≠ 0 := by
    cases isEmpty_or_nonempty ι with
    | inl h => exact (hE (Matrix.trace_eq_zero_of_isEmpty E)).elim
    | inr h => rw [Matrix.trace_one]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hC : C₀ < C := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    exact hIn (LinearMap.mem_ker.mp (h hI).2)
  have hw' : W ≤ C₀ := by
    intro A hA
    obtain ⟨S, D, hy, rfl⟩ := hw A hA
    refine ⟨anyep_mem.mpr (epDelta_comm hy hYZ.symm), LinearMap.mem_ker.mpr ?_⟩
    change (epDelta S D Z).trace = 0
    rw [epDelta_trace, (Matrix.isNilpotent_trace_of_isNilpotent hZ).eq_zero, map_zero]
  have hwlt : W < C₀ := by
    by_cases hrad : ∀ A : Mₑ, Commute A Y → (A * Z).trace = 0
    · refine anyep_second_test C W hw' hI E E (anyep_mem.mpr hEY) ?_ ?_
      · intro A hA
        obtain ⟨S, D, hy, rfl⟩ := hw A hA
        exact anyep_trace_E hEY hy hrad
      · rw [hEE, ← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr hEI) hE
    · push Not at hrad
      obtain ⟨T, hT, hTZ⟩ := hrad
      refine anyep_second_test C W hw' hI Z T (anyep_mem.mpr hT) ?_ ?_
      · intro A hA
        obtain ⟨S, D, _, rfl⟩ := hw A hA
        exact anyep_trace_Z hZ D
      · rw [(Matrix.isNilpotent_trace_of_isNilpotent hZ).eq_zero, mul_zero, sub_zero,
          Matrix.trace_mul_comm Z T]
        exact mul_ne_zero hIn hTZ
  have h₁ := Submodule.finrank_lt_finrank_of_lt hwlt
  have h₂ := Submodule.finrank_lt_finrank_of_lt hC
  change Module.finrank K W + 2 ≤ Module.finrank K C
  omega

/-- Extract the exact nilpotency index in the noncyclic branch. -/
theorem small_index_of_power {r : ℕ} (A : Matrix (Fin r) (Fin r) K) (hr : 0 < r)
    (h : A ^ (r - 1) = 0) :
    ∃ m : ℕ, m + 1 < r ∧ A ^ (m + 1) = 0 ∧ A ^ m ≠ 0 := by
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hn : IsNilpotent A := ⟨r - 1, h⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pos_nilpotencyClass_iff.mpr hn).ne'
  obtain ⟨hz, hne⟩ := nilpotencyClass_eq_succ_iff.mp hm
  refine ⟨m, ?_, hz, hne⟩
  by_contra! hle
  exact hne (pow_eq_zero_of_le (by omega : r - 1 ≤ m) h)

/-- Both endpoint velocities together have dimension at most r² − 2
when the nilpotency index of Y is strictly smaller than r. -/
theorem endpoint_bound' (R : Type*) [CommRing R] [Algebra R K] [CharZero K]
    (Y Z : Mₑ) (hYZ : Y * Z = Z * Y) (hZ : IsNilpotent Z)
    (m : ℕ) (hm : m + 1 < Fintype.card ι) (hzero : Y ^ (m + 1) = 0) (hne : Y ^ m ≠ 0) :
    Module.finrank K (endpointDirections' R Y Z) + 2 ≤ Fintype.card ι ^ 2 := by
  obtain ⟨E, hEY, hEE, hE, hEI, _⟩ := endpoint_block_test R Y m hm hzero hne
  let V := endpointDirections' R Y Z
  let f := (LinearMap.fst K Mₑ Mₑ).domRestrict V
  let g := ((LinearMap.snd K Mₑ Mₑ).domRestrict V).domRestrict (LinearMap.ker f)
  have hf : LinearMap.range f ≤ LinearMap.range (anyepComm Y) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨S, D, hx, _⟩ := (mem_endpointDirections' (R := R) Y Z x.val).mp x.property
    obtain ⟨T, hT⟩ := nilpotent_map_inner D Y ⟨m + 1, hzero⟩
    refine ⟨S + T, ?_⟩
    change (S + T) * Y - Y * (S + T) = x.val.1
    rw [hx, hT, add_mul, mul_add]
    abel
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ((LinearMap.mem_ker.mp x.property).trans
      (LinearMap.mem_ker.mp y.property).symm) h
  have hb : Module.finrank K (LinearMap.range g) + 2 ≤
      Module.finrank K (LinearMap.ker (anyepComm Y)) := by
    apply anyep_fiber_bound (R := R) Y Z E hYZ hZ hEY hEE hE hEI
    rintro _ ⟨x, rfl⟩
    obtain ⟨S, D, hx, hx'⟩ :=
      (mem_endpointDirections' (R := R) Y Z x.val.val).mp x.val.property
    exact ⟨S, D, hx.symm.trans (LinearMap.mem_ker.mp x.property), hx'⟩
  rw [LinearMap.finrank_range_of_inj hg] at hb
  have h₁ := Submodule.finrank_mono hf
  have h₂ := f.finrank_range_add_finrank_ker
  have h₃ := (anyepComm Y).finrank_range_add_finrank_ker
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← pow_two] at h₃
  change Module.finrank K V + 2 ≤ Fintype.card ι ^ 2
  omega

end

end CT
