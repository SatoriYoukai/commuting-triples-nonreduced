import Mathlib

/-!
At a fixed endpoint, projection to the first velocity costs the dimension
of the conjugacy orbit of Y. Its kernel loses two further dimensions
inside the centralizer, by two trace tests.
-/

namespace CT

noncomputable section

variable {ι K : Type*} [Field K]
local notation "Mₑ" => Matrix ι ι K

variable {R : Type*} [CommRing R] [Algebra R K]

private theorem ep_map_mul [Fintype ι] (D : Derivation R K K) (A B : Mₑ) :
    (A * B).map D = A * B.map D + A.map D * B := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem ep_map_zero (R : Type*) [CommRing R] [Algebra R K] (A : Mₑ) :
    A.map (0 : Derivation R K K) = 0 := by
  ext i j
  rfl

private theorem ep_map_add (A : Mₑ) (D D' : Derivation R K K) :
    A.map (D + D') = A.map D + A.map D' := by
  ext i j
  rfl

private theorem ep_map_smul (A : Mₑ) (c : K) (D : Derivation R K K) :
    A.map (c • D) = c • A.map D := by
  ext i j
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- Velocities from infinitesimal conjugation and entrywise derivations
fixing Y and a chosen block projection E. -/
def endpointDirections (R : Type*) [CommRing R] [Algebra R K] (Y Z E : Mₑ) :
    Submodule K (Mₑ × Mₑ) where
  carrier := {x | ∃ (S : Mₑ) (D : Derivation R K K),
    Y.map D = 0 ∧ E.map D = 0 ∧ x.1 = S * Y - Y * S ∧ x.2 = S * Z - Z * S + Z.map D}
  zero_mem' := by
    refine ⟨0, 0, ep_map_zero R Y, ep_map_zero R E, ?_, ?_⟩
    · change (0 : Mₑ) = _
      rw [zero_mul, mul_zero, sub_self]
    · change (0 : Mₑ) = _
      rw [zero_mul, mul_zero, sub_self, ep_map_zero, add_zero]
  add_mem' := by
    rintro x y ⟨S, D, hDY, hDE, hx, hx'⟩ ⟨T, F, hFY, hFE, hy, hy'⟩
    refine ⟨S + T, D + F, ?_, ?_, ?_, ?_⟩
    · rw [ep_map_add, hDY, hFY, add_zero]
    · rw [ep_map_add, hDE, hFE, add_zero]
    · change x.1 + y.1 = _
      rw [hx, hy, add_mul, mul_add]
      abel
    · change x.2 + y.2 = _
      rw [hx', hy', add_mul, mul_add, ep_map_add]
      abel
  smul_mem' := by
    rintro c x ⟨S, D, hDY, hDE, hx, hx'⟩
    refine ⟨c • S, c • D, ?_, ?_, ?_, ?_⟩
    · rw [ep_map_smul, hDY, smul_zero]
    · rw [ep_map_smul, hDE, smul_zero]
    · change c • x.1 = _
      rw [hx, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
    · change c • x.2 = _
      rw [hx', smul_add, smul_sub, Matrix.smul_mul, Matrix.mul_smul, ep_map_smul]

theorem mem_endpointDirections (Y Z E : Mₑ) (x : Mₑ × Mₑ) :
    x ∈ endpointDirections R Y Z E ↔ ∃ (S : Mₑ) (D : Derivation R K K),
      Y.map D = 0 ∧ E.map D = 0 ∧
      x.1 = S * Y - Y * S ∧ x.2 = S * Z - Z * S + Z.map D := Iff.rfl

private def epComm (Y : Mₑ) : Mₑ →ₗ[K] Mₑ :=
  LinearMap.mulRight K Y - LinearMap.mulLeft K Y

private theorem ep_mem {Y A : Mₑ} :
    A ∈ LinearMap.ker (epComm Y) ↔ Commute A Y := by
  rw [LinearMap.mem_ker]
  change A * Y - Y * A = 0 ↔ A * Y = Y * A
  exact sub_eq_zero

private theorem ep_trace_zero {S Z : Mₑ} (hZ : IsNilpotent Z) (D : Derivation R K K) :
    (S * Z - Z * S + Z.map D).trace = 0 := by
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent hZ).eq_zero
  rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm S Z, sub_self, zero_add,
    ← AddMonoidHom.map_trace, ht, map_zero]

private theorem ep_trace_Z [CharZero K] {S Z : Mₑ} (hZ : IsNilpotent Z)
    (D : Derivation R K K) :
    (Z * (S * Z - Z * S + Z.map D)).trace = 0 := by
  have hZZ : IsNilpotent (Z * Z) := (Commute.refl Z).isNilpotent_mul_left hZ
  have hd := congrArg D (Matrix.isNilpotent_trace_of_isNilpotent hZZ).eq_zero
  rw [AddMonoidHom.map_trace, ep_map_mul, Matrix.trace_add,
    Matrix.trace_mul_comm (Z.map D) Z, ← two_mul, map_zero] at hd
  rw [mul_add, Matrix.trace_add, mul_sub, Matrix.trace_sub, Matrix.trace_mul_cycle' Z S Z,
    sub_self, zero_add]
  exact (mul_eq_zero.mp hd).resolve_left two_ne_zero

private theorem ep_trace_E {Y Z E S : Mₑ} (hEY : Commute E Y) (hSY : Commute S Y)
    (D : Derivation R K K) (hDE : E.map D = 0)
    (hrad : ∀ A : Mₑ, Commute A Y → (A * Z).trace = 0) :
    (E * (S * Z - Z * S + Z.map D)).trace = 0 := by
  have hd := congrArg D (hrad E hEY)
  rw [AddMonoidHom.map_trace, ep_map_mul, hDE, zero_mul, add_zero, map_zero] at hd
  have hs := hrad (E * S - S * E) ((hEY.mul_left hSY).sub_left (hSY.mul_left hEY))
  rw [sub_mul, Matrix.trace_sub, mul_assoc E S Z, mul_assoc S E Z,
    Matrix.trace_mul_comm S (E * Z), mul_assoc E Z S] at hs
  rw [mul_add, Matrix.trace_add, hd, add_zero, mul_sub, Matrix.trace_sub]
  exact hs

/-- Subtracting the trace part of T witnesses strict inclusion in the
trace-zero centralizer whenever the second test B separates T and I. -/
private theorem ep_second_test (C W : Submodule K Mₑ)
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

private theorem ep_fiber_bound [CharZero K] (Y Z E : Mₑ)
    (hYZ : Y * Z = Z * Y) (hZ : IsNilpotent Z) (hEY : E * Y = Y * E)
    (hEE : (E * E).trace = E.trace) (hE : E.trace ≠ 0) (hEI : (1 : Mₑ).trace ≠ E.trace)
    (W : Submodule K Mₑ)
    (hw : ∀ A ∈ W, ∃ (S : Mₑ) (D : Derivation R K K),
      Commute S Y ∧ Y.map D = 0 ∧ E.map D = 0 ∧ A = S * Z - Z * S + Z.map D) :
    Module.finrank K W + 2 ≤ Module.finrank K (LinearMap.ker (epComm Y)) := by
  let C := LinearMap.ker (epComm Y)
  let C₀ := C ⊓ LinearMap.ker (Matrix.traceLinearMap ι K K)
  have hI : (1 : Mₑ) ∈ C := ep_mem.mpr (Commute.one_left Y)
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
    obtain ⟨S, D, hS, hDY, _, rfl⟩ := hw A hA
    have hZY : Commute Z Y := hYZ.symm
    have hd := congrArg (fun T : Mₑ => T.map D) hYZ.symm
    rw [ep_map_mul, ep_map_mul, hDY, mul_zero, zero_add, zero_mul, add_zero] at hd
    exact ⟨ep_mem.mpr (((hS.mul_left hZY).sub_left (hZY.mul_left hS)).add_left hd),
      LinearMap.mem_ker.mpr (ep_trace_zero (S := S) hZ D)⟩
  have hwlt : W < C₀ := by
    by_cases hrad : ∀ A : Mₑ, Commute A Y → (A * Z).trace = 0
    · refine ep_second_test C W hw' hI E E (ep_mem.mpr hEY) ?_ ?_
      · intro A hA
        obtain ⟨S, D, hS, _, hDE, rfl⟩ := hw A hA
        exact ep_trace_E hEY hS D hDE hrad
      · rw [hEE, ← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr hEI) hE
    · push Not at hrad
      obtain ⟨T, hT, hTZ⟩ := hrad
      refine ep_second_test C W hw' hI Z T (ep_mem.mpr hT) ?_ ?_
      · intro A hA
        obtain ⟨S, D, _, _, _, rfl⟩ := hw A hA
        exact ep_trace_Z hZ D
      · rw [(Matrix.isNilpotent_trace_of_isNilpotent hZ).eq_zero, mul_zero, sub_zero,
          Matrix.trace_mul_comm Z T]
        exact mul_ne_zero hIn hTZ
  have h₁ := Submodule.finrank_lt_finrank_of_lt hwlt
  have h₂ := Submodule.finrank_lt_finrank_of_lt hC
  change Module.finrank K W + 2 ≤ Module.finrank K C
  omega

/-- Dimension bound at either endpoint, before adding translations. -/
theorem endpoint_bound (R : Type*) [CommRing R] [Algebra R K] [CharZero K]
    (Y Z E : Mₑ) (hYZ : Y * Z = Z * Y) (hZ : IsNilpotent Z) (hEY : E * Y = Y * E)
    (hEE : (E * E).trace = E.trace) (hE : E.trace ≠ 0) (hEI : (1 : Mₑ).trace ≠ E.trace) :
    Module.finrank K (endpointDirections R Y Z E) + 2 ≤ Fintype.card ι ^ 2 := by
  let V := endpointDirections R Y Z E
  let f := (LinearMap.fst K Mₑ Mₑ).domRestrict V
  let g := ((LinearMap.snd K Mₑ Mₑ).domRestrict V).domRestrict (LinearMap.ker f)
  have hf : LinearMap.range f ≤ LinearMap.range (epComm Y) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨S, _, _, _, hx, _⟩ := (mem_endpointDirections (R := R) Y Z E x.val).mp x.property
    exact ⟨S, hx.symm⟩
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ((LinearMap.mem_ker.mp x.property).trans
      (LinearMap.mem_ker.mp y.property).symm) h
  have hb : Module.finrank K (LinearMap.range g) + 2 ≤
      Module.finrank K (LinearMap.ker (epComm Y)) := by
    apply ep_fiber_bound (R := R) Y Z E hYZ hZ hEY hEE hE hEI
    rintro _ ⟨x, rfl⟩
    obtain ⟨S, D, hDY, hDE, hx, hx'⟩ :=
      (mem_endpointDirections (R := R) Y Z E x.val.val).mp x.val.property
    exact ⟨S, D, sub_eq_zero.mp (hx.symm.trans (LinearMap.mem_ker.mp x.property)),
      hDY, hDE, hx'⟩
  rw [LinearMap.finrank_range_of_inj hg] at hb
  have h₁ := Submodule.finrank_mono hf
  have h₂ := f.finrank_range_add_finrank_ker
  have h₃ := (epComm Y).finrank_range_add_finrank_ker
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← pow_two] at h₃
  change Module.finrank K V + 2 ≤ Fintype.card ι ^ 2
  omega

end

end CT
