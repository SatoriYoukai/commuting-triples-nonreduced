import Mathlib

/-!
# Derivations at the generic points of the commuting triple scheme

For a radical ideal, first-order solutions at a minimal prime kill every relation
at that prime.  In characteristic zero the resulting map to the dual numbers
extends along the fraction field to a section over the ambient field.
-/

noncomputable section

namespace CT

open TrivSqZeroExt

section Generic

variable {R K : Type*} [CommRing R] [Field K]

/-- The defining ideal and the prime have equal extensions to the local ring. -/
def LocalEquality (I P : Ideal R) (hP : P.IsPrime) : Prop :=
  letI : P.IsPrime := hP
  I.map (algebraMap R (Localization.AtPrime P)) =
    P.map (algebraMap R (Localization.AtPrime P))

/-- A radical ideal agrees with its minimal prime after localization there. -/
theorem localEquality_of_radical {I P : Ideal R} (hI : I.IsRadical)
    (hP : P ∈ I.minimalPrimes) : LocalEquality I P hP.isPrime := by
  have : P.IsPrime := hP.isPrime
  have e := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
    (Localization.AtPrime P) P I hP
  rw [← IsLocalization.map_radical P.primeCompl, hI.radical] at e
  exact e

theorem clear_minimal_prime {I P : Ideal R} {hp : P.IsPrime}
    (e : LocalEquality I P hp) {x : R} (hx : x ∈ P) :
    ∃ s ∉ P, s * x ∈ I := by
  have : P.IsPrime := hp
  change I.map (algebraMap R (Localization.AtPrime P)) =
    P.map (algebraMap R (Localization.AtPrime P)) at e
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl
    (Localization.AtPrime P) I x).mp
  rw [e]
  exact Ideal.mem_map_of_mem _ hx

/-- A dual-number evaluation killing the defining ideal kills all relations at
a minimal prime where the scheme is reduced. -/
theorem jet_kills_kernel {I : Ideal R} (f : R →+* K) (g : R →+* DualNumber K)
    (hP : RingHom.ker f ∈ I.minimalPrimes) (hI : LocalEquality I (RingHom.ker f) hP.isPrime)
    (hfg : ∀ x, fst (g x) = f x) (hg : I ≤ RingHom.ker g) :
    RingHom.ker f ≤ RingHom.ker g := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := clear_minimal_prime hI hx
  have hu : IsUnit (g s) := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, hfg]
    exact fun h => hs (RingHom.mem_ker.mpr h)
  apply RingHom.mem_ker.mpr
  apply hu.mul_right_inj.mp
  rw [mul_zero, ← map_mul]
  exact RingHom.mem_ker.mp (hg hsx)

/-- Extend a field-valued infinitesimal deformation along a field extension.
The two algebra structures below are deliberately induced by the given
deformation and its reduction. -/
private theorem lift_jet_field {E : Type*} [Field E] [CharZero K]
    (θ : E →+* DualNumber K) :
    ∃ σ : K →+* DualNumber K, (∀ z, fst (σ z) = z) ∧
      ∀ a, σ (fst (θ a)) = θ a := by
  let π := (fstHom K K K).toRingHom
  let : Algebra E K := (π.comp θ).toAlgebra
  let : Algebra E (DualNumber K) := θ.toAlgebra
  have : CharZero E := RingHom.charZero (π.comp θ)
  have : Algebra.FormallySmooth E K := by
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis E K
    have := ht.isAlgebraic_field
    exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable ht.1
  let p : DualNumber K →ₐ[E] K := { π with commutes' := fun _ => rfl }
  have hp : Function.Surjective p := fun z => ⟨(z, 0), rfl⟩
  have hp' : IsNilpotent (RingHom.ker p) := ⟨2, kerIdeal_sq K K⟩
  let a := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id E K) p hp hp'
  refine ⟨a.toRingHom, ?_, ?_⟩
  · exact fun z => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id E K) p hp hp' z
  · exact fun z => a.commutes z

/-- Passage from the coordinate domain to its fraction field. -/
private theorem lift_jet [CharZero K] (f : R →+* K) (g : R →+* DualNumber K)
    (hfg : ∀ x, fst (g x) = f x) (hg : RingHom.ker f ≤ RingHom.ker g) :
    ∃ σ : K →+* DualNumber K, (∀ z, fst (σ z) = z) ∧ ∀ x, σ (f x) = g x := by
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  let B := R ⧸ P
  let b : B →+* DualNumber K :=
    Ideal.Quotient.lift P g (fun _ hx => RingHom.mem_ker.mp (hg hx))
  have hu : ∀ z : nonZeroDivisors B, IsUnit (b z) := by
    rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := P) z
    apply isUnit_iff_isUnit_fst.mpr
    apply isUnit_iff_ne_zero.mpr
    change fst (g x) ≠ 0
    rw [hfg]
    exact fun e => (mem_nonZeroDivisors_iff_ne_zero.mp hz)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr e))
  let θ : FractionRing B →+* DualNumber K := IsLocalization.lift hu
  obtain ⟨σ, hσ, hθ⟩ := lift_jet_field θ
  refine ⟨σ, hσ, fun x => ?_⟩
  have he : θ (algebraMap B (FractionRing B) (Ideal.Quotient.mk P x)) = g x :=
    IsLocalization.lift_eq hu _
  simpa only [he, hfg] using hθ (algebraMap B (FractionRing B) (Ideal.Quotient.mk P x))

/-- All first-order solutions at a generic point of a generically reduced affine scheme
over the complex numbers are induced by derivations of the ambient field. -/
theorem jet_derivation [Algebra ℂ R] [Algebra ℂ K] {I : Ideal R}
    (f : R →ₐ[ℂ] K) (g : R →ₐ[ℂ] DualNumber K)
    (hP : RingHom.ker f ∈ I.minimalPrimes) (hI : LocalEquality I (RingHom.ker f) hP.isPrime)
    (hfg : ∀ x, fst (g x) = f x) (hg : I ≤ RingHom.ker g) :
    ∃ D : Derivation ℂ K K, ∀ x, D (f x) = snd (g x) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hk := jet_kills_kernel f.toRingHom g.toRingHom hP hI hfg hg
  obtain ⟨σ, hσ, hs⟩ := lift_jet f.toRingHom g.toRingHom hfg hk
  change ∀ x, σ (f x) = g x at hs
  let a : K →ₐ[ℂ] DualNumber K := { σ with
    commutes' := by
      intro c
      change σ (algebraMap ℂ K c) = algebraMap ℂ (DualNumber K) c
      rw [← f.commutes c, hs, g.commutes] }
  let d : K →ₗ[ℂ] K := {
    toFun := fun z => snd (a z)
    map_add' := fun x y => by rw [map_add, snd_add]
    map_smul' := fun c z => by simp only [map_smul, snd_smul, RingHom.id_apply] }
  have hd : ∀ x y : K, d (x * y) = x • d y + y • d x := by
    intro x y
    change snd (σ (x * y)) = x * snd (σ y) + y * snd (σ x)
    rw [map_mul, DualNumber.snd_mul, hσ, hσ, mul_comm _ y]
  refine ⟨Derivation.mk' d hd, fun x => ?_⟩
  exact congrArg snd (hs x)

end Generic

/-- The three generic matrices, indexed cyclically by 0, 1, 2. -/
abbrev TripleMat (n : ℕ) (K : Type*) := Fin 3 → Matrix (Fin n) (Fin n) K

abbrev TripleRing (n : ℕ) := MvPolynomial (Fin 3 × Fin n × Fin n) ℂ

variable {n : ℕ}

/-- Entry (i,j) of the cyclic commutator numbered s. -/
def tripleGen (s : Fin 3) (i j : Fin n) : TripleRing n :=
  (∑ t : Fin n, MvPolynomial.X (s, i, t) * MvPolynomial.X (s + 1, t, j)) -
  (∑ t : Fin n, MvPolynomial.X (s + 1, i, t) * MvPolynomial.X (s, t, j))

/-- The ideal generated by the entries of [X,Y], [Y,Z] and [Z,X]. -/
def tripleIdeal (n : ℕ) : Ideal (TripleRing n) :=
  Ideal.span (Set.range fun u : Fin 3 × Fin n × Fin n => tripleGen u.1 u.2.1 u.2.2)

section Evaluation

variable {B : Type*} [CommRing B] [Algebra ℂ B]

def tripleEval (A : TripleMat n B) : TripleRing n →ₐ[ℂ] B :=
  MvPolynomial.aeval fun u => A u.1 u.2.1 u.2.2

@[simp] theorem tripleEval_X (A : TripleMat n B) (s : Fin 3) (i j : Fin n) :
    tripleEval A (MvPolynomial.X (s, i, j)) = A s i j :=
  MvPolynomial.aeval_X _ _

theorem tripleEval_gen (A : TripleMat n B) (s : Fin 3) (i j : Fin n) :
    tripleEval A (tripleGen s i j) =
      (A s * A (s + 1)) i j - (A (s + 1) * A s) i j := by
  simp only [tripleGen, map_sub, map_sum, map_mul, tripleEval_X, Matrix.mul_apply]

theorem tripleIdeal_le_ker_iff (A : TripleMat n B) :
    tripleIdeal n ≤ RingHom.ker (tripleEval A) ↔
      ∀ s : Fin 3, A s * A (s + 1) = A (s + 1) * A s := by
  rw [tripleIdeal, Ideal.span_le]
  constructor
  · intro h s
    ext i j
    have hh : tripleGen s i j ∈ RingHom.ker (tripleEval A) :=
      h (Set.mem_range.mpr ⟨(s, i, j), rfl⟩)
    rwa [RingHom.mem_ker, tripleEval_gen, sub_eq_zero] at hh
  · rintro h _ ⟨⟨s, i, j⟩, rfl⟩
    change tripleGen s i j ∈ RingHom.ker (tripleEval A)
    rw [RingHom.mem_ker, tripleEval_gen, sub_eq_zero, h s]

end Evaluation

set_option maxHeartbeats 500000 in
/-- The tangent equations of all three commutators at a minimal prime,
under the local equality hypothesis, produce an actual complex-linear derivation
of the ambient field with the prescribed values on every matrix entry. -/
theorem tangent_derivation_local {K : Type*} [Field K] [Algebra ℂ K]
    (A V : TripleMat n K)
    (hP : RingHom.ker (tripleEval A) ∈ (tripleIdeal n).minimalPrimes)
    (hI : LocalEquality (tripleIdeal n) (RingHom.ker (tripleEval A)) hP.isPrime)
    (hV : ∀ s : Fin 3, V s * A (s + 1) + A s * V (s + 1) =
      V (s + 1) * A s + A (s + 1) * V s) :
    ∃ D : Derivation ℂ K K, ∀ s i j, D (A s i j) = V s i j := by
  have hc := (tripleIdeal_le_ker_iff A).mp hP.le
  let W : TripleMat n (DualNumber K) := fun s => Matrix.of fun i j => (A s i j, V s i j)
  have hw₁ (s i j) : fst (W s i j) = A s i j := rfl
  have hw₂ (s i j) : snd (W s i j) = V s i j := rfl
  have hfg : (fstHom ℂ K K).comp (tripleEval W) = tripleEval A := by
    apply MvPolynomial.algHom_ext
    rintro ⟨s, i, j⟩
    rw [AlgHom.comp_apply, tripleEval_X, tripleEval_X]
    rfl
  have hg : tripleIdeal n ≤ RingHom.ker (tripleEval W) := by
    apply (tripleIdeal_le_ker_iff W).mpr
    intro s
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · simpa only [Matrix.mul_apply, fst_sum, fst_mul, hw₁]
        using congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) (hc s)
    · have hv : A s * V (s + 1) + V s * A (s + 1) =
          A (s + 1) * V s + V (s + 1) * A s :=
        (add_comm _ _).trans ((hV s).trans (add_comm _ _))
      simpa only [Matrix.mul_apply, Matrix.add_apply, snd_sum,
        DualNumber.snd_mul, hw₁, hw₂, Finset.sum_add_distrib]
        using congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) hv
  obtain ⟨D, hD⟩ := jet_derivation (tripleEval A) (tripleEval W) hP hI
    (fun x => AlgHom.congr_fun hfg x) hg
  refine ⟨D, fun s i j => ?_⟩
  simpa only [tripleEval_X, hw₂] using hD (MvPolynomial.X (s, i, j))

/-- Global radicality implies the tangent-derivation criterion at every
generic point of every irreducible component. -/
theorem tangent_derivation {K : Type*} [Field K] [Algebra ℂ K]
    (A V : TripleMat n K)
    (hI : (tripleIdeal n).IsRadical)
    (hP : RingHom.ker (tripleEval A) ∈ (tripleIdeal n).minimalPrimes)
    (hV : ∀ s : Fin 3, V s * A (s + 1) + A s * V (s + 1) =
      V (s + 1) * A s + A (s + 1) * V s) :
    ∃ D : Derivation ℂ K K, ∀ s i j, D (A s i j) = V s i j :=
  tangent_derivation_local A V hP (localEquality_of_radical hI hP) hV

end CT
