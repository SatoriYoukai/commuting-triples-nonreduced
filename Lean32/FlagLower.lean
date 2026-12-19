import FlagMaps

/-!
# Lifting independent matrix entries to a generic point

A specialization of an affine scheme can only lose algebraic independence.
At the generic point of any component through the specialization, arbitrary
values on the surviving independent entries extend to a complex derivation.
This argument uses no reducedness assumption on the commuting scheme.
-/

noncomputable section
namespace CT
open Module TrivSqZeroExt

variable {n m : ℕ}

private theorem flag_prescribe {K : Type} [Field K] [Algebra ℂ K]
    (x : Fin m → K) (hx : AlgebraicIndependent ℂ x) (v : Fin m → K) :
    ∃ D : Derivation ℂ K K, ∀ i, D (x i) = v i := by
  let f : MvPolynomial (Fin m) ℂ →ₐ[ℂ] K := MvPolynomial.aeval x
  let w : Fin m → DualNumber K := fun i => (x i, v i)
  let g : MvPolynomial (Fin m) ℂ →ₐ[ℂ] DualNumber K := MvPolynomial.aeval w
  have hg (i : Fin m) : g (MvPolynomial.X i) = w i := MvPolynomial.aeval_X w i
  have hp : RingHom.ker f ∈ (⊥ : Ideal (MvPolynomial (Fin m) ℂ)).minimalPrimes := by
    have hz : RingHom.ker f = ⊥ := algebraicIndependent_iff_ker_eq_bot.mp hx
    rw [hz]
    exact ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ h _ => h.2⟩
  have he : (fstHom ℂ K K).comp g = f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, hg]
    simp only [f, MvPolynomial.aeval_X]
    rfl
  obtain ⟨D, hd⟩ := jet_derivation f g hp
    (localEquality_of_radical Ideal.isRadical_bot hp) (fun p => AlgHom.congr_fun he p) bot_le
  refine ⟨D, fun i => ?_⟩
  have hv := hd (MvPolynomial.X i)
  have hw : snd (w i) = v i := rfl
  have hf : f (MvPolynomial.X i) = x i := MvPolynomial.aeval_X x i
  rw [hg, hf, hw] at hv
  exact hv

def flagEntries {K : Type} (T : TripleMat n K) (u : Fin 3 × Fin n × Fin n) :=
  T u.1 u.2.1 u.2.2

/-- Coordinate restriction from the derivative image onto the independent entries
is surjective, even if the derivation space itself has infinite dimension. -/
theorem flag_dT_lower {K : Type} [Field K] [Algebra ℂ K]
    (T : TripleMat n K) (f : Fin m → Fin 3 × Fin n × Fin n)
    (hf : AlgebraicIndependent ℂ (flagEntries T ∘ f)) :
    m ≤ finrank K (LinearMap.range (flagDT T)) := by
  let π : LinearMap.range (flagDT T) →ₗ[K] (Fin m → K) :=
    { toFun := fun V => flagEntries V.1 ∘ f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : Function.Surjective π := by
    intro v
    obtain ⟨D, hd⟩ := flag_prescribe _ hf v
    exact ⟨⟨flagDT T D, D, rfl⟩, funext hd⟩
  simpa only [finrank_pi, Fintype.card_fin] using LinearMap.finrank_le_finrank_of_surjective hs

private theorem flag_point {C : Prop} (P : Ideal (TripleRing n)) (hp : P.IsPrime)
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K] [CharZero K] [IsAlgClosed K]
      (T : TripleMat n K), RingHom.ker (tripleEval T) = P → C) : C := by
  let : P.IsPrime := hp
  let B := TripleRing n ⧸ P
  let F := FractionRing B
  let K := AlgebraicClosure F
  let e : B →+* K := (algebraMap F K).comp (algebraMap B F)
  have hinj : Function.Injective e :=
    (algebraMap F K).injective.comp (IsFractionRing.injective B F)
  let q : TripleRing n →+* K := e.comp (Ideal.Quotient.mk P)
  let : Algebra ℂ K := (q.comp (algebraMap ℂ (TripleRing n))).toAlgebra
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let φ : TripleRing n →ₐ[ℂ] K := { q with commutes' := fun _ => rfl }
  let T : TripleMat n K := fun s => Matrix.of fun i j => φ (MvPolynomial.X (s, i, j))
  have he : tripleEval T = φ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨s, i, j⟩
    rw [tripleEval_X]
    rfl
  apply h K T
  rw [he]
  ext p
  rw [RingHom.mem_ker]
  change e (Ideal.Quotient.mk P p) = 0 ↔ p ∈ P
  rw [map_eq_zero_iff e hinj, Ideal.Quotient.eq_zero_iff_mem]

/-- A bound at the generic points bounds the number of algebraically independent
matrix entries at every commuting triple, over every extension. -/
theorem flag_specialization_bound {L : Type} [Field L] [Algebra ℂ L]
    (A : TripleMat n L) (ha : tripleIdeal n ≤ RingHom.ker (tripleEval A))
    (f : Fin m → Fin 3 × Fin n × Fin n)
    (hf : AlgebraicIndependent ℂ (flagEntries A ∘ f))
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K] [CharZero K] [IsAlgClosed K]
      (T : TripleMat n K), RingHom.ker (tripleEval T) ∈ (tripleIdeal n).minimalPrimes →
      finrank K (LinearMap.range (flagDT T)) ≤ n ^ 2 + 2 * n) :
    m ≤ n ^ 2 + 2 * n := by
  let : (RingHom.ker (tripleEval A)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hp, hpa⟩ := Ideal.exists_minimalPrimes_le ha
  apply flag_point P hp.isPrime
  intro K _ _ _ _ T he
  have ht : RingHom.ker (tripleEval T) ∈ (tripleIdeal n).minimalPrimes := he.symm ▸ hp
  have hle : RingHom.ker (tripleEval T) ≤ RingHom.ker (tripleEval A) := he.le.trans hpa
  refine le_trans (flag_dT_lower T f ?_) (h K T ht)
  apply algebraicIndependent_iff.mpr
  intro p hzero
  apply hf.eq_zero_of_aeval_eq_zero
  rw [← MvPolynomial.aeval_rename] at hzero ⊢
  exact RingHom.mem_ker.mp (hle (RingHom.mem_ker.mpr hzero))

end CT
end
