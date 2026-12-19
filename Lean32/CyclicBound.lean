import Joint

noncomputable section
namespace CT

open scoped Matrix

variable {K : Type*} [Field K] {n r : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) K

/- An invariant subspace containing a vector whose orbit has maximal
   nilpotence length must be the whole space. -/
private theorem invariant_top_of_chain {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) (hT : IsNilpotent T)
    (d : ℕ) (hd : d + 1 = Module.finrank K V) (v : V) (hv : (T ^ d) v ≠ 0)
    (P : Submodule K V) (hp : v ∈ P) (hs : ∀ x ∈ P, T x ∈ P) : P = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) (le_of_not_gt ?_)
  intro hlt
  let U : Module.End K P := T.restrict hs
  have hcomp : T.comp P.subtype = P.subtype.comp U := rfl
  obtain ⟨k, hk⟩ := hT
  have hU : U ^ k = 0 :=
    Module.End.submodule_pow_eq_zero_of_pow_eq_zero hcomp hk
  let w : P := ⟨v, hp⟩
  have hw : w ∈ LinearMap.ker (U ^ k) := by
    simp only [hU, LinearMap.mem_ker, LinearMap.zero_apply]
  have hw' : (U ^ Module.finrank K P) w = 0 :=
    LinearMap.mem_ker.mp (Module.End.ker_pow_le_ker_pow_finrank U k hw)
  have hz : (U ^ d) w = 0 :=
    Module.End.pow_map_zero_of_le (by omega) hw'
  apply hv
  change ((T ^ d).comp P.subtype) w = 0
  rw [Module.End.commute_pow_left_of_commute hcomp, LinearMap.comp_apply, hz, map_zero]

/- The endpoint projection intertwines Y with its compression. -/
private theorem cyclic_endpoint_nilpotent (X Y Q : M)
    (ip : Matrix (Fin n) (Fin r) K) (pp : Matrix (Fin r) (Fin n) K)
    (hY : IsNilpotent Y) (hXY : X * Y = Y * X) (hQ : X * Q * X = X)
    (hi : ip * pp = 1 - X * Q) (hp : pp * ip = 1) :
    IsNilpotent (pp * Y * ip).toLin' := by
  have hpx : pp * X = 0 := by
    have hz : (ip * pp) * X = 0 := by
      rw [hi, Matrix.sub_mul, Matrix.one_mul, hQ, sub_self]
    have h := congrArg (fun Z => pp * Z) hz
    simpa only [← Matrix.mul_assoc, hp, Matrix.one_mul, Matrix.mul_zero] using h
  have hstep : (pp * Y * ip) * pp = pp * Y := by
    rw [Matrix.mul_assoc (pp * Y), hi, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc (pp * Y), Matrix.mul_assoc pp Y X, ← hXY,
      ← Matrix.mul_assoc pp X Y, hpx, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hpow (k : ℕ) : (pp * Y * ip) ^ k * pp = pp * Y ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, hstep, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, ← pow_succ]
  obtain ⟨k, hk⟩ := hY
  have hzero : (pp * Y * ip) ^ k = 0 := by
    calc
      _ = ((pp * Y * ip) ^ k * pp) * ip := by
        rw [Matrix.mul_assoc ((pp * Y * ip) ^ k) pp ip, hp, Matrix.mul_one]
      _ = 0 := by rw [hpow, hk, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨k, by rw [← Matrix.toLin'_pow, hzero, map_zero]⟩

/-- If the induced nilpotent Y on the cokernel of X has a single block,
evaluation at a lift of a cyclic vector embeds the joint centralizer into Kⁿ. -/
theorem finrank_jointCentralizer_le_of_cyclic (X Y Q : M)
    (ip : Matrix (Fin n) (Fin r) K) (pp : Matrix (Fin r) (Fin n) K)
    (hX : IsNilpotent X) (hY : IsNilpotent Y) (hXY : X * Y = Y * X)
    (hQ : X * Q * X = X) (hi : ip * pp = 1 - X * Q) (hp : pp * ip = 1)
    (hr : 0 < r) (hreg : (pp * Y * ip) ^ (r - 1) ≠ 0) :
    Module.finrank K (jointCentralizer K X Y) ≤ n := by
  have hT := cyclic_endpoint_nilpotent X Y Q ip pp hY hXY hQ hi hp
  have hex : ∃ v : Fin r → K, ((pp * Y * ip).toLin' ^ (r - 1)) v ≠ 0 := by
    by_contra! h
    apply hreg
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_pow, map_zero]
    exact LinearMap.ext h
  obtain ⟨v, hv⟩ := hex
  -- If A kills the image of X, A factors through the endpoint space.
  have base (A : M) (hAX : A * X = 0) (hAY : A * Y = Y * A)
      (hAv : A *ᵥ (ip *ᵥ v) = 0) : A = 0 := by
    have hfac : A * ip * pp = A := by
      rw [Matrix.mul_assoc, hi, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, hAX, Matrix.zero_mul, sub_zero]
    have hint : A * ip * (pp * Y * ip) = Y * (A * ip) := by
      rw [← Matrix.mul_assoc (A * ip) (pp * Y) ip, ← Matrix.mul_assoc (A * ip) pp Y,
        hfac, hAY, Matrix.mul_assoc]
    have hker : LinearMap.ker (A * ip).toLin' = ⊤ := by
      refine invariant_top_of_chain _ hT (r - 1) ?_ v hv _ ?_ ?_
      · rw [Module.finrank_pi, Fintype.card_fin, Nat.sub_add_cancel hr]
      · rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
        exact hAv
      · intro x hx
        rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply,
          Matrix.mulVec_mulVec, hint, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    have hzero : A * ip = 0 := by
      apply Matrix.toLin'.injective
      rw [LinearMap.ker_eq_top.mp hker, map_zero]
    exact hfac.symm.trans (by rw [hzero, Matrix.zero_mul])
  -- Descend from X^m A = 0 to A = 0, applying the preceding case at each step.
  have descend (m : ℕ) (A : M) (hAX : A * X = X * A) (hAY : A * Y = Y * A)
      (hAv : A *ᵥ (ip *ᵥ v) = 0) (hm : X ^ m * A = 0) : A = 0 := by
    induction m generalizing A with
    | zero => simpa using hm
    | succ m ih =>
      have hXA : X * A = 0 := by
        apply ih (X * A)
        · rw [mul_assoc, hAX]
        · rw [mul_assoc, hAY, ← mul_assoc, hXY, mul_assoc]
        · rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
        · rw [← mul_assoc, ← pow_succ, hm]
      exact base A (hAX.trans hXA) hAY hAv
  let ev : jointCentralizer K X Y →ₗ[K] (Fin n → K) :=
    { toFun := fun A => A.val *ᵥ (ip *ᵥ v)
      map_add' := fun A B => Matrix.add_mulVec A.val B.val _
      map_smul' := fun c A => Matrix.smul_mulVec c A.val _ }
  have hinj : Function.Injective ev := by
    refine (injective_iff_map_eq_zero ev).mpr ?_
    intro A hA
    obtain ⟨m, hm⟩ := hX
    obtain ⟨hAX, hAY⟩ := (mem_jointCentralizer K X Y A.val).mp A.property
    exact Subtype.ext (descend m A.val hAX hAY hA (by rw [hm, zero_mul]))
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hinj

end CT
end
