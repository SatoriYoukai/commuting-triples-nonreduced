import Mathlib

noncomputable section
namespace CT

open Module

variable {K : Type*} [Field K] {n r : ℕ}

private theorem splitFrameProjection {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (P : V →ₗ[K] V) (hP : ∀ v, P (P v) = P v)
    (hr : finrank K (LinearMap.range P) = r) :
    ∃ (i : (Fin r → K) →ₗ[K] V) (p : V →ₗ[K] (Fin r → K)),
      i.comp p = P ∧ p.comp i = LinearMap.id := by
  let e : (Fin r → K) ≃ₗ[K] LinearMap.range P :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, hr])
  have hfix (x : LinearMap.range P) : P.rangeRestrict x.val = x := by
    apply Subtype.ext
    change P x.val = x.val
    obtain ⟨y, hy⟩ := x.property
    rw [← hy, hP]
  refine ⟨(LinearMap.range P).subtype.comp e.toLinearMap,
    e.symm.toLinearMap.comp P.rangeRestrict, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    change (e (e.symm (P.rangeRestrict x))).val = P x
    exact congrArg Subtype.val (e.apply_symm_apply (P.rangeRestrict x))
  · apply LinearMap.ext
    intro x
    change e.symm (P.rangeRestrict (e x).val) = x
    rw [hfix, e.symm_apply_apply]

/-- A generalized inverse and simultaneous frames of the two defect projections.
The common number of columns is the dimension of the kernel. -/
theorem chooseFrames (X : Matrix (Fin n) (Fin n) K) :
    ∃ (r : ℕ) (Q : Matrix (Fin n) (Fin n) K)
      (ip im : Matrix (Fin n) (Fin r) K) (pp pm : Matrix (Fin r) (Fin n) K),
      X * Q * X = X ∧ ip * pp = 1 - X * Q ∧ im * pm = 1 - Q * X ∧
      pp * ip = 1 ∧ pm * im = 1 := by
  let F := Matrix.toLin' X
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨G, hG⟩ := s.exists_extend
  have hFG (x : Fin n → K) : F (G (F x)) = F x := by
    have hGx : G (F x) = s (F.rangeRestrict x) :=
      LinearMap.congr_fun hG (F.rangeRestrict x)
    rw [hGx]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (F.rangeRestrict x))
  let E := LinearMap.id - F.comp G
  let D := LinearMap.id - G.comp F
  have hE (x : Fin n → K) : E (F x) = 0 := sub_eq_zero.mpr (hFG x).symm
  have hD (x : Fin n → K) : F (D x) = 0 := by
    change F (x - G (F x)) = 0
    rw [map_sub, hFG, sub_self]
  have he (x : Fin n → K) : E (E x) = E x := by
    change E (x - F (G x)) = E x
    rw [map_sub, hE, sub_zero]
  have hd (x : Fin n → K) : D (D x) = D x := by
    change D x - G (F (D x)) = D x
    rw [hD, map_zero, sub_zero]
  have hker : LinearMap.ker E = LinearMap.range F := by
    ext x
    constructor
    · intro hx
      change x - F (G x) = 0 at hx
      exact ⟨G x, (sub_eq_zero.mp hx).symm⟩
    · rintro ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (hE y)
  have hrange : LinearMap.range D = LinearMap.ker F := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (hD y)
    · intro hx
      rw [LinearMap.mem_ker] at hx
      refine ⟨x, ?_⟩
      change x - G (F x) = x
      rw [hx, map_zero, sub_zero]
  let d := finrank K (LinearMap.ker F)
  have hdim : finrank K (LinearMap.range E) = d := by
    have h := E.finrank_range_add_finrank_ker
    rw [hker, add_comm] at h
    exact Nat.add_left_cancel (h.trans F.finrank_range_add_finrank_ker.symm)
  obtain ⟨ip, pp, hp, hpi⟩ := splitFrameProjection E he hdim
  obtain ⟨im, pm, hm, hmi⟩ := splitFrameProjection D hd
    (show finrank K (LinearMap.range D) = d by rw [hrange])
  have hF : LinearMap.toMatrix' F = X := LinearMap.toMatrix'_toLin' X
  have hFGF : (F.comp G).comp F = F := LinearMap.ext hFG
  refine ⟨d, LinearMap.toMatrix' G, LinearMap.toMatrix' ip, LinearMap.toMatrix' im,
    LinearMap.toMatrix' pp, LinearMap.toMatrix' pm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hF, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, hFGF]
  · rw [← LinearMap.toMatrix'_comp, hp]
    dsimp only [E]
    rw [map_sub, LinearMap.toMatrix'_id, LinearMap.toMatrix'_comp, hF]
  · rw [← LinearMap.toMatrix'_comp, hm]
    dsimp only [D]
    rw [map_sub, LinearMap.toMatrix'_id, LinearMap.toMatrix'_comp, hF]
  · rw [← LinearMap.toMatrix'_comp, hpi, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hmi, LinearMap.toMatrix'_id]

theorem frame_pos_of_nilpotent (X Q : Matrix (Fin n) (Fin n) K)
    (ip : Matrix (Fin n) (Fin r) K) (pp : Matrix (Fin r) (Fin n) K)
    (hn : 0 < n) (hX : IsNilpotent X) (hp : ip * pp = 1 - X * Q) : 0 < r := by
  by_contra hr
  have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
  subst r
  have hzero : ip * pp = 0 := by
    ext i j
    simp [Matrix.mul_apply]
  have hXQ : X * Q = 1 := (sub_eq_zero.mp (hp.symm.trans hzero)).symm
  have hpow (m : ℕ) : X ^ m * Q ^ m = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ X, pow_succ' Q, ← mul_assoc, mul_assoc (X ^ m) X Q, hXQ, mul_one, ih]
  obtain ⟨m, hm⟩ := hX
  have hz := hpow m
  rw [hm, zero_mul] at hz
  let i : Fin n := ⟨0, hn⟩
  have hi := congrArg (fun A : Matrix (Fin n) (Fin n) K => A i i) hz
  simpa using hi

end CT
