import Mathlib

noncomputable section
namespace CT

open Module

variable (K : Type*) [Field K] {R : Type*} [Ring R] [Algebra K R]

/-- Elements annihilating X from both sides. -/
def ann (X : R) : Submodule K R where
  carrier := {t | X * t = 0 ∧ t * X = 0}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨by rw [mul_add, ha.1, hb.1, add_zero],
      by rw [add_mul, ha.2, hb.2, add_zero]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨by rw [mul_smul_comm, ha.1, smul_zero],
      by rw [smul_mul_assoc, ha.2, smul_zero]⟩

@[simp] theorem mem_ann (X t : R) :
    t ∈ ann K X ↔ X * t = 0 ∧ t * X = 0 := Iff.rfl

def pProj (X Q : R) : R →ₗ[K] R :=
  (LinearMap.mulRight K (1 - Q * X)).comp (LinearMap.mulLeft K (1 - X * Q))

@[simp] theorem pProj_apply (X Q t : R) :
    pProj K X Q t = (1 - X * Q) * t * (1 - Q * X) := rfl

def gauge (X : R) : R →ₗ[K] (R × R) :=
  (LinearMap.mulLeft K X).prod (LinearMap.mulRight K X)

@[simp] theorem gauge_apply (X t : R) : gauge K X t = (X * t, t * X) := rfl

theorem ker_gauge (X : R) : LinearMap.ker (gauge K X) = ann K X := by
  ext t
  simp only [LinearMap.mem_ker, gauge_apply, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero, mem_ann]

theorem mem_range_gauge (X Q y y' : R) (h : X * Q * X = X)
    (hcomm : y * X = X * y') (hy : (1 - X * Q) * y = 0)
    (hy' : y' * (1 - Q * X) = 0) :
    (y, y') ∈ LinearMap.range (gauge K X) := by
  rw [sub_mul, one_mul, sub_eq_zero] at hy
  rw [mul_sub, mul_one, sub_eq_zero] at hy'
  refine ⟨Q * y + y' * Q - Q * X * y' * Q, ?_⟩
  rw [gauge_apply]
  apply Prod.ext
  · change X * (Q * y + y' * Q - Q * X * y' * Q) = y
    have hcancel : X * (Q * X * y' * Q) = X * (y' * Q) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h, mul_assoc]
    rw [mul_sub, mul_add, hcancel, add_sub_cancel_right, ← mul_assoc, ← hy]
  · change (Q * y + y' * Q - Q * X * y' * Q) * X = y'
    have hcancel : Q * X * y' * Q * X = Q * y * X := by
      rw [mul_assoc Q X y', ← hcomm, ← mul_assoc Q y X, mul_assoc _ Q X,
        mul_assoc (Q * y) X (Q * X), ← mul_assoc X Q X, h]
    rw [sub_mul, add_mul, hcancel, add_sub_cancel_left, mul_assoc, ← hy']

variable [FiniteDimensional K R]

theorem finrank_range_gauge_add_ann (X : R) :
    finrank K (LinearMap.range (gauge K X)) + finrank K (ann K X) = finrank K R := by
  rw [← ker_gauge K X]
  exact (gauge K X).finrank_range_add_finrank_ker

/- On the image of a projection C, B carries the fixed points of AB
to those of BA. Extend it by the identity on the kernel of C. -/
private theorem fiber_swap_le (A B C U V : R →ₗ[K] R)
    (hC : ∀ x, C (C x) = C x)
    (hB : ∀ x, C (B x) = B (C x))
    (hU : ∀ x, U x = C x - A (B (C x)))
    (hV : ∀ x, V x = C x - B (A (C x))) :
    finrank K (LinearMap.ker U) ≤ finrank K (LinearMap.ker V) := by
  let F : R →ₗ[K] R := B.comp C + (LinearMap.id - C)
  have hF (x : R) : F x = B (C x) + (x - C x) := rfl
  have hCF (x : R) : C (F x) = B (C x) := by
    rw [hF, map_add, map_sub, hB, hC, sub_self, add_zero]
  have hfix (x : R) (hx : x ∈ LinearMap.ker U) : A (B (C x)) = C x := by
    rw [LinearMap.mem_ker, hU, sub_eq_zero] at hx
    exact hx.symm
  have hmap : ∀ x ∈ LinearMap.ker U, F x ∈ LinearMap.ker V := by
    intro x hx
    rw [LinearMap.mem_ker, hV, hCF, hfix x hx, sub_self]
  have hinv (x : R) (hx : x ∈ LinearMap.ker U) : A (C (F x)) + (F x - C (F x)) = x := by
    rw [hCF, hfix x hx, hF]
    abel
  apply LinearMap.finrank_le_finrank_of_injective (f := F.restrict hmap)
  intro x y hxy
  have he : F x.val = F y.val := congrArg Subtype.val hxy
  apply Subtype.ext
  exact (hinv x.val x.property).symm.trans (by rw [he, hinv y.val y.property])

private theorem fiber_swap (A B C U V : R →ₗ[K] R)
    (hC : ∀ x, C (C x) = C x)
    (hA : ∀ x, C (A x) = A (C x))
    (hB : ∀ x, C (B x) = B (C x))
    (hU : ∀ x, U x = C x - A (B (C x)))
    (hV : ∀ x, V x = C x - B (A (C x))) :
    finrank K (LinearMap.ker U) = finrank K (LinearMap.ker V) :=
  le_antisymm (fiber_swap_le K A B C U V hC hB hU hV)
    (fiber_swap_le K B A C V U hC hA hV hU)

theorem finrank_range_pProj_eq_ann (X Q : R) (h : X * Q * X = X) :
    finrank K (LinearMap.range (pProj K X Q)) = finrank K (ann K X) := by
  let e := 1 - Q * X
  let f := 1 - X * Q
  have hXe : X * e = 0 := by
    dsimp [e]
    rw [mul_sub, mul_one, ← mul_assoc, h, sub_self]
  have hfX : f * X = 0 := by
    dsimp [f]
    rw [sub_mul, one_mul, h, sub_self]
  have he : e * e = e := by
    change (1 - Q * X) * e = e
    rw [sub_mul, one_mul, mul_assoc, hXe, mul_zero, sub_zero]
  let M := (LinearMap.mulRight K e).comp (LinearMap.mulLeft K e)
  let N := (LinearMap.mulRight K f).comp (LinearMap.mulLeft K e)
  have h₁ : finrank K (LinearMap.ker (pProj K X Q)) = finrank K (LinearMap.ker M) := by
    apply fiber_swap K (LinearMap.mulLeft K X) (LinearMap.mulLeft K Q)
      (LinearMap.mulRight K e)
    · intro t
      change t * e * e = t * e
      rw [mul_assoc, he]
    · exact fun t => mul_assoc X t e
    · exact fun t => mul_assoc Q t e
    · intro t
      change (1 - X * Q) * t * e = t * e - X * (Q * (t * e))
      rw [sub_mul, one_mul, sub_mul, mul_assoc, mul_assoc]
    · intro t
      change (1 - Q * X) * t * e = t * e - Q * (X * (t * e))
      rw [sub_mul, one_mul, sub_mul, mul_assoc, mul_assoc]
  have h₂ : finrank K (LinearMap.ker M) = finrank K (LinearMap.ker N) := by
    apply fiber_swap K (LinearMap.mulRight K X) (LinearMap.mulRight K Q)
      (LinearMap.mulLeft K e)
    · intro t
      change e * (e * t) = e * t
      rw [← mul_assoc, he]
    · exact fun t => (mul_assoc e t X).symm
    · exact fun t => (mul_assoc e t Q).symm
    · intro t
      change e * t * (1 - Q * X) = e * t - e * t * Q * X
      rw [mul_sub, mul_one, ← mul_assoc (e * t) Q X]
    · intro t
      change e * t * (1 - X * Q) = e * t - e * t * X * Q
      rw [mul_sub, mul_one, ← mul_assoc (e * t) X Q]
  have hN : LinearMap.range N = ann K X := by
    ext t
    constructor
    · rintro ⟨s, rfl⟩
      change X * (e * s * f) = 0 ∧ e * s * f * X = 0
      constructor
      · rw [← mul_assoc, ← mul_assoc, hXe, zero_mul, zero_mul]
      · rw [mul_assoc, hfX, mul_zero]
    · intro ht
      rw [mem_ann] at ht
      refine ⟨t, ?_⟩
      change (1 - Q * X) * t * (1 - X * Q) = t
      rw [sub_mul, one_mul, mul_assoc Q X t, ht.1, mul_zero, sub_zero, mul_sub,
        mul_one, ← mul_assoc t X Q, ht.2, zero_mul, sub_zero]
  have hp := (pProj K X Q).finrank_range_add_finrank_ker
  rw [h₁, h₂] at hp
  have hn := N.finrank_range_add_finrank_ker
  rw [hN] at hn
  exact Nat.add_right_cancel (hp.trans hn.symm)

theorem finrank_ker_pProj_add_ann (X Q : R) (h : X * Q * X = X) :
    finrank K (LinearMap.ker (pProj K X Q)) + finrank K (ann K X) = finrank K R := by
  rw [add_comm, ← finrank_range_pProj_eq_ann K X Q h]
  exact (pProj K X Q).finrank_range_add_finrank_ker

end CT
