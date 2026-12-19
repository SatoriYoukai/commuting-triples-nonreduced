import Reduction
import Bound

/-!
An elementary obstruction to spanning the simultaneous differential kernel by
three translations and a space of velocities with two small endpoint images.
All algebras in this file are finite dimensional over a field.
-/
namespace CT
noncomputable section
open Module

variable (K : Type*) [Field K] {R : Type*} [Ring R] [Algebra K R]

/-- Three independent scalar directions before applying the reconstruction. -/
def shifts : Three K →ₗ[K] Three R where
  toFun a := (a.1 • (1 : R), a.2.1 • (1 : R), a.2.2 • (1 : R))
  map_add' := by intro a b; simp [add_smul]
  map_smul' := by intro a b; simp [smul_smul]

private def lifted (X Y Z : R) (T : Submodule K (Three R)) : Submodule K (Six R) :=
  (T.prod ⊤).map (restore K X Y Z)

variable {X Y Z Q : R}

theorem tangent_pair (h : X * Y = Y * X) (u v H A : R)
    (hp : u - X * H = 0) (hv : X * v - v * X + (Y * u - u * Y) = 0) :
    (v - X * A) * X = X * (v - A * X + (Y * H - H * Y)) := by
  have cY (a : R) : Y * (X * a) = X * (Y * a) := by rw [← mul_assoc, ← h, mul_assoc]
  rw [sub_eq_zero.mp hp] at hv
  calc
    _ = X * (v - A * X + (Y * H - H * Y)) -
        (X * v - v * X + (Y * (X * H) - X * H * Y)) := by noncomm_ring [cY]
    _ = _ := by rw [hv, sub_zero]

private theorem tangent_ann (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X)
    (hYZ : Y * Z = Z * Y) (v w H A B : R)
    (hvw : v * Z - Z * v + (Y * w - w * Y) = 0)
    (hy : v - X * A = 0) (hy' : v - A * X + (Y * H - H * Y) = 0)
    (hz : w - X * B = 0) (hz' : w - B * X + (Z * H - H * Z) = 0) :
    A * Z - Z * A + (Y * B - B * Y) ∈ ann K X := by
  have cY (a : R) : Y * (X * a) = X * (Y * a) := by rw [← mul_assoc, ← hXY, mul_assoc]
  have cZ (a : R) : Z * (X * a) = X * (Z * a) := by rw [← mul_assoc, ← hXZ, mul_assoc]
  have cYZ (a : R) : Z * (Y * a) = Y * (Z * a) := by rw [← mul_assoc, ← hYZ, mul_assoc]
  constructor
  · calc
      _ = (v * Z - Z * v + (Y * w - w * Y)) -
          ((v-X*A)*Z - Z*(v-X*A) + (Y*(w-X*B) - (w-X*B)*Y)) := by
        noncomm_ring [cY, cZ]
      _ = 0 := by simp [hy, hz, hvw]
  · calc
      _ = (v * Z - Z * v + (Y * w - w * Y)) -
          ((v-A*X+(Y*H-H*Y))*Z - Z*(v-A*X+(Y*H-H*Y)) +
           (Y*(w-B*X+(Z*H-H*Z)) - (w-B*X+(Z*H-H*Z))*Y)) := by
        noncomm_ring [hXZ, hXY, hYZ, cYZ]
      _ = 0 := by simp [hy', hz', hvw]

variable [FiniteDimensional K R]

private theorem lifted_cover (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X)
    (T : Submodule K (Three R))
    (hcover : ∀ t : Three R, differential X Y Z t = 0 →
      ∃ b ∈ T, ∃ a : Three K, t = b + shifts K a) :
    finrank K (centers (pencilA K X Y Z) (pencilB K)) ≤ finrank K (lifted K X Y Z T) + 3 := by
  let D := (restore K X Y Z).comp ((shifts K).prod (0 : Three K →ₗ[K] Three R))
  have hle : centers (pencilA K X Y Z) (pencilB K) ≤
      lifted K X Y Z T ⊔ LinearMap.range D := by
    intro d hd
    obtain ⟨t,s,ht,rfl⟩ := center_restore K hXY hXZ d hd
    obtain ⟨b,hb,a,rfl⟩ := hcover t ht
    apply Submodule.mem_sup.mpr
    refine ⟨restore K X Y Z (b,s), ⟨(b,s), ⟨hb, Submodule.mem_top⟩, rfl⟩,
      D a, ⟨a, rfl⟩, ?_⟩
    change restore K X Y Z (b,s) + restore K X Y Z (shifts K a, 0) = _
    rw [← map_add, Prod.mk_add_mk, add_zero]
  have h₁ := Submodule.finrank_mono hle
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (lifted K X Y Z T) (LinearMap.range D)
  have h₃ := D.finrank_range_le
  simp only [Three, Module.finrank_prod, CommSemiring.finrank_self] at h₃
  omega

/-- The dimension contradiction in algebraic form. Here Q is any inner inverse
of X, T is a subspace of signed tangent vectors, and J bounds the two end pairs.
The conclusion produces a genuine tangent outside T plus scalar translations. -/
theorem tangent_obstruction (X Y Z Q : R) (T : Submodule K (Three R))
    (J : Submodule K (R × R × R × R))
    (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X) (hYZ : Y * Z = Z * Y)
    (hQ : X * Q * X = X)
    (hJ : finrank K J + 4 ≤ 2 * finrank K (ann K X))
    (ht : ∀ t ∈ T, differential X Y Z t = 0)
    (hp : ∀ u v w : R, (u,v,w) ∈ T → pProj K X Q u = 0)
    (he : ∀ u v w H : R, (u,v,w) ∈ T → u = X * H →
      ((1-X*Q)*v, (1-X*Q)*w, (v+(Y*H-H*Y))*(1-Q*X), (w+(Z*H-H*Z))*(1-Q*X)) ∈ J) :
    ∃ t : Three R, differential X Y Z t = 0 ∧
      ¬ ∃ b ∈ T, ∃ a : Three K, t = b + shifts K a := by
  by_contra h
  have hcover : ∀ t : Three R, differential X Y Z t = 0 →
      ∃ b ∈ T, ∃ a : Three K, t = b + shifts K a := by
    intro t ht'
    by_contra hf
    exact h ⟨t,ht',hf⟩
  have hx : (1-X*Q)*X = 0 := by rw [sub_mul, one_mul, hQ, sub_self]
  have hx' : X*(1-Q*X) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hQ, sub_self]
  refine (not_lt_of_ge (six_lower_bound K X Y Z)) (constant_upper_bound K X Q _
    (lifted K X Y Z T) J hQ (lifted_cover K hXY hXZ T hcover) hJ ?_ ?_ ?_)
  · rintro p y y' z z' c ⟨⟨⟨u,v,w⟩,H,A,B⟩,⟨hm,_⟩,hr⟩
    have h₁ : u - X*H = p := congrArg Prod.fst hr
    have h₂ := hp u v w hm
    rw [← h₁, map_sub, h₂, pProj_apply, ← mul_assoc (1-X*Q) X, hx]
    simp
  · rintro y y' z z' c ⟨⟨⟨u,v,w⟩,H,A,B⟩,⟨hm,_⟩,hr⟩
    have hu := ht (u,v,w) hm
    simp only [restore, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hr
    obtain ⟨h0,rfl,rfl,rfl,rfl,rfl⟩ := hr
    change differential X Y Z (u,v,w) = (0,0,0) at hu
    simp only [differential, Prod.mk.injEq] at hu
    refine ⟨tangent_pair hXY u v H A h0 hu.1, tangent_pair hXZ u w H B h0 hu.2.1, ?_⟩
    have h₁ (a b : R) : (1-X*Q)*(a-X*b) = (1-X*Q)*a := by
      rw [mul_sub, ← mul_assoc (1-X*Q) X, hx, zero_mul, sub_zero]
    have h₂ (a b d : R) : (a-b*X+d)*(1-Q*X) = (a+d)*(1-Q*X) := by
      rw [add_mul, sub_mul, mul_assoc b X, hx', mul_zero, sub_zero, add_mul]
    rw [h₁, h₁, h₂, h₂]
    exact he u v w H hm (sub_eq_zero.mp h0)
  · rintro c ⟨⟨⟨u,v,w⟩,H,A,B⟩,⟨hm,_⟩,hr⟩
    have hu := ht (u,v,w) hm
    change differential X Y Z (u,v,w) = (0,0,0) at hu
    simp only [differential, Prod.mk.injEq] at hu
    simp only [restore, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hr
    obtain ⟨_,hy,hy',hz,hz',rfl⟩ := hr
    exact tangent_ann K hXY hXZ hYZ v w H A B hu.2.2 hy hy' hz hz'

end
end CT
