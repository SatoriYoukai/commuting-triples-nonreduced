import Fiber

noncomputable section
namespace CT

open Module

/-- Bound the image of a coordinate map and keep its kernel in the same ambient space. -/
private theorem count_step {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (S : Submodule K V) (f : V →ₗ[K] W) (T : Submodule K W)
    (h : ∀ v ∈ S, f v ∈ T) :
    finrank K S ≤ finrank K T + finrank K (S ⊓ LinearMap.ker f : Submodule K V) := by
  have hr := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype] at hr
  have hmap : S.map f ≤ T := by
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  exact hr.ge.trans (Nat.add_le_add_right (Submodule.finrank_mono hmap) _)

variable (K : Type*) [Field K] {R : Type*} [Ring R] [Algebra K R] [FiniteDimensional K R]

/-- Upper bound on the constant coefficients in the order (p,y,y',z,z',c).
The three translations are charged in hL. The two end actions together cost
at most dim J, and killing them leaves one copy of the gauge image per pair. -/
theorem constant_upper_bound (X Q : R) (L L0 : Submodule K (R × R × R × R × R × R))
    (J : Submodule K (R × R × R × R))
    (hX : X * Q * X = X)
    (hL : finrank K L ≤ finrank K L0 + 3)
    (hJ : finrank K J + 4 ≤ 2 * finrank K (ann K X))
    (hp : ∀ p y y' z z' c : R, (p, y, y', z, z', c) ∈ L0 → pProj K X Q p = 0)
    (he : ∀ y y' z z' c : R, (0, y, y', z, z', c) ∈ L0 →
      y * X = X * y' ∧ z * X = X * z' ∧
      ((1 - X * Q) * y, (1 - X * Q) * z, y' * (1 - Q * X), z' * (1 - Q * X)) ∈ J)
    (hc : ∀ c : R, (0, 0, 0, 0, 0, c) ∈ L0 → c ∈ ann K X) :
    finrank K L < 3 * finrank K R := by
  let P := LinearMap.fst K R (R × R × R × R × R)
  let Y : (R × R × R × R × R × R) →ₗ[K] (R × R) :=
    { toFun := fun v => (v.2.1, v.2.2.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Z : (R × R × R × R × R × R) →ₗ[K] (R × R) :=
    { toFun := fun v => (v.2.2.2.1, v.2.2.2.2.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let C : (R × R × R × R × R × R) →ₗ[K] R :=
    { toFun := fun v => v.2.2.2.2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A := (LinearMap.mulLeft K (1 - X * Q)).comp (LinearMap.fst K R R)
  let B := (LinearMap.mulRight K (1 - Q * X)).comp (LinearMap.snd K R R)
  let E := (A.comp Y).prod ((A.comp Z).prod ((B.comp Y).prod (B.comp Z)))
  let U := L0 ⊓ LinearMap.ker P
  let V := U ⊓ LinearMap.ker E
  let W := V ⊓ LinearMap.ker Y
  let D := W ⊓ LinearMap.ker Z
  have hP : finrank K L0 ≤ finrank K (LinearMap.ker (pProj K X Q)) + finrank K U := by
    apply count_step L0 P
    rintro ⟨p, y, y', z, z', c⟩ hv
    exact LinearMap.mem_ker.mpr (hp p y y' z z' c hv)
  have hE : finrank K U ≤ finrank K J + finrank K V := by
    apply count_step U E
    rintro ⟨p, y, y', z, z', c⟩ ⟨hv, hp0⟩
    change p = 0 at hp0
    subst p
    exact (he y y' z z' c hv).2.2
  have hV : ∀ v ∈ V, Y v ∈ LinearMap.range (gauge K X) ∧
      Z v ∈ LinearMap.range (gauge K X) := by
    rintro ⟨p, y, y', z, z', c⟩ ⟨⟨hv, hp0⟩, he0⟩
    change p = 0 at hp0
    subst p
    change ((1 - X * Q) * y, (1 - X * Q) * z, y' * (1 - Q * X), z' * (1 - Q * X)) =
      ((0 : R), 0, 0, 0) at he0
    simp only [Prod.mk.injEq] at he0
    obtain ⟨hy, hz, hy', hz'⟩ := he0
    obtain ⟨hyX, hzX, _⟩ := he y y' z z' c hv
    exact ⟨mem_range_gauge K X Q y y' hX hyX hy hy',
      mem_range_gauge K X Q z z' hX hzX hz hz'⟩
  have hY : finrank K V ≤ finrank K (LinearMap.range (gauge K X)) + finrank K W :=
    count_step V Y _ (fun v hv => (hV v hv).1)
  have hZ : finrank K W ≤ finrank K (LinearMap.range (gauge K X)) + finrank K D :=
    count_step W Z _ (fun v hv => (hV v hv.1).2)
  have hD : ∀ v ∈ D, v = (0, 0, 0, 0, 0, C v) := by
    rintro ⟨p, y, y', z, z', c⟩ ⟨⟨⟨⟨_, hp0⟩, _⟩, hy0⟩, hz0⟩
    change p = 0 at hp0
    change (y, y') = ((0 : R), 0) at hy0
    change (z, z') = ((0 : R), 0) at hz0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz0
    subst p
    rfl
  have hC := count_step D C (ann K X) (by
    intro v hv
    apply hc
    rw [← hD v hv]
    exact hv.1.1.1.1)
  have hbot : D ⊓ LinearMap.ker C = ⊥ := by
    apply eq_bot_iff.mpr
    rintro v ⟨hv, hv0⟩
    rw [Submodule.mem_bot]
    have hv' := hD v hv
    change C v = 0 at hv0
    rw [hv0] at hv'
    exact hv'
  rw [hbot, finrank_bot] at hC
  have h₁ := finrank_ker_pProj_add_ann K X Q hX
  have h₂ := finrank_range_gauge_add_ann K X
  omega

end CT
end
