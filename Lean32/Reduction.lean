import Pencil

/-!
The linear-pencil part of the obstruction.  Triples are written (u,v,w) with
u = -x, so that u is the left remainder of p modulo t-X.  No Jordan form,
polynomial division theorem or eigenvalue assumption enters this file.
-/

namespace CT
noncomputable section

open Module

abbrev Three (R : Type*) := R × R × R
abbrev Six (R : Type*) := R × R × R × R × R × R

variable (K : Type*) [Field K] {R : Type*} [Ring R] [Algebra K R]

/-- Constant part of the three equations in the six variables p,y,y',z,z',c. -/
def pencilA (X Y Z : R) : Six R →ₗ[K] Three R where
  toFun d := (X * d.2.2.1 - d.2.1 * X + (Y * d.1 - d.1 * Y),
    X * d.2.2.2.2.1 - d.2.2.2.1 * X + (Z * d.1 - d.1 * Z),
    d.2.1 * Z - Z * d.2.1 + (Y * d.2.2.2.1 - d.2.2.2.1 * Y) + X * d.2.2.2.2.2)
  map_add' := by
    intro d e
    simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel⟩
  map_smul' := by
    intro a d
    simp [smul_add, smul_sub]

/-- Coefficient of -t. -/
def pencilB : Six R →ₗ[K] Three R where
  toFun d := (d.2.2.1 - d.2.1, d.2.2.2.2.1 - d.2.2.2.1, d.2.2.2.2.2)
  map_add' := by
    intro d e
    simp [add_sub_add_comm]
  map_smul' := by
    intro a d
    simp [smul_sub]

/-- The simultaneous commutation differential at (X,Y,Z), applied to (-u,v,w). -/
def differential (X Y Z : R) (d : Three R) : Three R :=
  (X * d.2.1 - d.2.1 * X + (Y * d.1 - d.1 * Y),
   X * d.2.2 - d.2.2 * X + (Z * d.1 - d.1 * Z),
   d.2.1 * Z - Z * d.2.1 + (Y * d.2.2 - d.2.2 * Y))

/-- Restore the full tuple from the left remainders and the three next coefficients. -/
def restore (X Y Z : R) : Three R × Three R →ₗ[K] Six R where
  toFun d :=
    (d.1.1 - X * d.2.1,
     d.1.2.1 - X * d.2.2.1,
     d.1.2.1 - d.2.2.1 * X + (Y * d.2.1 - d.2.1 * Y),
     d.1.2.2 - X * d.2.2.2,
     d.1.2.2 - d.2.2.2 * X + (Z * d.2.1 - d.2.1 * Z),
     d.2.2.1 * Z - Z * d.2.2.1 + (Y * d.2.2.2 - d.2.2.2 * Y))
  map_add' := by
    intro d e
    simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel, by abel, by abel, by abel⟩
  map_smul' := by
    intro a d
    simp [smul_add, smul_sub]

def prepend (X : R) (d : Six R) (t : Three R) : Three R :=
  (d.1 + X * t.1, d.2.1 + X * t.2.1, d.2.2.2.1 + X * t.2.2)

variable {X Y Z : R}

private theorem prepend_step (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X)
    (d : Six R) (t : Three R) (ht : differential X Y Z t = pencilB K d) :
    differential X Y Z (prepend X d t) = pencilA K X Y Z d ∧
    restore K X Y Z (prepend X d t, t) = d := by
  rcases d with ⟨p,y,y',z,z',c⟩
  rcases t with ⟨H,A,B⟩
  change (X*A - A*X + (Y*H-H*Y), X*B - B*X + (Z*H-H*Z),
      A*Z-Z*A+(Y*B-B*Y)) = (y'-y,z'-z,c) at ht
  simp only [Prod.mk.injEq] at ht
  obtain ⟨h₁,h₂,h₃⟩ := ht
  have ey : y' = X*A - A*X + (Y*H-H*Y) + y := by rw [h₁]; abel
  have ez : z' = X*B - B*X + (Z*H-H*Z) + z := by rw [h₂]; abel
  subst y'
  subst z'
  subst c
  have cY (a : R) : Y * (X * a) = X * (Y * a) := by rw [← mul_assoc, ← hXY, mul_assoc]
  have cZ (a : R) : Z * (X * a) = X * (Z * a) := by rw [← mul_assoc, ← hXZ, mul_assoc]
  simp only [differential, prepend, pencilA, restore, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk.injEq]
  repeat' apply And.intro
  all_goals first | rfl | noncomm_ring [cY, cZ]

/-- Evaluate a terminating tail recursively.  Its differential is the first
coefficient equation, even when that equation is nonhomogeneous. -/
private theorem collapse_tail (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X)
    (N : ℕ) (u : ℕ → Six R) (hs : ∀ i, pencilA K X Y Z (u (i+1)) = pencilB K (u i))
    (hz : ∀ i ≥ N, u i = 0) :
    ∃ t : Three R, differential X Y Z t = pencilA K X Y Z (u 0) := by
  induction N generalizing u with
  | zero =>
    refine ⟨0, ?_⟩
    rw [hz 0 (by omega), map_zero]
    simp [differential]
  | succ N ih =>
    obtain ⟨t, ht⟩ := ih (fun i => u (i+1)) (fun i => hs (i+1))
      (fun i hi => hz (i+1) (Nat.succ_le_succ hi))
    exact ⟨_, (prepend_step K hXY hXZ (u 0) t (ht.trans (hs 0))).1⟩

/-- Every polynomial center is obtained from an actual simultaneous tangent. -/
theorem center_restore (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X)
    (d : Six R) (hd : d ∈ centers (pencilA K X Y Z) (pencilB K)) :
    ∃ t s : Three R, differential X Y Z t = 0 ∧ restore K X Y Z (t,s) = d := by
  obtain ⟨ha,u,hu,hs,N,hz⟩ := (mem_centers _ _).mp hd
  obtain ⟨t,ht⟩ := collapse_tail K hXY hXZ N (fun i => u (i+1))
    (fun i => hs (i+1)) (fun i hi => hz (i+1) (by omega))
  have hb : differential X Y Z t = pencilB K d := by
    rw [← hu]
    exact ht.trans (hs 0)
  obtain ⟨he,hr⟩ := prepend_step K hXY hXZ d t hb
  exact ⟨_,_,he.trans ha,hr⟩

theorem six_lower_bound [FiniteDimensional K R] (X Y Z : R) :
    3 * finrank K R ≤ finrank K (centers (pencilA K X Y Z) (pencilB K)) := by
  have h := centers_bound (pencilA K X Y Z) (pencilB K)
  simp only [Six, Three, Module.finrank_prod] at h ⊢
  omega

end
end CT
