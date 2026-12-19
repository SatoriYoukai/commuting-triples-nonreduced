import Actors
import Frames
import Obstruction
import Transport

/-!
Apply the pencil obstruction to two endpoint frames.  The endpoint test
only needs two trace functionals, supplied by a proper block projection E.
-/
namespace CT
noncomputable section

variable {n r K : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  [Field K] [Algebra ℂ K] [CharZero K]
local notation "M" => Matrix n n K
local notation "N" => Matrix r r K

/-- Hypotheses on the compressed matrices in one endpoint frame. -/
structure EndTest (Y Z E : N) : Prop where
  commute : Y * Z = Z * Y
  nil : IsNilpotent Z
  central : E * Y = Y * E
  square : (E * E).trace = E.trace
  nonzero : E.trace ≠ 0
  proper : (1 : N).trace ≠ E.trace
  fixed : ∀ D : Derivation ℂ K K, Y.map D = 0 ∧ E.map D = 0

theorem EndTest.bound {Y Z E : N} (e : EndTest Y Z E) :
    Module.finrank K (endpointDirections ℂ Y Z E) + 2 ≤ Fintype.card r ^ 2 :=
  endpoint_bound ℂ Y Z E e.commute e.nil e.central e.square e.nonzero e.proper

omit [Algebra ℂ K] [CharZero K] in
private theorem left_persist {X Q A B : M} (hQ : X*Q*X = X) (h : A*X = X*B) :
    (1-X*Q)*A*X = 0 ∧ (1-X*Q)*A*(1-X*Q) = (1-X*Q)*A := by
  have h₁ : (1-X*Q)*A*X = 0 := by
    rw [mul_assoc, h, ← mul_assoc, sub_mul, one_mul, hQ, sub_self, zero_mul]
  exact ⟨h₁, by rw [mul_sub, mul_one, ← mul_assoc _ X Q, h₁, zero_mul, sub_zero]⟩

omit [Algebra ℂ K] [CharZero K] in
private theorem right_persist {X Q A B : M} (hQ : X*Q*X = X) (h : A*X = X*B) :
    X*B*(1-Q*X) = 0 ∧ (1-Q*X)*B*(1-Q*X) = B*(1-Q*X) := by
  have h₁ : X*B*(1-Q*X) = 0 := by
    rw [← h, mul_assoc, mul_sub, mul_one, ← mul_assoc X Q, hQ, sub_self, mul_zero]
  exact ⟨h₁, by rw [sub_mul, one_mul, sub_mul, mul_assoc Q X B, mul_assoc Q, h₁,
    mul_zero, sub_zero]⟩

/-- At a block with two noncyclic end tests there is a tangent that is not a
sum of an infinitesimal change of basis, a derivation fixing X and translations. -/
theorem actor_obstruction (X Y Z Q : M) (ip im : Matrix n r K) (pp pm : Matrix r n K)
    (Ep Em : N)
    (hXY : X*Y=Y*X) (hXZ : X*Z=Z*X) (hYZ : Y*Z=Z*Y)
    (hQ : X*Q*X = X)
    (hp : ip*pp = 1-X*Q) (hm : im*pm = 1-Q*X)
    (hpi : pp*ip = 1) (hmi : pm*im = 1)
    (hfix : ∀ D : Derivation ℂ K K, (ip*pp).map D = 0 ∧ (im*pm).map D = 0)
    (ep : EndTest (pp*Y*ip) (pp*Z*ip) Ep) (em : EndTest (pm*Y*im) (pm*Z*im) Em) :
    ∃ t : Three M, differential X Y Z t = 0 ∧
      ¬ ∃ b ∈ actors X Y Z, ∃ a : Three K, t = b + shifts K a := by
  let L := endpointDirections ℂ (pp*Y*ip) (pp*Z*ip) Ep
  let R := endpointDirections ℂ (pm*Y*im) (pm*Z*im) Em
  refine tangent_obstruction K X Y Z Q (actors X Y Z) _ hXY hXZ hYZ hQ
    (framePairs_bound K X Q ip im pp pm hQ hp hm hpi hmi L R ep.bound em.bound)
    (fun _ h => differential_of_mem_actors hXY hXZ hYZ h) ?_ ?_
  · intro u v w h
    obtain ⟨S,_,_,hu,_,_⟩ := (mem_actors _ _ _ _).mp h
    change u = X*S-S*X at hu
    have hx : (1-X*Q)*X = 0 := by rw [sub_mul, one_mul, hQ, sub_self]
    rw [hu, pProj_apply, mul_sub (1-X*Q) (X*S), ← mul_assoc (1-X*Q) X, hx, zero_mul, sub_mul,
      zero_mul, ← mul_assoc (1-X*Q) S X, mul_assoc _ X, mul_sub, mul_one, ← mul_assoc X Q,
      hQ, sub_self, mul_zero, sub_self]
  · intro u v w H h hH
    have ht := differential_of_mem_actors hXY hXZ hYZ h
    change differential X Y Z (u,v,w) = (0,0,0) at ht
    simp only [differential, Prod.mk.injEq] at ht
    have hv : v*X = X*(v+(Y*H-H*Y)) := by
      simpa using tangent_pair hXY u v H 0 (sub_eq_zero.mpr hH) ht.1
    have hw : w*X = X*(w+(Z*H-H*Z)) := by
      simpa using tangent_pair hXZ u w H 0 (sub_eq_zero.mpr hH) ht.2.1
    refine mem_framePairs K X Q ip im pp pm hp hm L R _ _ _ _
      (left_persist hQ hv).1 (right_persist hQ hv).1
      (left_persist hQ hw).1 (right_persist hQ hw).1 ?_ ?_
    all_goals
      obtain ⟨S,D,_,hu,hy,hz⟩ := (mem_actors _ _ _ _).mp h
      change u = X*S-S*X at hu
      change v = S*Y-Y*S+Y.map D at hy
      change w = S*Z-Z*S+Z.map D at hz
      have hs : S*X=X*(S-H) := by rw [mul_sub, ← hH, hu]; abel
    · have H₁ : v = Y.map D+S*Y-Y*S := by rw [hy]; abel
      have H₂ : w = Z.map D+S*Z-Z*S := by rw [hz]; abel
      rw [H₁,H₂]
      apply frame_endpoint_mem D ip pp Y Z S Ep hpi (hfix D).1 (ep.fixed D).1 (ep.fixed D).2
      left
      rw [hp]
      exact ⟨(left_persist hQ hXY.symm).2, (left_persist hQ hXZ.symm).2,
        (left_persist hQ hs).2⟩
    · have H₁ : v+(Y*H-H*Y) = Y.map D+(S-H)*Y-Y*(S-H) := by rw [hy]; noncomm_ring
      have H₂ : w+(Z*H-H*Z) = Z.map D+(S-H)*Z-Z*(S-H) := by rw [hz]; noncomm_ring
      rw [H₁,H₂]
      apply frame_endpoint_mem D im pm Y Z (S-H) Em hmi (hfix D).2 (em.fixed D).1 (em.fixed D).2
      right
      rw [hm]
      exact ⟨(right_persist hQ hXY.symm).2, (right_persist hQ hXZ.symm).2,
        (right_persist hQ hs).2⟩

end
end CT
