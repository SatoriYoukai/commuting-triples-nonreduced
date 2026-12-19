import GeneralActors
import GeneralTransport
import Frames
import Compression

/-!
The endpoint argument in arbitrary bases.  No choice of constant Jordan
bases is needed, since frame transport differentiates both projections.
-/
noncomputable section
namespace CT

variable {n r : ℕ} {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
local notation "M" => Matrix (Fin n) (Fin n) K

private theorem left_kill {X Q A B : M} (hQ : X*Q*X=X) (h : A*X=X*B) :
    (1-X*Q)*A*X = 0 := by
  rw [mul_assoc, h, ← mul_assoc, sub_mul, one_mul, hQ, sub_self, zero_mul]

private theorem right_kill {X Q A B : M} (hQ : X*Q*X=X) (h : A*X=X*B) :
    X*B*(1-Q*X) = 0 := by
  rw [← h, mul_assoc, mul_sub, mul_one, ← mul_assoc X Q, hQ, sub_self, mul_zero]

/-- For a generically reduced block, Y must have maximal nilpotency index
on at least one end. -/
theorem one_end_regular (X Y Z Q : M)
    (ip im : Matrix (Fin n) (Fin r) K) (pp pm : Matrix (Fin r) (Fin n) K)
    (hXY : X*Y=Y*X) (hXZ : X*Z=Z*X) (hYZ : Y*Z=Z*Y) (hZ : IsNilpotent Z)
    (hQ : X*Q*X=X) (hp : ip*pp=1-X*Q) (hm : im*pm=1-Q*X)
    (hpi : pp*ip=1) (hmi : pm*im=1) (hr : 0 < r)
    (cover : ∀ t : Three M, differential X Y Z t = 0 →
      ∃ b ∈ allActors X Y Z, ∃ a : Three K, t = b + shifts K a) :
    (pp*Y*ip)^(r-1) ≠ 0 ∨ (pm*Y*im)^(r-1) ≠ 0 := by
  by_contra! bad
  obtain ⟨cp,zp,mp,lp,ap,bp⟩ := compression_data X Y Z Q ip pp hXY hXZ hYZ hZ
    hQ hpi (.inl hp) hr bad.1
  obtain ⟨cm,zm,mm,lm,am,bm⟩ := compression_data X Y Z Q im pm hXY hXZ hYZ hZ
    hQ hmi (.inr hm) hr bad.2
  have hp' := endpoint_bound' ℂ (pp*Y*ip) (pp*Z*ip) cp zp mp lp ap bp
  have hm' := endpoint_bound' ℂ (pm*Y*im) (pm*Z*im) cm zm mm lm am bm
  let L := endpointDirections' ℂ (pp*Y*ip) (pp*Z*ip)
  let R := endpointDirections' ℂ (pm*Y*im) (pm*Z*im)
  have hj := framePairs_bound K X Q ip im pp pm hQ hp hm hpi hmi L R hp' hm'
  suffices hh : ∃ t : Three M, differential X Y Z t = 0 ∧
      ¬ ∃ b ∈ allActors X Y Z, ∃ a : Three K, t = b + shifts K a by
    obtain ⟨t,ht,hout⟩ := hh
    exact hout (cover t ht)
  refine tangent_obstruction K X Y Z Q (allActors X Y Z) _ hXY hXZ hYZ hQ hj
    (fun _ h => differential_of_mem_allActors hXY hXZ hYZ h) (pProj_allActors hQ) ?_
  intro u v w H h hH
  have ht := differential_of_mem_allActors hXY hXZ hYZ h
  change differential X Y Z (u,v,w) = (0,0,0) at ht
  simp only [differential, Prod.mk.injEq] at ht
  have hv : v*X = X*(v+(Y*H-H*Y)) := by
    simpa using tangent_pair hXY u v H 0 (sub_eq_zero.mpr hH) ht.1
  have hw : w*X = X*(w+(Z*H-H*Z)) := by
    simpa using tangent_pair hXZ u w H 0 (sub_eq_zero.mpr hH) ht.2.1
  obtain ⟨S,D,hu,hy,hz⟩ := (mem_allActors _ _ _ _).mp h
  change u = X*S-S*X-X.map D at hu
  change v = S*Y-Y*S+Y.map D at hy
  change w = S*Z-Z*S+Z.map D at hz
  have hs := hu.symm.trans hH
  refine mem_framePairs K X Q ip im pp pm hp hm L R _ _ _ _
    (left_kill hQ hv) (right_kill hQ hv) (left_kill hQ hw) (right_kill hQ hw) ?_ ?_
  · have H₁ : v = Y.map D+S*Y-Y*S := by rw [hy]; abel
    have H₂ : w = Z.map D+S*Z-Z*S := by rw [hz]; abel
    rw [H₁,H₂]
    exact frame_endpoint_left D ip pp X Y Z Q S H hpi hp hQ hXY hXZ hs
  · have H₁ : v+(Y*H-H*Y) = Y.map D+(S-H)*Y-Y*(S-H) := by rw [hy]; noncomm_ring
    have H₂ : w+(Z*H-H*Z) = Z.map D+(S-H)*Z-Z*(S-H) := by rw [hz]; noncomm_ring
    rw [H₁,H₂]
    exact frame_endpoint_right D im pm X Y Z Q S H hmi hm hQ hXY hXZ hs

end CT
end
