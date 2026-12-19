import GeneralCentral
import ChooseFrames
import CoCyclicBound
import JointSum
import ShiftNil
import Spectral

/-!
# Generic reducedness forces a small joint centralizer

The reduction uses only the generalized eigenspaces of the first matrix.
On each such block the generic tangent condition forces both remaining
matrices to be nilpotent after scalar shifts.  The two-end argument then
forces one of the two cyclicity tests.
-/
noncomputable section
namespace CT

open Module

variable {N n : ℕ} {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]
local notation "M" => Matrix (Fin n) (Fin n) K

omit [Algebra ℂ K] [CharZero K] in
private theorem shift_pair (X Y : M) (α β : K) (h : X*Y=Y*X) :
    (X-α•(1:M))*(Y-β•(1:M)) = (Y-β•(1:M))*(X-α•(1:M)) := by
  simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one,
    h, smul_smul, mul_comm α β]
  abel

private theorem block_joint_bound (T : TripleMat N K) (X Y Z : M) (α : K)
    (I : Matrix (Fin N) (Fin n) K) (P : Matrix (Fin n) (Fin N) K)
    (hP : RingHom.ker (tripleEval T) ∈ (tripleIdeal N).minimalPrimes)
    (hI : LocalEquality (tripleIdeal N) (RingHom.ker (tripleEval T)) hP.isPrime)
    (hPI : P*I=1)
    (hi : ∀ s, T s*I=I*blockTriple X Y Z α 0 0 s)
    (hp : ∀ s, P*T s=blockTriple X Y Z α 0 0 s*P)
    (hXY : X*Y=Y*X) (hXZ : X*Z=Z*X) (hYZ : Y*Z=Z*Y)
    (hn : 0<n) (hX : IsNilpotent X) :
    finrank K (jointCentralizer K X Y) ≤ n := by
  obtain ⟨β,γ,hY,hZ⟩ := block_shift_nil T X Y Z I P α hP hI hPI hi hp hXY hYZ hXZ.symm hX
  let U := Y - β • (1:M)
  let V := Z - γ • (1:M)
  have hXU : X*U=U*X := by simpa [U] using shift_pair X Y 0 β hXY
  have hXV : X*V=V*X := by simpa [V] using shift_pair X Z 0 γ hXZ
  have hUV : U*V=V*U := shift_pair Y Z β γ hYZ
  have hs : blockTriple X U V α β γ = blockTriple X Y Z α 0 0 := by
    simp [blockTriple,U,V]
  have cover := block_cover' T X U V I P α β γ hP hI hPI
    (by rw [hs]; exact hi) (by rw [hs]; exact hp)
  obtain ⟨r,Q,ip,im,pp,pm,hQ,hp',hm',hpi,hmi⟩ := chooseFrames X
  have hr := frame_pos_of_nilpotent X Q ip pp hn hX hp'
  have hj : jointCentralizer K X U = jointCentralizer K X Y := by
    simpa [U] using jointCentralizer_shift X Y 0 β
  rw [← hj]
  rcases one_end_regular X U V Q ip im pp pm hXU hXV hUV hZ hQ hp' hm' hpi hmi hr cover with
      hreg | hreg
  · exact finrank_jointCentralizer_le_of_cyclic X U Q ip pp hX hY hXU hQ hp' hpi hr hreg
  · exact finrank_jointCentralizer_le_of_cocyclic X U Q im pm hX hY hXU hQ hm' hmi hr hreg

/-- Over an algebraically closed extension of ℂ, at any generically reduced
component, the first two matrices have joint centralizer of dimension at most N. -/
theorem generic_joint_bound [IsAlgClosed K] (T : TripleMat N K)
    (hP : RingHom.ker (tripleEval T) ∈ (tripleIdeal N).minimalPrimes)
    (hI : LocalEquality (tripleIdeal N) (RingHom.ker (tripleEval T)) hP.isPrime) :
    finrank K (jointCentralizer K (T 0) (T 1)) ≤ N := by
  have hc := (tripleIdeal_le_ker_iff T).mp hP.le
  have h01 : T 0*T 1=T 1*T 0 := hc 0
  have h12 : T 1*T 2=T 2*T 1 := hc 1
  have h20 : T 2*T 0=T 0*T 2 := hc 2
  obtain ⟨d⟩ := spectral_exists (T 0)
  apply finrank_jointCentralizer_le_of_spectral h01 d
  intro i
  let A := d.P i * T 0 * d.I i
  let Y := d.P i * T 1 * d.I i
  let Z := d.P i * T 2 * d.I i
  let X := A - d.mu i • 1
  have hA : A * Y = Y * A := spectral_commute d i _ _ rfl h01.symm h01
  have hB : A * Z = Z * A := spectral_commute d i _ _ rfl h20 h20.symm
  have hC : Y * Z = Z * Y := spectral_commute d i _ _ h01.symm h20 h12
  have hXY : X*Y=Y*X := by simpa [X] using shift_pair A Y (d.mu i) 0 hA
  have hXZ : X*Z=Z*X := by simpa [X] using shift_pair A Z (d.mu i) 0 hB
  have hT (s : Fin 3) : T s * T 0 = T 0 * T s := by
    fin_cases s
    · rfl
    · exact h01.symm
    · exact h20
  have hs (s : Fin 3) : blockTriple X Y Z (d.mu i) 0 0 s = d.P i * T s * d.I i := by
    have he : blockTriple X Y Z (d.mu i) 0 0 = ![A,Y,Z] := by simp [blockTriple,X]
    rw [he]
    fin_cases s <;> rfl
  have hi (s : Fin 3) : T s * d.I i = d.I i * blockTriple X Y Z (d.mu i) 0 0 s := by
    rw [hs]
    exact (spectral_intertwine d i _ (hT s)).symm
  have hp (s : Fin 3) : d.P i * T s = blockTriple X Y Z (d.mu i) 0 0 s * d.P i := by
    rw [hs]
    exact (spectral_project d i _ (hT s)).symm
  have hj : jointCentralizer K X Y = jointCentralizer K A Y := by
    simpa [X] using jointCentralizer_shift A Y (d.mu i) 0
  change finrank K (jointCentralizer K A Y) ≤ d.k i
  rw [← hj]
  exact block_joint_bound T X Y Z (d.mu i) (d.I i) (d.P i) hP hI (d.PI i) hi hp
    hXY hXZ hC (d.pos i) (d.nil i)

end CT
end

#print axioms CT.generic_joint_bound
