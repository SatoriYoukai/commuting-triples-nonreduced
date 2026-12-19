import Block
import BlockTest
import EndObstruction

/-!
# A criterion for nonreducedness of the commuting-triple scheme

This module proves a conditional theorem at a minimal prime of the actual
three commutator ideal over ℂ.  It does not construct a minimal prime
carrying the required block, in dimension 32 or any other dimension.
-/
namespace CT
noncomputable section

variable {N : ℕ} {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]

/-- In an endpoint basis the first matrix is constant for all ℂ-derivations
and its nilpotency index is strictly smaller than the dimension. -/
structure SmallEnd {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) : Prop where
  commute : A * B = B * A
  nil : IsNilpotent B
  fixed : ∀ D : Derivation ℂ K K, A.map D = 0
  index : ∃ m : ℕ, m + 1 < r ∧ A ^ (m + 1) = 0 ∧ A ^ m ≠ 0

theorem SmallEnd.test {r : ℕ} {A B : Matrix (Fin r) (Fin r) K} (e : SmallEnd A B) :
    ∃ E, EndTest A B E := by
  obtain ⟨m,hm,hz,hn⟩ := e.index
  obtain ⟨E,hc,hs,he,hi,hD⟩ := endpoint_block_test ℂ A m (by simpa using hm) hz hn
  exact ⟨E,e.commute,e.nil,hc,hs,he,hi,fun D => ⟨e.fixed D,hD D (e.fixed D)⟩⟩

/-- A split summand, scalar translations and compatible bases for its two
end actions.  All frame and differential hypotheses are listed explicitly. -/
structure BlockWitness (T : TripleMat N K) where
  n : ℕ
  r : ℕ
  X : Matrix (Fin n) (Fin n) K
  Y : Matrix (Fin n) (Fin n) K
  Z : Matrix (Fin n) (Fin n) K
  α : K
  β : K
  γ : K
  I : Matrix (Fin N) (Fin n) K
  P : Matrix (Fin n) (Fin N) K
  split : P * I = 1
  incl : ∀ s, T s * I = I * blockTriple X Y Z α β γ s
  proj : ∀ s, P * T s = blockTriple X Y Z α β γ s * P
  xy : X * Y = Y * X
  xz : X * Z = Z * X
  yz : Y * Z = Z * Y
  fixedX : ∀ D : Derivation ℂ K K, X.map D = 0
  Q : Matrix (Fin n) (Fin n) K
  ip : Matrix (Fin n) (Fin r) K
  im : Matrix (Fin n) (Fin r) K
  pp : Matrix (Fin r) (Fin n) K
  pm : Matrix (Fin r) (Fin n) K
  innerInv : X * Q * X = X
  plus : ip * pp = 1 - X * Q
  minus : im * pm = 1 - Q * X
  rightPlus : pp * ip = 1
  rightMinus : pm * im = 1
  fixedEnds : ∀ D : Derivation ℂ K K, (ip*pp).map D = 0 ∧ (im*pm).map D = 0
  smallPlus : SmallEnd (pp*Y*ip) (pp*Z*ip)
  smallMinus : SmallEnd (pm*Y*im) (pm*Z*im)

/-- A minimal prime with the specified block cannot coincide with the
commutator ideal after localization at that prime. -/
theorem local_inequality_of_block (T : TripleMat N K)
    (hp : RingHom.ker (tripleEval T) ∈ (tripleIdeal N).minimalPrimes) (b : BlockWitness T) :
    ¬ LocalEquality (tripleIdeal N) (RingHom.ker (tripleEval T)) hp.isPrime := by
  intro hI
  obtain ⟨Ep,ep⟩ := b.smallPlus.test
  obtain ⟨Em,em⟩ := b.smallMinus.test
  obtain ⟨t,ht,hout⟩ := actor_obstruction b.X b.Y b.Z b.Q b.ip b.im b.pp b.pm Ep Em
    b.xy b.xz b.yz b.innerInv b.plus b.minus b.rightPlus b.rightMinus b.fixedEnds ep em
  exact hout (block_cover T b.X b.Y b.Z b.I b.P b.α b.β b.γ hp hI b.split b.incl b.proj b.fixedX t ht)

/-- Conditional nonradicality for the full complex polynomial ideal. -/
theorem nonradical_of_block (T : TripleMat N K)
    (hp : RingHom.ker (tripleEval T) ∈ (tripleIdeal N).minimalPrimes) (b : BlockWitness T) :
    ¬ (tripleIdeal N).IsRadical :=
  fun hI => local_inequality_of_block T hp b (localEquality_of_radical hI hp)

end
end CT

#print axioms CT.local_inequality_of_block
#print axioms CT.nonradical_of_block
