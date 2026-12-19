import Fiber

noncomputable section
namespace CT

open Module

variable (K : Type*) [Field K] {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]

/-- Write an r-by-r matrix in ambient coordinates. The two frames may differ. -/
def frameLift (i : Matrix n r K) (p : Matrix r n K) :
    Matrix r r K →ₗ[K] Matrix n n K where
  toFun A := i * A * p
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' a A := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

@[simp] theorem frameLift_apply (i : Matrix n r K) (p : Matrix r n K) (A : Matrix r r K) :
    frameLift K i p A = i * A * p := rfl

theorem finrank_ann_frames (X Q : Matrix n n K) (ip im : Matrix n r K) (pp pm : Matrix r n K)
    (h : X * Q * X = X) (hp : ip * pp = 1 - X * Q) (hm : im * pm = 1 - Q * X)
    (hpi : pp * ip = 1) (hmi : pm * im = 1) :
    finrank K (ann K X) = Fintype.card r ^ 2 := by
  have hinv : Function.LeftInverse (fun c => pm * c * ip) (frameLift K im pp) := by
    intro A
    change pm * (im * A * pp) * ip = A
    rw [← Matrix.mul_assoc pm, ← Matrix.mul_assoc pm, hmi, Matrix.one_mul,
      Matrix.mul_assoc, hpi, Matrix.mul_one]
  have hXim : X * im = 0 := by
    calc
      X * im = X * (im * pm) * im := by
        rw [Matrix.mul_assoc X (im * pm), Matrix.mul_assoc im, hmi, Matrix.mul_one]
      _ = 0 := by
        rw [hm, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc X Q X, h, sub_self,
          Matrix.zero_mul]
  have hppX : pp * X = 0 := by
    calc
      pp * X = pp * ((ip * pp) * X) := by
        rw [← Matrix.mul_assoc pp, ← Matrix.mul_assoc pp, hpi, Matrix.one_mul]
      _ = 0 := by rw [hp, Matrix.sub_mul, Matrix.one_mul, h, sub_self, Matrix.mul_zero]
  have hrange : LinearMap.range (frameLift K im pp) = ann K X := by
    ext c
    constructor
    · rintro ⟨A, rfl⟩
      rw [mem_ann, frameLift_apply]
      constructor
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hXim, Matrix.zero_mul, Matrix.zero_mul]
      · rw [Matrix.mul_assoc, hppX, Matrix.mul_zero]
    · intro hc
      rw [mem_ann] at hc
      refine ⟨pm * c * ip, ?_⟩
      rw [frameLift_apply, ← Matrix.mul_assoc im, ← Matrix.mul_assoc im,
        Matrix.mul_assoc _ ip pp, hm, hp, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc Q X c, hc.1, Matrix.mul_zero, sub_zero, Matrix.mul_sub,
        Matrix.mul_one, ← Matrix.mul_assoc c X Q, hc.2, Matrix.zero_mul, sub_zero]
  rw [← hrange, LinearMap.finrank_range_of_inj hinv.injective, Module.finrank_matrix,
    CommSemiring.finrank_self, mul_one, pow_two]

/-- The two end actions, each a pair of matrices, in ambient coordinates. -/
def framePairs (ip im : Matrix n r K) (pp pm : Matrix r n K) :
    ((Matrix r r K × Matrix r r K) × (Matrix r r K × Matrix r r K)) →ₗ[K]
      (Matrix n n K × Matrix n n K × Matrix n n K × Matrix n n K) where
  toFun d := (ip * d.1.1 * pp, ip * d.1.2 * pp, im * d.2.1 * pm, im * d.2.2 * pm)
  map_add' d e := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul, Prod.mk_add_mk]
  map_smul' a d := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.smul_mul,
      Prod.smul_mk, RingHom.id_apply]

@[simp] theorem framePairs_apply (ip im : Matrix n r K) (pp pm : Matrix r n K)
    (A B A' B' : Matrix r r K) :
    framePairs K ip im pp pm ((A, B), (A', B')) =
      (ip * A * pp, ip * B * pp, im * A' * pm, im * B' * pm) := rfl

theorem framePairs_bound (X Q : Matrix n n K) (ip im : Matrix n r K) (pp pm : Matrix r n K)
    (h : X * Q * X = X) (hp : ip * pp = 1 - X * Q) (hm : im * pm = 1 - Q * X)
    (hpi : pp * ip = 1) (hmi : pm * im = 1)
    (S T : Submodule K (Matrix r r K × Matrix r r K))
    (hs : finrank K S + 2 ≤ Fintype.card r ^ 2)
    (ht : finrank K T + 2 ≤ Fintype.card r ^ 2) :
    finrank K ((S.prod T).map (framePairs K ip im pp pm)) + 4 ≤ 2 * finrank K (ann K X) := by
  rw [finrank_ann_frames K X Q ip im pp pm h hp hm hpi hmi]
  have hprod := (S.subtype.prodMap T.subtype).finrank_range_le
  rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype,
    Module.finrank_prod] at hprod
  have hmap := Submodule.finrank_map_le (framePairs K ip im pp pm) (S.prod T)
  omega

/-- Compatible ambient end actions are recovered from their compressed pairs. -/
theorem mem_framePairs (X Q : Matrix n n K) (ip im : Matrix n r K) (pp pm : Matrix r n K)
    (hp : ip * pp = 1 - X * Q) (hm : im * pm = 1 - Q * X)
    (S T : Submodule K (Matrix r r K × Matrix r r K))
    (y y' z z' : Matrix n n K)
    (hy : (1 - X * Q) * y * X = 0) (hy' : X * y' * (1 - Q * X) = 0)
    (hz : (1 - X * Q) * z * X = 0) (hz' : X * z' * (1 - Q * X) = 0)
    (hs : (pp * y * ip, pp * z * ip) ∈ S)
    (ht : (pm * y' * im, pm * z' * im) ∈ T) :
    ((1 - X * Q) * y, (1 - X * Q) * z, y' * (1 - Q * X), z' * (1 - Q * X)) ∈
      (S.prod T).map (framePairs K ip im pp pm) := by
  have plus (a : Matrix n n K) (ha : (1 - X * Q) * a * X = 0) :
      ip * (pp * a * ip) * pp = (1 - X * Q) * a := by
    rw [← Matrix.mul_assoc ip, ← Matrix.mul_assoc ip, Matrix.mul_assoc _ ip pp, hp,
      mul_sub, mul_one, ← mul_assoc _ X Q, ha, zero_mul, sub_zero]
  have minus (a : Matrix n n K) (ha : X * a * (1 - Q * X) = 0) :
      im * (pm * a * im) * pm = a * (1 - Q * X) := by
    rw [← Matrix.mul_assoc im, ← Matrix.mul_assoc im, Matrix.mul_assoc _ im pm, hm,
      mul_assoc, sub_mul, one_mul, mul_assoc Q X, ← mul_assoc X a, ha, mul_zero, sub_zero]
  refine ⟨((pp * y * ip, pp * z * ip), (pm * y' * im, pm * z' * im)), ⟨hs, ht⟩, ?_⟩
  rw [framePairs_apply, plus y hy, plus z hz, minus y' hy', minus z' hz']

end CT
