import FlagJordan
import FlagUpper
import FlagLower
import FlagLift
import FlagVars

/-!
# The dimension obstruction in size 32

Rational recovery provides 1091 independent parameters. The derivative
image bound at a generic point whose joint centralizer has dimension at
most 32 is 32² + 2·32 = 1088. Thus at least one minimal prime violates
that centralizer bound.
-/

namespace CT

open Module

theorem false_of_small_joint_centralizer
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K] [CharZero K] [IsAlgClosed K]
      (T : TripleMat 32 K), RingHom.ker (tripleEval T) ∈ (tripleIdeal 32).minimalPrimes →
      finrank K (jointCentralizer K (T 0) (T 1)) ≤ 32) : False := by
  obtain ⟨L, hL, hA, A, x, ha, hx, hrec⟩ := flag_family
  obtain ⟨f, hf⟩ := flag_extract (flagEntries A) x hx
    (fun S hs => hrec S (fun s i j => hs (s, i, j)))
  have hb := flag_specialization_bound A ha f hf (by
    intro K _ _ _ _ T ht
    exact flag_dT_bound T ((tripleIdeal_le_ker_iff T).mp ht.le)
      (flag_dX_bound (T 0)) (h K T ht))
  exact (by decide : ¬ 1091 ≤ 32 ^ 2 + 2 * 32) hb

end CT

#print axioms CT.false_of_small_joint_centralizer
