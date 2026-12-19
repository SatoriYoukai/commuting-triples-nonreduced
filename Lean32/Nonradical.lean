import GenericBound
import FlagContradiction

/-! Nonradicality of the ideal of commutators of three generic complex matrices. -/
namespace CT

theorem exists_nonreduced_component_32 :
    ∃ (P : Ideal (TripleRing 32)) (hp : P ∈ (tripleIdeal 32).minimalPrimes), ¬ LocalEquality (tripleIdeal 32) P hp.isPrime := by
  by_contra h
  apply false_of_small_joint_centralizer
  intro K _ _ _ _ T hp
  apply generic_joint_bound T hp
  by_contra hn
  exact h ⟨RingHom.ker (tripleEval T), hp, hn⟩

theorem tripleIdeal_32_not_radical : ¬ (tripleIdeal 32).IsRadical := by
  intro h
  apply false_of_small_joint_centralizer
  intro K _ _ _ _ T hp
  exact generic_joint_bound T hp (localEquality_of_radical h hp)

theorem tripleIdeal_32_ne_radical : tripleIdeal 32 ≠ (tripleIdeal 32).radical :=
  fun he => tripleIdeal_32_not_radical (Ideal.radical_eq_iff.mp he.symm)

theorem not_all_tripleIdeals_radical :
    ¬ ∀ n : ℕ, 0 < n → tripleIdeal n = (tripleIdeal n).radical :=
  fun h => tripleIdeal_32_ne_radical (h 32 (by decide))

end CT

#print axioms CT.exists_nonreduced_component_32
#print axioms CT.tripleIdeal_32_not_radical
#print axioms CT.tripleIdeal_32_ne_radical
#print axioms CT.not_all_tripleIdeals_radical
