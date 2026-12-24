import Table
import Pairs
import Total
namespace Grove
open scoped Classical
theorem many : 102950 ≤ cnt (5001503861+1) := by
  have r := total
  unfold Step at r
  rw [at71] at r
  omega

theorem indexed (n : ℕ) (a : 1 ≤ n) (b : n ≤ 102950) :
    quadStart (quadAt n) ∧ Shape n (windowCount n) := by
  have k : n-1 < cnt (5001503861+1) := lt_of_lt_of_le (by omega) many
  have e : ∀ hf : (Set.ofPred quadStart).Finite, n-1 < hf.toFinset.card :=
    fun hf => k.trans_le (Nat.count_le_card hf _)
  refine ⟨Nat.nth_mem _ e,?_⟩
  by_cases t : n-1 < 71
  · simpa only [Nat.sub_add_cancel a] using early (n-1) t
  have u : quadAt n < 5001503861+1 := Nat.nth_lt_of_lt_count k
  have v : 300491 ≤ quadAt n := by
    by_contra! h
    have r : cnt (quadAt n + 1) ≤ cnt 300491 := Nat.count_monotone _ h
    have s : cnt (quadAt n + 1) = n-1+1 := Nat.count_nth_succ e
    have f : cnt 300491 ≤ 71 := (Nat.count_monotone quadStart (Nat.le_succ _)).trans_eq at71
    omega
  have g : 2 ≤ windowCount n := full _ v (by omega)
  simp [Shape, show windowCount n ≠ 0 by omega, show windowCount n ≠ 1 by omega]
  omega
end Grove
