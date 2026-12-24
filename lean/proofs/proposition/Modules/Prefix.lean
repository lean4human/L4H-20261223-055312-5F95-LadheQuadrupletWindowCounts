import Small
import Sound
namespace Grove
open Finset
open scoped Classical

def below (n : ℕ) := (small.filter (fun x => decide (x < n))).length
def inside (p : ℕ) := small.filter (fun x => decide (p+8 < x ∧ x < 2*(p+8)))
def start (k : ℕ) := small[k]?.getD 0
def value (k : ℕ) := (inside (start k)).length

theorem count_eq (n : ℕ) (h : n ≤ 610000) : cnt n = below n := by
  unfold cnt below
  rw [Nat.count_eq_card_filter_range,← List.toFinset_card_of_nodup (nodup.filter _)]
  congr 1
  ext x
  simp only [mem_filter,mem_range,List.mem_toFinset,List.mem_filter,member,decide_eq_true_eq]
  grind

theorem window_eq (p : ℕ) (h : 2*(p+8) ≤ 610000) :
    quadWindow p = (inside p).toFinset := by
  ext x
  simp only [quadWindow,mem_filter,mem_range,List.mem_toFinset,inside,List.mem_filter,member,
    decide_eq_true_eq]
  grind

theorem info : (List.range 71).all (fun k => decide (start k ∈ small ∧
    2*(start k + 8) ≤ 610000 ∧ below (start k) = k)) = true := by decide +kernel

theorem index_eq (k : ℕ) (l : k < 71) :
    quadAt (k+1) = start k ∧ windowCount (k+1) = value k := by
  obtain ⟨m,u,t⟩ := of_decide_eq_true (List.all_eq_true.mp info k (List.mem_range.mpr l))
  have f := member.mp m
  have e : cnt (start k) = k := (count_eq _ f.2.le).trans t
  have g : quadAt (k+1) = start k := by
    have r := Nat.nth_count f.1
    change Nat.nth quadStart (cnt (start k)) = start k at r
    rw [e] at r
    exact r
  refine ⟨g,?_⟩
  rw [windowCount,g,window_eq _ u]
  exact List.toFinset_card_of_nodup (nodup.filter _)

theorem at71 : cnt (300491+1) = 71 := by
  rw [count_eq _ (by decide)]
  decide +kernel

theorem example3 : quadAt 3 = 101 ∧ quadWindow (quadAt 3) = {191} := by
  rw [(index_eq 2 (by decide)).1,window_eq _ (by decide +kernel)]
  decide +kernel
end Grove
