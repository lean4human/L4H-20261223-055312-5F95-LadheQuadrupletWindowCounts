import Sound
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Filter
namespace Grove
open Finset
open scoped Classical

def mass : List (ℕ × ℕ) → ℕ
| [] => 1
| (x,y)::xs => four x * four y * mass xs

def chain : ℕ → List (ℕ × ℕ) → Bool
| a, [] => decide (5001503861 < a)
| a, (x,y)::xs =>
  decide (2 ≤ x ∧ x < y ∧ y < 2*(a+8) ∧ y+8 ≤ 6000000000) && chain (x-8) xs

theorem four_ok {x b : ℕ} (l : 2 ≤ x) (u : x+8 ≤ 6000000000)
    (d : four x ∣ b) (h : Nat.gcd b (cover 17 0) = 1) : quadStart x := by
  unfold four at d
  have f := (dvd_mul_right _ _).trans d
  have g := (dvd_mul_left _ _).trans d
  exact ⟨prime l (by omega) ((dvd_mul_right _ _).trans f) h,
    prime (by omega) (by omega) ((dvd_mul_left _ _).trans f) h,
    prime (by omega) (by omega) ((dvd_mul_right _ _).trans g) h,
    prime (by omega) (by omega) ((dvd_mul_left _ _).trans g) h⟩

theorem reach (a p b : ℕ) (xs : List (ℕ × ℕ)) (l : a ≤ p) (u : p ≤ 5001503861)
    (t : chain a xs = true) (d : mass xs ∣ b) (h : Nat.gcd b (cover 17 0) = 1) :
    2 ≤ (quadWindow p).card := by
  induction xs generalizing a with
  | nil => simp only [chain,decide_eq_true_eq] at t; omega
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    rw [chain,Bool.and_eq_true,decide_eq_true_eq] at t
    rw [mass] at d
    rcases le_or_gt (x-8) p with e|e
    · exact ih _ e t.2 ((dvd_mul_left _ _).trans d)
    have f := (dvd_mul_right _ _).trans d
    have r := four_ok (x:=x) t.1.1 (by omega) ((dvd_mul_right _ _).trans f) h
    have s := four_ok (x:=y) (by omega) t.1.2.2.2 ((dvd_mul_left _ _).trans f) h
    have sub : ({x,y} : Finset ℕ) ⊆ quadWindow p := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,r⟩
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,s⟩
    simpa [ne_of_lt t.1.2.1] using card_le_card sub
end Grove
