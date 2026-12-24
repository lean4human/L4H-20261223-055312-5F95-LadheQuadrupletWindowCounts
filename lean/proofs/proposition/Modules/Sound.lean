import Tree
import Mathlib.Data.Nat.Prime.Basic
namespace Grove
open scoped Classical
theorem covered (k a d : ℕ) (l : a < d) (u : d ≤ a + 2^k) :
    d ∣ cover k a := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero] at u
    rw [cover,show d = a+1 by omega]
  | succ k ih =>
    rw [cover]
    rw [pow_succ] at u
    rcases le_or_gt d (a+2^k) with t|t
    · exact dvd_mul_of_dvd_left (ih a l t) _
    exact dvd_mul_of_dvd_right (ih _ t (by omega)) _

theorem prime {x b : ℕ} (l : 2 ≤ x) (u : x ≤ 6000000000)
    (d : x ∣ b) (h : Nat.gcd b (cover 17 0) = 1) : x.Prime := by
  by_contra e
  have f := Nat.minFac_sq_le_self (by omega : 0 < x) e
  have p := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
  have t : x.minFac ≤ 0 + 2^17 := by
    by_contra! hh
    have : 131073^2 ≤ x.minFac^2 := Nat.pow_le_pow_left hh 2
    omega
  have g := Nat.dvd_gcd ((Nat.minFac_dvd x).trans d) (covered _ _ _ (by omega) t)
  rw [h,Nat.dvd_one] at g
  omega

theorem rises (k a v : ℕ) : a < (grow k a v).1 := by
  induction k generalizing a v with
  | zero => simp [grow]
  | succ k ih =>
    simp only [grow]
    exact lt_trans (ih a _) (ih _ _)

noncomputable def cnt := Nat.count quadStart
theorem sound (k a v b : ℕ) (l : 1 ≤ a) (u : (grow k a v).1 + 8 ≤ 6000000000)
    (d : (grow k a v).2 ∣ b) (h : Nat.gcd b (cover 17 0) = 1) :
    cnt (a+1) + 2^k ≤ cnt ((grow k a v).1+1) := by
  induction k generalizing a v with
  | zero =>
    let x := a+30*(v+1)
    change four x ∣ b at d
    change x+8 ≤ _ at u
    have t : a < x := rises 0 a v
    have r : quadStart x := by
      unfold four at d
      have d₁ := (dvd_mul_right _ _).trans d
      have d₂ := (dvd_mul_left _ _).trans d
      exact ⟨prime (by omega) (by omega) ((dvd_mul_right _ _).trans d₁) h,
        prime (by omega) (by omega) ((dvd_mul_left _ _).trans d₁) h,
        prime (by omega) (by omega) ((dvd_mul_right _ _).trans d₂) h,
        prime (by omega) (by omega) ((dvd_mul_left _ _).trans d₂) h⟩
    change Nat.count quadStart (a+1) + 1 ≤ Nat.count quadStart (x+1)
    rw [Nat.count_succ_eq_succ_count r]
    exact Nat.add_le_add_right (Nat.count_monotone _ t) _
  | succ k ih =>
    simp only [grow] at u d ⊢
    have f := rises k a (v % span k)
    have g := rises k (grow k a (v % span k)).1 (v / span k)
    have m := ih a (v % span k) l (by omega) ((dvd_mul_right _ _).trans d)
    have n := ih _ (v / span k) (l.trans f.le) u ((dvd_mul_left _ _).trans d)
    rw [pow_succ]
    omega

def Step (a z n : ℕ) := cnt (a+1) + n ≤ cnt (z+1)
theorem checked (k a v z n : ℕ) (l : 1 ≤ a) (u : z+8 ≤ 6000000000)
    (e : 2^k = n) (h : check k a v z = true) : Step a z n := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  rw [← h.1] at u
  rw [← h.1,← e]
  exact sound k a v _ l u (dvd_refl _) h.2

theorem concat {a b c n m : ℕ} (x : Step a b n) (y : Step b c m) : Step a c (n+m) := by
  unfold Step at *
  omega
end Grove
