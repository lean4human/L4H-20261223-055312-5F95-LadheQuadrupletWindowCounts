import Sift
import Target
namespace Grove
open Delta
def mask := stripes 1 610000 ^^^ 3
def flags :=
  let c := crossed 781
  mask &&& (mask ^^^ (c ||| (c >>> 2) ||| (c >>> 6) ||| (c >>> 8)))

def encode : List ℕ → ℕ
| [] => 0
| x::xs => 2^x ||| encode xs

theorem enc (xs : List ℕ) (i : ℕ) : (encode xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih => rw [encode,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]; grind

theorem flag {i : ℕ} (a : 2 ≤ i) (l : i < 610000) :
    flags.testBit i = true ↔ quadStart i := by
  have w : mask.testBit i = true := by
    rw [mask,Nat.testBit_xor,(stripeBit (by decide : 0 < 1)
      (by omega : i < 1*610000)).mpr (one_dvd i)]
    have e : 3 < (2:ℕ)^i := lt_of_lt_of_le (by decide : 3 < (2:ℕ)^2)
      (Nat.pow_le_pow_right (by decide) a)
    rw [Nat.testBit_lt_two_pow e]
    rfl
  simp only [flags,Nat.testBit_and,w,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    Bool.true_and]
  unfold quadStart
  rw [← sift a (by unfold size; omega),← sift (by omega : 2 ≤ i+2) (by unfold size; omega),
    ← sift (by omega : 2 ≤ i+6) (by unfold size; omega),
    ← sift (by omega : 2 ≤ i+8) (by unfold size; omega)]
  simp [Nat.add_comm,and_assoc]
end Grove
