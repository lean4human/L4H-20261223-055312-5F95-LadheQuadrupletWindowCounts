import Target
namespace Grove
def cover : ℕ → ℕ → ℕ
| 0, a => a+1
| n+1, a => cover n a * cover n (a+2^n)

def four (x : ℕ) := x*(x+2)*((x+6)*(x+8))

def span (k : ℕ) := 2^(20*2^k)

def grow : ℕ → ℕ → ℕ → ℕ × ℕ
| 0, a, v => let x := a+30*(v+1); (x,four x)
| k+1, a, v =>
  let b := grow k a (v % span k)
  let c := grow k b.1 (v / span k)
  (c.1,b.2*c.2)

def check (k a v z : ℕ) : Bool :=
  let b := grow k a v
  b.1 == z && Nat.gcd b.2 (cover 17 0) == 1
end Grove
