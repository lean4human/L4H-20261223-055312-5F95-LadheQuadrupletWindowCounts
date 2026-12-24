import Prefix
namespace Grove
def Shape (n c : ℕ) := (c = 0 ↔ n ∈ [1,2,4]) ∧ (c = 1 ↔ n ∈ [3,5,10,11])
instance (n c : ℕ) : Decidable (Shape n c) := by unfold Shape; infer_instance
theorem evaluate : (List.range 71).all (fun k => decide (Shape (k+1) (value k))) = true := by
  decide +kernel
theorem early (k : ℕ) (l : k < 71) : Shape (k+1) (windowCount (k+1)) := by
  rw [(index_eq k l).2]
  exact of_decide_eq_true (List.all_eq_true.mp evaluate k (List.mem_range.mpr l))
theorem printed :
  (List.range 71).map (fun k => windowCount (k + 1)) =
    [0,0,1,0,1,2,3,2,2,1,1,5,9,8,7,7,7,6,5,4,4,3,5,6,10,13,13,15,14,14,14,
     13,13,12,11,13,14,14,15,15,15,14,15,20,22,26,26,25,26,31,32,31,36,35,
     38,39,44,43,43,43,44,44,43,44,45,46,46,47,46,47,46] := by
  have e : (List.range 71).map (fun k => windowCount (k+1)) = (List.range 71).map value :=
    List.map_congr_left fun k h => (index_eq k (List.mem_range.mp h)).2
  rw [e]
  decide +kernel
end Grove
