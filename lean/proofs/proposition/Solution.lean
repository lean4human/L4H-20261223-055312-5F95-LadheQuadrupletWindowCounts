import Target
import Finish

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨Grove.indexed,Grove.printed,Grove.example3.1,?_,?_,Grove.example3.2⟩ <;>
    rw [Grove.example3.1]
