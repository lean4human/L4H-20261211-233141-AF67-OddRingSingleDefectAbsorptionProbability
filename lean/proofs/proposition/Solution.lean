import Target
import Powers
import RingStep

open OddRing

theorem wishpool_solution : wishpool_target_prop := by
  intro m p hm hp hp1
  dsimp only
  intro j
  have dyn : Dynamics m p := by
    intro k i b hk hkm F
    exact OddRing.step p i b hk hkm F
  exact OddRing.result hm hp hp1 dyn j
