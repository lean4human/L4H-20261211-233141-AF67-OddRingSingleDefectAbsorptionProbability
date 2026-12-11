import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (p : ℝ), 1 ≤ m → 0 < p → p < 1 →
    let Site := Fin (2 * m + 1)
    let Config := Site → Bool
    letI : DecidableEq Config := Classical.decEq Config
    let q : ℝ := 1 - p
    let allOnes : Config := fun _ => true
    let transition : Matrix Config Config ℝ := fun x y =>
      Finset.univ.prod fun i : Site =>
        let left := x (i - 1)
        let right := x (i + 1)
        if left = right then
          if y i = left then 1 else 0
        else
          if y i = x i then p else q
    let proposedProbability : ℝ :=
      q ^ (2 * m) /
        (2 * (Finset.range (m + 1)).sum (fun k => q ^ (2 * (m - k)) * p ^ (2 * k)) -
          p ^ (2 * m))
    ∀ j : Site,
      let defect : Config := fun i => decide (i = j)
      Filter.Tendsto (fun t : ℕ => (transition ^ t) defect allOnes)
        Filter.atTop (nhds proposedProbability)
