import Mathlib

namespace OddRing

private theorem scaled_diff (m : ℕ) (p : ℝ) (h : ℕ → ℝ)
    (step : ∀ k, 1 ≤ k → k ≤ m →
      h k = p^2 * h (k-1) + 2*p*(1-p)*h k + (1-p)^2*h (k+1))
    (k : ℕ) (hk : k ≤ m) :
    (1-p)^(2*k) * (h (k+1) - h k) = p^(2*k) * (h 1 - h 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := step (k+1) (by omega) hk
    rw [Nat.add_sub_cancel] at hs
    have hd : (1-p)^2 * (h (k+1+1) - h (k+1)) = p^2 * (h (k+1) - h k) := by
      linear_combination -hs
    rw [Nat.mul_succ, pow_add, pow_add, mul_assoc, hd, mul_left_comm,
      ih (by omega)]
    ring

private theorem scaled_sum (m : ℕ) (p : ℝ) (h : ℕ → ℝ)
    (step : ∀ k, 1 ≤ k → k ≤ m →
      h k = p^2 * h (k-1) + 2*p*(1-p)*h k + (1-p)^2*h (k+1)) :
    (1-p)^(2*m) * (h (m+1) - h 0) =
      (Finset.range (m+1)).sum (fun k => (1-p)^(2*(m-k))*p^(2*k)) * (h 1 - h 0) := by
  rw [← Finset.sum_range_sub h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have e : 2*m = 2*(m-k) + 2*k := by omega
  rw [e, pow_add, mul_assoc, scaled_diff m p h step k le, mul_assoc]

theorem solve (m : ℕ) (p : ℝ) (hm : 1 ≤ m) (hp : 0 < p) (hp1 : p < 1)
    (H : Bool → ℕ → ℝ) (zero : H false 0 = 0) (one : H true 0 = 1)
    (step : ∀ b k, 1 ≤ k → k ≤ m →
      H b k = p^2 * H b (k-1) + 2*p*(1-p)*H b k + (1-p)^2*H b (k+1))
    (flip : ∀ b, H b (m+1) = H (!b) m) :
    H false 1 = (1-p)^(2*m) /
      (2 * (Finset.range (m+1)).sum (fun k => (1-p)^(2*(m-k))*p^(2*k)) - p^(2*m)) := by
  let w := fun k : ℕ => (1-p)^(2*(m-k))*p^(2*k)
  let s := (Finset.range (m+1)).sum w
  have hq : 0 < 1-p := by linarith
  have den : 0 < 2*s - p^(2*m) := by
    have lead : 0 < (Finset.range m).sum w := by
      apply Finset.sum_pos
      · intro i _
        positivity
      · exact Finset.nonempty_range_iff.mpr (by omega)
    simp only [s, w, Finset.sum_range_succ, Nat.sub_self, mul_zero, pow_zero, one_mul]
    unfold w at lead
    linarith [pow_pos hp (2*m)]
  have f := scaled_diff m p (H false) (step false) m le_rfl
  have t := scaled_diff m p (H true) (step true) m le_rfl
  have u := scaled_sum m p (H false) (step false)
  have v := scaled_sum m p (H true) (step true)
  rw [flip, Bool.not_false, zero, sub_zero] at f u
  rw [flip, Bool.not_true, one] at t v
  have init_sum : H true 1 - 1 = -H false 1 := by
    apply mul_left_cancel₀ (pow_pos hp (2*m)).ne'
    linear_combination -t - f
  rw [init_sum] at v
  change _ = s * _ at u v
  apply (eq_div_iff den.ne').mpr
  change H false 1 * (2*s - p^(2*m)) = _
  linear_combination f - u + v

end OddRing
