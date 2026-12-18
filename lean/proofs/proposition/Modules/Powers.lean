import RingDefs
import RingLimit
import Algebra

namespace OddRing

open Filter Topology

variable {m : ℕ} {p : ℝ}

noncomputable def absorptionAt (m : ℕ) (p : ℝ) (t : ℕ) (x : Config m) : ℝ :=
  letI : DecidableEq (Config m) := Classical.decEq _
  (transition m p ^ t) x (fun _ => true)

theorem prob_start (x : Config m) (h : x ≠ fun _ => true) :
    absorptionAt m p 0 x = 0 := by
  let _ : DecidableEq (Config m) := Classical.decEq _
  simp [absorptionAt, h]

theorem prob_next (t : ℕ) (x : Config m) :
    absorptionAt m p (t+1) x = ∑ y, transition m p x y * absorptionAt m p t y := by
  let _ : DecidableEq (Config m) := Classical.decEq _
  simp only [absorptionAt]
  rw [pow_succ', Matrix.mul_apply]

theorem prob_fixed (t : ℕ) (b : Bool) :
    absorptionAt m p t (fun _ => b) = if b then 1 else 0 := by
  let _ : DecidableEq (Config m) := Classical.decEq _
  induction t with
  | zero =>
    cases b
    · exact prob_start _ (fun e => Bool.false_ne_true (congrFun e 0))
    · simp [absorptionAt]
  | succ t ih =>
    rw [prob_next, Finset.sum_eq_single_of_mem (fun _ => b) (Finset.mem_univ _)]
    · simp [transition, weight, ih]
    · intro y _ hy
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
      have h : transition m p (fun _ => b) y = 0 := by
        unfold transition
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [weight, hi]
      rw [h, zero_mul]

def Dynamics (m : ℕ) (p : ℝ) : Prop :=
  ∀ (k : ℕ) (i : Site m) (b : Bool), 1 ≤ k → k ≤ m → ∀ F : Config m → ℝ,
  ∑ y, transition m p (C i k b) y * F y =
    p^2 * F (C (i+1) (k-1) b) + p*(1-p) * F (C (i+1) k b) +
      p*(1-p) * F (C (i-1) k b) + (1-p)^2 * F (C (i-1) (k+1) b)

noncomputable def value (m : ℕ) (p : ℝ) (t : ℕ) (b : Bool) (k : ℕ) : ℝ :=
  absorptionAt m p t (C (0 : Site m) k b)

theorem representative (dyn : Dynamics m p) (t : ℕ) :
    ∀ (i : Site m) (b : Bool) (k : ℕ), k ≤ m+1 →
      absorptionAt m p t (C i k b) = value m p t b k := by
  have extend (s : ℕ)
      (inner : ∀ (i : Site m) (b : Bool) (k : ℕ), k ≤ m →
        absorptionAt m p s (C i k b) = value m p s b k) :
      ∀ (i : Site m) (b : Bool) (k : ℕ), k ≤ m+1 →
        absorptionAt m p s (C i k b) = value m p s b k := by
    intro i b k hk
    by_cases ok : k ≤ m
    · exact inner i b k ok
    rw [show k=m+1 by omega, value, C_big, C_big, inner _ _ _ le_rfl, inner _ _ _ le_rfl]
  induction t with
  | zero =>
    apply extend
    intro i b k hk
    by_cases z : k = 0
    · simp [z,value,C_zero]
    rw [value, prob_start _ (C_ne _ _ (by omega) hk), prob_start _ (C_ne _ _ (by omega) hk)]
  | succ t ih =>
    apply extend
    intro i b k hk
    by_cases z : k = 0
    · simp [z,value,C_zero]
    have lo : 1 ≤ k := by omega
    rw [value, prob_next, prob_next, dyn k i b lo hk, dyn k 0 b lo hk]
    simp only [ih _ b (k-1) (by omega), ih _ b k (by omega), ih _ b (k+1) (by omega)]

theorem chain (dyn : Dynamics m p) : Chain m p (value m p) where
  zero t b := by rw [value, C_zero, prob_fixed]
  boundary t b := by
    rw [value, C_big, representative dyn t _ _ _ (by omega)]
  start b k hk hkm := prob_start _ (C_ne _ _ hk hkm)
  move t b k hk hkm := by
    rw [value, prob_next, dyn k 0 b hk hkm]
    simp only [representative dyn t _ b (k-1) (by omega), representative dyn t _ b k (by omega),
      representative dyn t _ b (k+1) (by omega)]
    unfold blend
    ring

theorem result (hm : 1 ≤ m) (hp : 0 < p) (hp1 : p < 1)
    (dyn : Dynamics m p) (i : Site m) :
    Tendsto (fun t => absorptionAt m p t (fun a => decide (a = i))) atTop
      (𝓝 ((1-p)^(2*m) /
        (2 * (Finset.range (m+1)).sum (fun k => (1-p)^(2*(m-k))*p^(2*k)) - p^(2*m)))) := by
  have h := chain dyn
  have endpt (b : Bool) : limitValue (value m p) b 0 = if b then 1 else 0 := by
    simp [limitValue, h.zero]
  have flip (b : Bool) : limitValue (value m p) b (m+1) = limitValue (value m p) (!b) m := by
    simp only [limitValue, h.boundary]
  have eq := solve m p hm hp hp1 (limitValue (value m p)) (endpt false) (endpt true)
    (limit_step h hp hp1) flip
  rw [← eq, ← C_defect]
  simp only [representative dyn _ i false 1 (by omega)]
  exact converges h hp hp1 _ _ (by omega)

end OddRing
