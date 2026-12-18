import Mathlib

namespace OddRing

open Filter Topology

noncomputable def blend (p x y z : ℝ) : ℝ :=
  p^2 * x + 2*p*(1-p)*y + (1-p)^2*z

theorem blend_mono {p x y z a b c : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c) :
    blend p x y z ≤ blend p a b c := by
  unfold blend
  have := sub_pos.mpr hp1
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hy (by positivity))) (mul_le_mul_of_nonneg_left hz (sq_nonneg _))

theorem blend_const (p a : ℝ) : blend p a a a = a := by
  unfold blend
  ring

structure Chain (m : ℕ) (p : ℝ) (f : ℕ → Bool → ℕ → ℝ) : Prop where
  zero : ∀ t b, f t b 0 = if b then 1 else 0
  boundary : ∀ t b, f t b (m+1) = f t (!b) m
  start : ∀ b k, 1 ≤ k → k ≤ m → f 0 b k = 0
  move : ∀ t b k, 1 ≤ k → k ≤ m →
    f (t+1) b k = blend p (f t b (k-1)) (f t b k) (f t b (k+1))

variable {m : ℕ} {p : ℝ} {f : ℕ → Bool → ℕ → ℝ}

theorem through (hf : Chain m p f) (t : ℕ) (R : ℝ → Prop)
    (inner : ∀ b k, k ≤ m → R (f t b k)) (b : Bool) (k : ℕ) (hk : k ≤ m+1) :
    R (f t b k) := by
  by_cases h : k ≤ m
  · exact inner b k h
  rw [show k = m+1 by omega, hf.boundary]
  exact inner _ _ le_rfl

theorem bounded (hf : Chain m p f) (hp : 0 < p) (hp1 : p < 1) (t : ℕ) :
    ∀ b k, k ≤ m+1 → 0 ≤ f t b k ∧ f t b k ≤ 1 := by
  induction t with
  | zero =>
    apply through hf 0 (fun x => 0 ≤ x ∧ x ≤ 1)
    intro b k hk
    cases k with
    | zero => cases b <;> simp [hf.zero]
    | succ k => rw [hf.start _ _ (by omega) hk]; norm_num
  | succ t ih =>
    apply through hf (t+1) (fun x => 0 ≤ x ∧ x ≤ 1)
    intro b k hk
    by_cases e : k = 0
    · subst k
      cases b <;> simp [hf.zero]
    rw [hf.move _ _ _ (by omega) hk]
    have a := ih b (k-1) (by omega)
    have d := ih b k (by omega)
    have c := ih b (k+1) (by omega)
    constructor
    · exact (blend_const p 0).symm.le.trans (blend_mono hp hp1 a.1 d.1 c.1)
    · exact (blend_mono hp hp1 a.2 d.2 c.2).trans (blend_const p 1).le

theorem grows (hf : Chain m p f) (hp : 0 < p) (hp1 : p < 1) (t : ℕ) :
    ∀ b k, k ≤ m+1 → f t b k ≤ f (t+1) b k := by
  have aux (s : ℕ) (inner : ∀ b k, k ≤ m → f s b k ≤ f (s+1) b k) :
      ∀ b k, k ≤ m+1 → f s b k ≤ f (s+1) b k := by
    intro b k hk
    by_cases h : k ≤ m
    · exact inner b k h
    rw [show k = m+1 by omega, hf.boundary, hf.boundary]
    exact inner _ _ le_rfl
  induction t with
  | zero =>
    apply aux
    intro b k hk
    by_cases e : k = 0
    · simp [e, hf.zero]
    rw [hf.start _ _ (by omega) hk]
    exact (bounded hf hp hp1 1 b k (by omega)).1
  | succ t ih =>
    apply aux
    intro b k hk
    by_cases e : k = 0
    · simp [e, hf.zero]
    have h : 1 ≤ k := by omega
    rw [hf.move t b k h hk, hf.move (t+1) b k h hk]
    exact blend_mono hp hp1 (ih b (k-1) (by omega)) (ih b k (by omega))
      (ih b (k+1) (by omega))

noncomputable def limitValue (f : ℕ → Bool → ℕ → ℝ) (b : Bool) (k : ℕ) : ℝ :=
  ⨆ t, f t b k

theorem converges (hf : Chain m p f) (hp : 0 < p) (hp1 : p < 1)
    (b : Bool) (k : ℕ) (hk : k ≤ m+1) :
    Tendsto (fun t => f t b k) atTop (𝓝 (limitValue f b k)) := by
  have mono : Monotone (fun t => f t b k) :=
    monotone_nat_of_le_succ fun t => grows hf hp hp1 t b k hk
  apply tendsto_atTop_ciSup mono
  exact ⟨1, by rintro _ ⟨t,rfl⟩; exact (bounded hf hp hp1 t b k hk).2⟩

theorem limit_step (hf : Chain m p f) (hp : 0 < p) (hp1 : p < 1)
    (b : Bool) (k : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) :
    limitValue f b k = blend p (limitValue f b (k-1)) (limitValue f b k)
      (limitValue f b (k+1)) := by
  have left := converges hf hp hp1 b (k-1) (by omega)
  have med := converges hf hp hp1 b k (by omega)
  have right := converges hf hp hp1 b (k+1) (by omega)
  have shift := (tendsto_add_atTop_iff_nat 1).mpr med
  simp only [hf.move _ b k hk hm] at shift
  exact tendsto_nhds_unique shift
    (((left.const_mul (p^2)).add (med.const_mul (2*p*(1-p)))).add
      (right.const_mul ((1-p)^2)))

end OddRing
