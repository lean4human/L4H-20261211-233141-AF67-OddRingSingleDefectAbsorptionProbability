import RingLocal

namespace OddRing

variable {m k : ℕ}

theorem next_left (i : Site m) (b l r : Bool) (hk : 1 ≤ k) (hkm : k ≤ m) :
    nextC i k b l r (i-1) = if l then !b else b := by
  rw [next_formula i k b l r hk hkm, ite_eq_left rfl]

theorem next_right (i : Site m) (b l r : Bool) (hk : 1 ≤ k) (hkm : k ≤ m) :
    nextC i k b l r (rightEnd i k) = if r then !b else b := by
  rw [next_formula i k b l r hk hkm, ite_eq_right (ends_ne i hk hkm).symm, ite_eq_left rfl]

def prob (p : ℝ) (l : Bool) : ℝ := if l then 1-p else p

theorem at_next (p : ℝ) (i : Site m) (b l r : Bool) (hk : 1 ≤ k) (hkm : k ≤ m) :
    transition m p (C i k b) (nextC i k b l r) = prob p l * prob p r := by
  have hl := (local_step i k b hk hkm (i-1)).1 (Or.inl rfl)
  have hr := (local_step i k b hk hkm (rightEnd i k)).1 (Or.inr rfl)
  have hlw : weight p (C i k b) (i-1) (nextC i k b l r (i-1)) = prob p l := by
    rw [weight, ite_eq_right hl.2, hl.1, next_left i b l r hk hkm]
    cases l <;> simp [prob]
  have hrw : weight p (C i k b) (rightEnd i k) (nextC i k b l r (rightEnd i k)) =
      prob p r := by
    rw [weight, ite_eq_right hr.2, hr.1, next_right i b l r hk hkm]
    cases r <;> simp [prob]
  change (∏ a, weight p (C i k b) a (nextC i k b l r a)) = _
  have hrmem : rightEnd i k ∈ Finset.univ.erase (i-1) := by
    exact Finset.mem_erase.mpr ⟨(ends_ne i hk hkm).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (i-1)), hlw,
    ← Finset.mul_prod_erase _ _ hrmem, hrw, Finset.prod_eq_one, mul_one]
  intro a ha
  obtain ⟨neR, hm⟩ := Finset.mem_erase.mp ha
  have neL := (Finset.mem_erase.mp hm).1
  rw [weight, ite_eq_left ((local_step i k b hk hkm a).2 neL neR),
    next_formula i k b l r hk hkm, ite_eq_right neL, ite_eq_right neR, ite_eq_left rfl]

theorem support_next (p : ℝ) (i : Site m) (b : Bool) (hk : 1 ≤ k) (hkm : k ≤ m)
    (y : Config m) (hy : transition m p (C i k b) y ≠ 0) :
    y = nextC i k b (y (i-1) != b) (y (rightEnd i k) != b) := by
  funext a
  rw [next_formula i k b _ _ hk hkm]
  split
  · subst a
    cases b <;> cases y (i-1) <;> rfl
  rename_i neL
  split
  · subst a
    cases b <;> cases y (rightEnd i k) <;> rfl
  rename_i neR
  by_contra hn
  apply hy
  change (∏ x, weight p (C i k b) x (y x)) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  rw [weight, ite_eq_left ((local_step i k b hk hkm a).2 neL neR), ite_eq_right hn]

theorem step {m k : ℕ} (p : ℝ) (i : Site m) (b : Bool) (hk : 1 ≤ k) (hkm : k ≤ m)
    (F : Config m → ℝ) :
    ∑ y, transition m p (C i k b) y * F y =
      p^2 * F (C (i+1) (k-1) b) + p*(1-p) * F (C (i+1) k b) +
      p*(1-p) * F (C (i-1) k b) + (1-p)^2 * F (C (i-1) (k+1) b) := by
  classical
  let f : Bool × Bool → Config m := fun t => nextC i k b t.1 t.2
  have hinj : Function.Injective f := by
    rintro ⟨l,r⟩ ⟨l',r'⟩ he
    have hleft := congrFun he (i-1)
    have hright := congrFun he (rightEnd i k)
    dsimp [f] at hleft hright
    rw [next_left i b l r hk hkm, next_left i b l' r' hk hkm] at hleft
    rw [next_right i b l r hk hkm, next_right i b l' r' hk hkm] at hright
    apply Prod.ext
    · cases l <;> cases l' <;> simp_all
    · cases r <;> cases r' <;> simp_all
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
    Finset.sum_image hinj.injOn]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, f, at_next p i b _ _ hk hkm]
    simp only [nextC, prob, Bool.false_eq_true, ↓reduceIte]
    ring
  · intro y _ hn
    have he : transition m p (C i k b) y = 0 := by
      by_contra hy
      apply hn
      exact Finset.mem_image.mpr
        ⟨(y (i-1) != b, y (rightEnd i k) != b), Finset.mem_univ _,
          (support_next p i b hk hkm y hy).symm⟩
    rw [he, zero_mul]

end OddRing
