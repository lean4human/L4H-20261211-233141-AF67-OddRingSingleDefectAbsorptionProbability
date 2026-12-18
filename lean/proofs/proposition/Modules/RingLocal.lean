import RingDefs

namespace OddRing

variable {m k : ℕ}

def rightEnd (i : Site m) (k : ℕ) : Site m :=
  i + ⟨(2*k-1) % (2*m+1), Nat.mod_lt _ (by omega)⟩

theorem left_iff (x i : Site m) : x = i-1 ↔ (x-i).val = 2*m := by
  have h : (i-1-i).val = 2*m := by
    rw [sub_right_comm, sub_val, sub_self]
    simp
  exact ⟨fun e => e.symm ▸ h, fun e => (sub_left_inj).mp (Fin.ext (e.trans h.symm))⟩

theorem right_iff (x i : Site m) (k : ℕ) (hkm : k ≤ m) :
    x = rightEnd i k ↔ (x-i).val = 2*k-1 := by
  have h : (rightEnd i k-i).val = 2*k-1 := by
    rw [rightEnd, add_sub_cancel_left]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨fun e => e.symm ▸ h, fun e => (sub_left_inj).mp (Fin.ext (e.trans h.symm))⟩

theorem ends_ne (i : Site m) (_hk : 1 ≤ k) (hkm : k ≤ m) :
    i-1 ≠ rightEnd i k := by
  have l := (left_iff (i-1) i).mp rfl
  rw [ne_eq, right_iff _ _ _ hkm]
  omega

theorem add_val (x : Site m) :
    (x+1).val = if x.val = 2*m then 0 else x.val+1 := by
  simp only [Fin.val_add_one, Fin.ext_iff, Fin.val_last]

def nextC (i : Site m) (k : ℕ) (b l r : Bool) : Config m :=
  if l then
    if r then C (i-1) (k+1) b else C (i-1) k b
  else
    if r then C (i+1) k b else C (i+1) (k-1) b

theorem local_step (i : Site m) (k : ℕ) (b : Bool) (hk : 1 ≤ k) (hkm : k ≤ m)
    (x : Site m) :
    (x = i-1 ∨ x = rightEnd i k → C i k b x = b ∧ C i k b (x-1) ≠ C i k b (x+1)) ∧
    (x ≠ i-1 → x ≠ rightEnd i k → C i k b (x-1) = C i k b (x+1)) := by
  simp only [ne_eq, left_iff, right_iff _ _ _ hkm]
  unfold C
  rw [sub_right_comm x 1 i, show x+1-i=x-i+1 by abel, sub_val, add_val]
  have := (x-i).isLt
  constructor
  · intro e
    rcases e with a | a <;> split_ifs <;> first | omega | simp
  · intro hl hr
    split_ifs <;> first | omega | rfl

theorem next_formula (i : Site m) (k : ℕ) (b l r : Bool) (hk : 1 ≤ k) (hkm : k ≤ m)
    (x : Site m) :
    nextC i k b l r x = if x = i-1 then (if l then !b else b)
      else if x = rightEnd i k then (if r then !b else b) else C i k b (x-1) := by
  simp only [left_iff, right_iff _ _ _ hkm]
  have := (x-i).isLt
  cases l <;> cases r <;>
    simp only [nextC, C, Bool.false_eq_true, ↓reduceIte, show x-(i+1) = x-i-1 by abel,
      show x-(i-1) = x-i+1 by abel, sub_right_comm x 1 i, sub_val, add_val] <;>
    split_ifs <;> first | omega | rfl

end OddRing
