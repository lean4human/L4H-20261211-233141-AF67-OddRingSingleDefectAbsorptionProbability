import Mathlib

namespace OddRing

abbrev Site (m : ℕ) := Fin (2*m+1)
abbrev Config (m : ℕ) := Site m → Bool

def C {m : ℕ} (i : Site m) (k : ℕ) (b : Bool) : Config m :=
  fun x => if (x-i).val < 2*k ∧ (x-i).val % 2 = 0 then !b else b

def weight {m : ℕ} (p : ℝ) (x : Config m) (a : Site m) (v : Bool) : ℝ :=
  if x (a-1) = x (a+1) then
    if v = x (a-1) then 1 else 0
  else
    if v = x a then p else 1-p

def transition (m : ℕ) (p : ℝ) : Matrix (Config m) (Config m) ℝ :=
  fun x y => ∏ a, weight p x a (y a)

theorem C_zero {m : ℕ} (i : Site m) (b : Bool) : C i 0 b = fun _ => b := by
  funext a
  simp [C]

theorem C_defect {m : ℕ} (i : Site m) : C i 1 false = fun a => decide (a = i) := by
  funext a
  by_cases eq : a = i
  · simp [C, eq]
  · have hn : (a-i).val ≠ 0 := fun e => eq (sub_eq_zero.mp (Fin.ext e))
    simp [C,eq]
    omega

theorem C_ne {m k : ℕ} (i : Site m) (b : Bool) (hk : 1 ≤ k) (hkm : k ≤ m) :
    C i k b ≠ fun _ => true := by
  intro he
  cases b with
  | true =>
    have t := congrFun he i
    simp [C, show 0 < k by omega] at t
  | false =>
    have t := congrFun he (i+1)
    simp [C,Nat.mod_eq_of_lt (show 1 < 2*m+1 by omega)] at t

theorem one_val {m : ℕ} (hm : 1 ≤ m) : (1 : Site m).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

theorem sub_val {m : ℕ} (x : Site m) :
    (x-1).val = if x.val = 0 then 2*m else x.val-1 := by
  by_cases hm : 1 ≤ m
  swap
  · have := (x-1 : Site m).isLt
    split <;> omega
  rw [Fin.val_sub, one_val hm]
  split
  · rename_i h
    rw [h, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show 2*m+1 - 1 + x.val = x.val - 1 + (2*m+1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

theorem C_big {m : ℕ} (i : Site m) (b : Bool) : C i (m+1) b = C (i+1) m (!b) := by
  funext a
  unfold C
  rw [← sub_sub, sub_val]
  · split_ifs <;> first | omega | simp_all

end OddRing
