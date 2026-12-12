/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Ring

/-! # An integral change of coordinate for shortcut Collatz orbits -/

@[expose] public section
namespace Growth
open Finset

/-- Shortcut Collatz step. Only even inputs contribute to the count. -/
def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2

def dates (x t : ℕ) : Finset ℕ := (range t).filter (fun i => step^[i] x % 2 = 0)

def evens (x t : ℕ) : ℕ := (dates x t).card

@[simp] theorem evens_zero (x : ℕ) : evens x 0 = 0 := by simp [evens, dates]

theorem evens_succ (x t : ℕ) :
    evens x (t+1) = evens x t + if step^[t] x % 2 = 0 then 1 else 0 := by
  simp only [evens, dates, Finset.card_filter, Finset.sum_range_succ]

theorem evens_mono (x : ℕ) : Monotone (evens x) := by
  intro t u h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem evens_add (x t l : ℕ) :
    evens x (t+l) = evens x t + evens (step^[t] x) l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, evens_succ, ih, evens_succ (step^[t] x), Nat.add_assoc,
      Nat.add_comm t l, Function.iterate_add_apply]

theorem step_pos {x : ℕ} (hx : 0 < x) : 0 < step x := by
  unfold step
  split <;> omega

theorem iterate_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < step^[t] x := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact step_pos ih

theorem shifted_upper (x t : ℕ) : 2^t * (step^[t] x + 1) ≤ 3^t * (x+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    have he (y : ℕ) : 2*(step y+1) ≤ 3*(y+1) := by
      unfold step
      split <;> omega
    calc
      _ = 2^t * (2*(step (step^[t] x)+1)) := by ac_rfl
      _ ≤ 2^t * (3*(step^[t] x+1)) := Nat.mul_le_mul_left _ (he _)
      _ = 3*(2^t*(step^[t] x+1)) := by ac_rfl
      _ ≤ 3*(3^t*(x+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

/-- Multiplying the shifted state by three for each even input makes the
multiplicative part of the recurrence independent of parity. -/
def w (x t : ℕ) : ℕ := 3^(evens x t) * (step^[t] x + 1)

@[simp] lemma w_zero (x : ℕ) : w x 0 = x+1 := by simp [w]

lemma w_step (x t : ℕ) :
    2*w x (t+1) = 3*w x t +
      if step^[t] x % 2 = 0 then 3^(evens x (t+1)) else 0 := by
  simp only [w, Function.iterate_succ_apply', evens_succ]
  by_cases hx : step^[t] x % 2 = 0
  · have ht : 2*(step (step^[t] x)+1) = (step^[t] x+1)+1 := by
      rw [step, ite_eq_left hx]
      omega
    rw [ite_eq_left hx, ite_eq_left hx, pow_succ, Nat.mul_left_comm 2, ht]
    ring
  · have ht : 2*(step (step^[t] x)+1) = 3*(step^[t] x+1) := by
      rw [step, ite_eq_right hx]
      omega
    simp only [ite_eq_right hx, Nat.add_zero]
    rw [Nat.mul_left_comm 2, ht]
    ac_rfl

lemma w_mono (x : ℕ) : Monotone (w x) := by
  apply monotone_nat_of_le_succ
  intro i
  have := w_step x i
  omega

lemma w_low (x t h : ℕ) : 3^h * w x t ≤ 2^h * w x (t+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have lo : 3*w x (t+h) ≤ 2*w x (t+h+1) := by rw [w_step]; omega
    calc
      _ = 3*(3^h*w x t) := by rw [pow_succ]; ac_rfl
      _ ≤ 3*(2^h*w x (t+h)) := Nat.mul_le_mul_left _ ih
      _ = 2^h*(3*w x (t+h)) := by ac_rfl
      _ ≤ 2^h*(2*w x (t+h+1)) := Nat.mul_le_mul_left _ lo
      _ = _ := by rw [pow_succ, Nat.add_assoc t h 1, Nat.mul_assoc]

lemma w_high {x N t h : ℕ} (hN : t+h ≤ N) :
    2^h * (w x (t+h) + 3^evens x N) ≤ 3^h * (w x t + 3^evens x N) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hu : 3^evens x (t+h+1) ≤ 3^evens x N :=
      Nat.pow_le_pow_right (by decide) (evens_mono x (by omega))
    have hi : 2*(w x (t+h+1) + 3^evens x N) ≤ 3*(w x (t+h)+3^evens x N) := by
      rw [Nat.mul_add 2, w_step]
      split <;> omega
    calc
      _ = 2^h*(2*(w x (t+h+1)+3^evens x N)) := by
        rw [pow_succ, Nat.add_assoc t h 1, Nat.mul_assoc]
      _ ≤ 2^h*(3*(w x (t+h)+3^evens x N)) := Nat.mul_le_mul_left _ hi
      _ = 3*(2^h*(w x (t+h)+3^evens x N)) := by ac_rfl
      _ ≤ 3*(3^h*(w x t+3^evens x N)) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [pow_succ]; ac_rfl

lemma w_clean {x t l : ℕ} (hc : ∀ i < l, step^[t+i] x % 2 ≠ 0) :
    2^l*w x (t+l) = 3^l*w x t := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := w_step x (t+l)
    rw [ite_eq_right (hc l (by omega)), add_zero] at h
    calc
      _ = 2^l * (2*w x (t+l+1)) := by
        rw [pow_succ, Nat.add_assoc t l 1, Nat.mul_assoc]
      _ = 2^l * (3*w x (t+l)) := by rw [h]
      _ = 3 * (2^l*w x (t+l)) := by ac_rfl
      _ = _ := by rw [ih (fun i hi => hc i (by omega)), pow_succ]; ac_rfl

def err (x t h : ℕ) : ℕ := 2^h*w x (t+h) - 3^h*w x t

lemma err_le {x N t h : ℕ} (hN : t+h ≤ N) :
    err x t h ≤ 3^(h+evens x N) := by
  have hi := w_high (x := x) hN
  rw [Nat.mul_add, Nat.mul_add (3^h)] at hi
  rw [err, pow_add]
  omega

theorem block_step {x t h l : ℕ} (hc : ∀ i < l, step^[t+h+i] x % 2 ≠ 0) :
    2^(h+l)*w x (t+(h+l)) = 3^(h+l)*w x t + 3^l * err x t h := by
  have he : 2^h*w x (t+h) = 3^h*w x t + err x t h :=
    (Nat.add_sub_of_le (w_low x t h)).symm
  calc
    _ = 2^h*(2^l*w x (t+h+l)) := by rw [pow_add, Nat.mul_assoc, Nat.add_assoc]
    _ = 2^h*(3^l*w x (t+h)) := by rw [w_clean hc]
    _ = 3^l*(2^h*w x (t+h)) := by ac_rfl
    _ = _ := by rw [he, Nat.mul_add, pow_add]; congr 1; ac_rfl

end Growth
