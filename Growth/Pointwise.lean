/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Growth.Grid
public import Growth.Orbit
public import Growth.Bounds

/-! # Even departures on every positive trajectory -/

@[expose] public section
namespace Growth

private lemma small_at {x r n N : ℕ}
    (hc : evens x N ≤ r) (hx : x + 1 ≤ 2^(N/32))
    (hlo : 4*n*(64*r) ≤ N) (hhi : N ≤ 288*n*r) :
    w x (n*(64*r)) ≤ 2^((2+47*n)*r) := by
  have hl : n*(64*r) ≤ N :=
    (Nat.mul_le_mul_right (64*r) (by omega : n ≤ 4*n)).trans hlo
  have he := (evens_mono x hl).trans hc
  have hc' : 3^evens x (n*(64*r)) ≤ 2^(2*r) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _).trans
      (Nat.pow_le_pow_right (by decide) he)
  have h9 : N/32 ≤ 9*n*r := by
    rw [Nat.mul_assoc 288] at hhi
    rw [Nat.mul_assoc 9]
    omega
  have hs : step^[n*(64*r)] x + 1 ≤ 2^(47*n*r) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (n*(64*r)))
    calc
      _ ≤ 3^(n*(64*r))*(x+1) := shifted_upper x _
      _ ≤ (2^(102*r))^n * 2^(9*n*r) := by
        rw [Nat.mul_comm n (64*r), pow_mul]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (three_block_high r) n)
          (hx.trans (Nat.pow_le_pow_right (by decide) h9))
      _ = _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring
  rw [w, Nat.add_mul, pow_add]
  exact Nat.mul_le_mul hc' hs

private lemma large_at (x r n : ℕ) :
    2^(108*n*r) ≤ w x (3*n*(64*r)) := by
  have bound : 2^(3*n*(64*r)) * 2^(108*n*r) ≤ 3^(3*n*(64*r)) := by
    rw [← pow_add, show 3*n*(64*r)+108*n*r=100*r*(3*n) by ring,
      Nat.mul_comm (3*n) (64*r), pow_mul 2, pow_mul 3]
    exact Nat.pow_le_pow_left (three_block_low r) _
  have hw := w_low x 0 (3*n*(64*r))
  rw [zero_add, w_zero] at hw
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (3*n*(64*r)))
  exact bound.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos x)).trans hw)

lemma no_even_grid {x N n r : ℕ}
    (hx : x+1 ≤ 2^(N/32)) (hn : 64 ≤ n) (hr : n ≤ r)
    (hf' : evens x N ≤ r) (hlo : 4*n*(64*r) ≤ N) (hhi : N ≤ 288*n*r)
    (hgrid : ∀ i < 3*n+n-1, ∀ j < 62*r,
      step^[63*r + i*(64*r) + 2*r + j] x % 2 ≠ 0) : False := by
  have hpos : 0 < r := by omega
  have hnr : n ≤ 2^r := hr.trans (le_two_pow_growth r)
  let t : ℕ → ℕ := fun i => 63*r + i*(64*r)
  let z : ℕ → ℕ := fun i => w x (t i)
  let e : ℕ → ℕ := fun i => err x (t i) (2*r)
  have htime (i : ℕ) (hi : i < 3*n+n-1) : t i + 2*r + 62*r ≤ N := by
    have le := Nat.mul_le_mul_right (64*r) (show i+2 ≤ 4*n by omega)
    rw [Nat.add_mul i] at le
    unfold t
    omega
  apply no_chain z e hpos hn hnr
  · intro i hi
    have clean : ∀ j < 62*r, step^[t i + 2*r+j] x % 2 ≠ 0 := by
      intro j hj he
      exact hgrid i hi j hj he
    have trans := block_step clean
    rw [show 2*r+62*r=64*r by omega] at trans
    have ht : t (i+1) = t i + 64*r := by unfold t; ring
    unfold z e
    rw [ht]
    exact trans
  · intro i hi
    have := htime i hi
    have hs := err_le (x:=x) (show t i + 2*r ≤ N by omega)
    refine hs.trans ?_
    have hev : evens x (N) ≤ r := hf'
    calc
      _ ≤ 3^(3*r) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2^(6*r) := by
        rw [pow_mul 3, pow_mul 2]
        exact Nat.pow_le_pow_left (by decide) _
  · intro i hi
    have le := Nat.mul_le_mul_right (64*r) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at le
    exact (w_mono x (show t i ≤ n*(64*r) by unfold t; omega)).trans
      (small_at hf' hx hlo hhi)
  · exact (large_at x r n).trans (w_mono x (by unfold t; omega))


end Growth
