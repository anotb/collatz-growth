/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Growth.Encoding

/-! # Numerical parameters for a block of 64r steps -/

@[expose] public section
namespace Growth

variable {n r : ℕ}

theorem three_block_low (r : ℕ) : 2^(100*r) ≤ 3^(64*r) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem three_block_high (r : ℕ) : 3^(64*r) ≤ 2^(102*r) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem small_budget (hr : 0 < r) (hnr : n ≤ 2^r) :
    n * 2^(54*r) * 2^(6*r) < 2^(64*r) := by
  calc
    _ ≤ 2^r * 2^(54*r) * 2^(6*r) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnr)
    _ < _ := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem tail_budget (hr : 0 < r) :
    3^(62*r) * 2^(6*r) + 2^(64*r)*2^(7*r) ≤ 3^(64*r)*2^(7*r) := by
  have hA : 3^(62*r) ≤ 3^(64*r) := Nat.pow_le_pow_right (by decide) (by omega)
  have hB : 2^(64*r)+2^(64*r) ≤ 3^(64*r) := by
    rw [← Nat.mul_two, ← pow_succ]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (three_block_low r)
  have hU : 2^(6*r)+2^(6*r) ≤ 2^(7*r) := by
    rw [← Nat.mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 := Nat.mul_le_mul_right (2^(6*r)) hA
  have h2 := Nat.mul_le_mul_right (2^(7*r)) hB
  have h3 := Nat.mul_le_mul_left (3^(64*r)) hU
  rw [Nat.add_mul] at h2
  rw [Nat.mul_add] at h3
  omega

theorem terminal_budget (hr : 0 < r) (hn : 64 ≤ n) (hnr : n ≤ 2^r) :
    n * 2^(54*r) * (3^(64*r))^n * 2^(7*r) < 2^(108*n*r) := by
  calc
    _ ≤ 2^r * 2^(54*r) * (2^(102*r))^n * 2^(7*r) :=
       Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hnr)
         (Nat.pow_le_pow_left (three_block_high r) _))
    _ < _ := by
      rw [← pow_add, ← pow_mul, ← pow_add, ← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      have h := Nat.mul_le_mul_right r hn
      rw [show 102*r*n=102*(n*r) by ring, show 108*n*r=108*(n*r) by ring]
      omega

theorem initial_budget (hr : 0 < r) (hn : 64 ≤ n) (hnr : n ≤ 2^r) :
    n * 2^(54*r) * 2^((2+47*n)*r) + 1 < (2^(54*r))^n := by
  have h := Nat.mul_le_mul_right r hn
  have hlt : 2^r * 2^(54*r) * 2^((2+47*n)*r) * 2 < (2^(54*r))^n := by
    rw [← pow_add, ← pow_add, ← pow_succ, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    rw [show (2+47*n)*r=2*r+47*(n*r) by ring, show 54*r*n=54*(n*r) by ring]
    omega
  have hle := Nat.mul_le_mul_right (2^((2+47*n)*r)) (Nat.mul_le_mul_right (2^(54*r)) hnr)
  have hp : 0 < 2^r * 2^(54*r) * 2^((2+47*n)*r) :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  omega

/-- There is no such chain with both the stated first n bounds and late growth. -/
theorem no_chain (z e : ℕ → ℕ)
    (hr : 0 < r) (hn : 64 ≤ n) (hnr : n ≤ 2^r)
    (hs : ∀ i < 3*n+n-1, 2^(64*r)*z (i+1) = 3^(64*r)*z i + 3^(62*r)*e i)
    (hu : ∀ i < 3*n+n-1, e i ≤ 2^(6*r))
    (hz : ∀ i < n, z i ≤ 2^((2+47*n)*r))
    (hbig : 2^(108*n*r) ≤ z (3*n)) : False := by
  have hc : Nat.Coprime 2 3 := by decide
  have ha : 2^(64*r) ≤ 3^(64*r) := Nat.pow_le_pow_left (by decide) _
  have hl : 2^(54*r) ≤ 2^(64*r) := Nat.pow_le_pow_right (by decide) (by omega)
  have incon := encoding_bound (Nat.two_pow_pos _) ha
    ((hc.pow_left _).pow_right _) ((hc.pow_left _).pow_right _) hl
    (small_budget hr hnr) hs hu (tail_budget hr)
    ((terminal_budget hr hn hnr).trans_le hbig) hz
  exact (Nat.not_lt_of_le incon) (initial_budget hr hn hnr)

end Growth
