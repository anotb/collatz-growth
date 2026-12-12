/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Growth.Blocks
public import Mathlib.Data.Nat.Log

/-! # Disjoint times with ratio 32 -/

@[expose] public section
namespace Growth

/-- At the start of the next window there is a small reserve in the
size bound, since (3/2)^8 < 2^5. -/
private lemma window_size {x k b : ℕ} (hx : x+1 ≤ 2^(2^k*b)) :
    step^[(24*2^k)*b] x + 1 ≤ 2^(2^(k+9)*b/32) := by
  rw [Nat.mul_assoc 24]
  have hi := shifted_upper x (24*(2^k*b))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (24*(2^k*b)))
  have hp : (3:ℕ)^24 ≤ 2^39 := by decide
  have hv : 2^(k+9)*b/32 = 16*(2^k*b) := by
    rw [pow_add, Nat.mul_comm (2^k), Nat.mul_assoc]
    omega
  rw [hv, ← pow_add]
  refine hi.trans ?_
  calc
    _ ≤ (2^39)^(2^k*b) * 2^(2^k*b) := by
      rw [pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) hx
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

private lemma next_window {x k b : ℕ} (hb : 0 < b) (hk : 247 ≤ k) (hx : x+1 ≤ 2^(2^k*b)) :
    160 * occupied x b (24*2^k) + 10*k + 90 ≤ 160 * occupied x b (24*2^(k+5)) := by
  have he := block_count_pos (by omega : 256 ≤ k+9) hb (window_size hx)
  have ht : 24*2^k + 2^(k+9) ≤ 24*2^(k+5) := by
    rw [pow_add, pow_add]
    omega
  have hm := occupied_mono x b ht
  rw [occupied_add] at hm
  omega

/-- Accumulate an increment comparable to k on windows of size 2^(k+9)
for k in an arithmetic progression of difference five. -/
theorem coarse_windows {x b k₀ : ℕ} (hb : 0 < b) (h₀ : 247 ≤ k₀) (hx : x+1 ≤ 2^(2^k₀*b)) (k : ℕ) (hk : k₀ ≤ k) :
    (k+6)^2 + k ≤ 160 * occupied x b (24*2^k) + (k₀+11)^2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < k₀+5
    · have he := Nat.pow_le_pow_left (by omega : k+6 ≤ k₀+10) 2
      rw [show (k₀+11)^2 = (k₀+10)^2 + 2*k₀+21 by ring]
      omega
    · obtain ⟨a, rfl⟩ : ∃ a, k = a+5 := ⟨k-5,by omega⟩
      have ha : k₀ ≤ a := by omega
      have hs := ih a (by omega) ha
      have hh : x+1 ≤ 2^(2^a*b) :=
        hx.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)))
      have ht := next_window hb (h₀.trans ha) hh
      rw [show (a+5+6)^2 = (a+6)^2 + 10*a + 85 by ring]
      omega

/-- The explicit starting-height loss occurs only once, independently of m. -/
theorem count_blocks {x b k₀ m : ℕ} (hb : 0 < b) (h₀ : 247 ≤ k₀) (hx : x+1 ≤ 2^(2^k₀*b))
    (hm : 2^(k₀+5) ≤ m) :
    (Nat.log 2 m + 1)^2 + (Nat.log 2 m - 5) ≤ 160 * occupied x b m + (k₀+11)^2 := by
  have hpos : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos _) hm
  have hj := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hpos.ne').2 hm
  obtain ⟨k,hk⟩ : ∃ k, Nat.log 2 m = k+5 := ⟨Nat.log 2 m-5,by omega⟩
  have hl := Nat.pow_log_le_self 2 hpos.ne'
  rw [hk,pow_add] at hl
  rw [hk] at hj ⊢
  rw [Nat.add_sub_cancel]
  exact (coarse_windows hb h₀ hx k (by omega)).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (occupied_mono x b (by omega))) _)

theorem windows {x k₀ : ℕ} (h₀ : 247 ≤ k₀) (hx : x+1 ≤ 2^(2^k₀)) (k : ℕ) (hk : k₀ ≤ k) :
    (k+6)^2 + k ≤ 160 * evens x (24*2^k) + (k₀+11)^2 := by
  simpa only [occupied_one] using
    coarse_windows (x:=x) (by decide : 0 < 1) h₀ (by simpa using hx) k hk

theorem count160 {x k₀ m : ℕ} (h₀ : 247 ≤ k₀) (hx : x+1 ≤ 2^(2^k₀))
    (hm : 2^(k₀+5) ≤ m) :
    (Nat.log 2 m + 1)^2 + (Nat.log 2 m - 5) ≤ 160 * evens x m + (k₀+11)^2 := by
  simpa only [occupied_one] using
    count_blocks (x:=x) (by decide : 0 < 1) h₀ (by simpa using hx) hm

end Growth
