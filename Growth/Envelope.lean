/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Growth.Correction
public import Growth.Scales

/-! # The growth bound with the full factor of three -/

@[expose] public section
namespace Growth

private lemma polynomial_le_pow (u : ℕ) (hu : 32 ≤ u) : 1000*(u+1)^2 ≤ 3^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ]
    have h : (u+1+1)^2 ≤ (u+1)^2 * 3 := by
      ring_nf
      have hh : 1 ≤ u^2 := Nat.pow_le_pow_left (by omega : 1 ≤ u) 2
      omega
    exact (Nat.mul_le_mul_left 1000 h).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ih)

private lemma cost_cover (k : ℕ) (hk : 10240 ≤ k) :
    (k+6)^2/160 + k/320 + 1 ≤ 3^(k/320) := by
  let u := k/320
  have hu : 32 ≤ u := by unfold u; omega
  have hb : k+6 ≤ 326*(u+1) := by unfold u; omega
  have hp := Nat.pow_le_pow_left hb 2
  apply le_trans _ (polynomial_le_pow u hu)
  change (k+6)^2/160 + u + 1 ≤ _
  rw [mul_pow] at hp
  have ht : u+1 ≤ (u+1)^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

private lemma absorb {x m e u : ℕ}
    (h : 2^m * 3^(e+u) * (step^[m] x+1) ≤ 3^m*(x+1)*(e+u+1))
    (hcost : e+u+1 ≤ 3^u) :
    2^m*3^e*(step^[m] x+1) ≤ 3^m*(x+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^u by exact Nat.pow_pos (by decide))
  calc
    _ = 2^m * 3^(e+u) * (step^[m] x+1) := by rw [pow_add]; ac_rfl
    _ ≤ _ := h.trans (Nat.mul_le_mul_left _ hcost)

/-- For each fixed start, the loss has a quadratic exponent in log time,
with no multiplicative factor depending on time. -/
theorem envelope {x k₀ m : ℕ} (h₀ : 247 ≤ k₀) (hx : x+1 ≤ 2^(2^k₀))
    (hm : 2^(2*(k₀+11)^2+5) ≤ m) :
    2^m * 3^((Nat.log 2 m + 1)^2/160) * (step^[m] x+1) ≤ 3^m * (x+1) := by
  have hpos : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos _) hm
  have hj := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hpos.ne').2 hm
  obtain ⟨k,hk⟩ : ∃ k, Nat.log 2 m = k+5 := ⟨Nat.log 2 m-5,by omega⟩
  rw [hk] at hj ⊢
  have hlo := Nat.pow_le_pow_left (by omega : 258 ≤ k₀+11) 2
  have hle : k₀+11 ≤ (k₀+11)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hcost := cost_cover k (by omega)
  let e := (k+6)^2/160
  let u := k/320
  have hb : e+u+1 ≤ 3^u := hcost
  have he : e+u ≤ evens x (24*2^k) := by
    have h := windows h₀ hx k (by omega)
    unfold e u
    omega
  have hu : e+u+1 ≤ 2^k := by
    refine hb.trans ?_
    have ht : 2*u ≤ k := by unfold u; omega
    have ha := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) u
    rw [← pow_mul] at ha
    exact ha.trans (Nat.pow_le_pow_right (by decide) ht)
  have hl := Nat.pow_log_le_self 2 hpos.ne'
  rw [hk,pow_add] at hl
  have hs : 24*2^k + 3*(e+u) ≤ m := by omega
  exact absorb (height_from_count he hs) hb

end Growth
