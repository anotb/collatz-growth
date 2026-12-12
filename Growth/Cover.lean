/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Growth.Scales

/-! # Even inputs cannot be confined to a few short intervals -/

@[expose] public section
namespace Growth
open Finset

lemma block_witness {x b m i : ℕ} (h : i ∈ blocks x b m) :
    i < m ∧ ∃ j < b, step^[i*b+j] x % 2 = 0 := by
  obtain ⟨hi,hc⟩ := mem_filter.mp h
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (dates (step^[i*b] x) b).card from hc)
  obtain ⟨hr,he⟩ := mem_filter.mp hj
  exact ⟨mem_range.mp hi, j, mem_range.mp hr, by
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact he⟩

private lemma adjacent {a b i j : ℕ} (hb : 0 < b) (hj : j < b)
    (hl : a ≤ i*b+j) (hu : i*b+j < a+b) :
    i = a/b ∨ i = a/b+1 := by
  have hx : a/b ≤ i := by
    have hm : a/b < i+1 := (Nat.div_lt_iff_lt_mul hb).2 (by rw [Nat.succ_mul]; omega)
    omega
  have hy : i ≤ a/b+1 := by
    have hc := (Nat.div_lt_iff_lt_mul hb).1 (show a/b < a/b+1 by omega)
    have hm : i*b < (a/b+2)*b := by rw [Nat.add_mul] at hc ⊢; omega
    have := Nat.lt_of_mul_lt_mul_right hm
    omega
  omega

/-- A family of intervals, each of length b, may start off the block grid. -/
lemma cover_blocks {x b m : ℕ} (hb : 0 < b) (S : Finset ℕ)
    (hc : ∀ t < m*b, step^[t] x % 2 = 0 → ∃ a ∈ S, a ≤ t ∧ t < a+b) :
    occupied x b m ≤ 2*S.card := by
  let A := S.image (fun a => a/b)
  let B := S.image (fun a => a/b+1)
  have hsub : blocks x b m ⊆ A ∪ B := by
    intro i hi
    obtain ⟨hm,j,hj,he⟩ := block_witness hi
    have ht : i*b+j < m*b := by
      have h := Nat.mul_le_mul_right b (show i+1 ≤ m by omega)
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨a,ha,hl,hu⟩ := hc _ ht he
    rcases adjacent hb hj hl hu with h|h
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨a,ha,h.symm⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨a,ha,h.symm⟩))
  exact ((card_le_card hsub).trans (card_union_le A B)).trans
    (by rw [two_mul]; exact Nat.add_le_add card_image_le card_image_le)

/-- For any r intervals of length at most b covering every even departure,
the time horizon divided by b is at most exponential in the square root of r. -/
theorem cover {x b k₀ N s : ℕ} (hb : 0 < b) (h₀ : 247 ≤ k₀)
    (hx : x+1 ≤ 2^(2^k₀*b)) (S : Finset ℕ) (hs : 320*S.card ≤ s^2)
    (hc : ∀ t < N, step^[t] x % 2 = 0 → ∃ a ∈ S, a ≤ t ∧ t < a+b) :
    N < 2^(k₀+11+s)*b := by
  by_contra! hN
  have h := count_blocks hb h₀ hx (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k₀+5 ≤ k₀+11+s by omega))
  rw [Nat.log_pow (by decide : 1 < 2)] at h
  have hcov := cover_blocks (x:=x) (m:=2^(k₀+11+s)) hb S
    (fun t ht => hc t (lt_of_lt_of_le ht hN))
  have hsq : (k₀+11)^2+s^2 < (k₀+11+s+1)^2 := by ring_nf; omega
  omega

/-- Uniform form in terms of any upper bound H on the initial binary
length, with no threshold on b, x or the number of intervals. -/
theorem uniform_cover {x H b N s : ℕ} (hb : 0 < b)
    (hx : x+1 ≤ 2^H) (S : Finset ℕ) (hs : 320*S.card ≤ s^2)
    (hc : ∀ t < N, step^[t] x % 2 = 0 → ∃ a ∈ S, a ≤ t ∧ t < a+b) :
    N < 2^(258+s)*(H+b) := by
  let v := Nat.log 2 (H/b+1)
  have h1 : H/b+1 < 2^(v+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (H/b+1)
  have h2 : 2^v ≤ H/b+1 := Nat.pow_log_le_self _ (Nat.succ_ne_zero _)
  have hu : H ≤ 2^(247+v)*b := by
    apply le_of_lt
    rw [← Nat.div_lt_iff_lt_mul hb]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show v+1 ≤ 247+v by omega)
    exact lt_of_lt_of_le (by omega : H/b < 2^(v+1)) h
  have hw : 2^v*b ≤ H+b := by
    apply (Nat.mul_le_mul_right b h2).trans
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hh : x+1 ≤ 2^(2^(247+v)*b) := hx.trans (Nat.pow_le_pow_right (by decide) hu)
  have h := cover hb (by omega : 247 ≤ 247+v) hh S hs hc
  refine h.trans_le ?_
  rw [show 247+v+11+s=258+s+v by omega, pow_add 2 (258+s), Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hw

end Growth
