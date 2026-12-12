/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Growth.Pointwise

/-! # Occupied blocks of arbitrary length -/

@[expose] public section
namespace Growth
open Finset

/-- A block is occupied if an even input occurs during the block. -/
def blocks (x b m : ℕ) : Finset ℕ :=
  (range m).filter fun i => 0 < evens (step^[i*b] x) b

def occupied (x b m : ℕ) := (blocks x b m).card

lemma occupied_succ (x b m : ℕ) :
    occupied x b (m+1) = occupied x b m + if 0 < evens (step^[m*b] x) b then 1 else 0 := by
  simp only [occupied, blocks, Finset.card_filter, sum_range_succ]

lemma occupied_mono (x b : ℕ) : Monotone (occupied x b) := by
  intro t u h
  exact card_le_card (filter_subset_filter _ (range_mono h))

lemma occupied_add (x b t m : ℕ) :
    occupied x b (t+m) = occupied x b t + occupied (step^[t*b] x) b m := by
  induction m with
  | zero => simp [occupied, blocks]
  | succ m ih =>
    rw [← Nat.add_assoc, occupied_succ, ih, occupied_succ (step^[t*b] x), Nat.add_assoc,
      Nat.add_mul, Nat.add_comm (t*b), Function.iterate_add_apply]

@[simp] lemma occupied_one (x m : ℕ) : occupied x 1 m = evens x m := by
  induction m with
  | zero => simp [occupied, blocks]
  | succ m ih =>
    rw [occupied_succ, ih, evens_succ x m, Nat.mul_one, evens_succ _ 0]
    by_cases he : step^[m] x % 2 = 0 <;> simp [he]

lemma count_le_occupied_mul (x b m : ℕ) : evens x (m*b) ≤ occupied x b m * b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, evens_add, occupied_succ, Nat.add_mul]
    refine Nat.add_le_add ih ?_
    split
    · rw [one_mul]
      simpa only [card_range,evens] using
        card_le_card (show dates (step^[m*b] x) b ⊆ range b from filter_subset _ _)
    · omega

lemma in_block {x b m i j : ℕ} (hi : i < m) (hj : j < b)
    (he : step^[i*b+j] x % 2 = 0) : i ∈ blocks x b m := by
  refine mem_filter.mpr ⟨mem_range.mpr hi,?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply] at he
  exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj,he⟩⟩

lemma block_count_pos {x L b : ℕ} (hL : 256 ≤ L) (hb : 0 < b)
    (hx : x+1 ≤ 2^(2^L*b/32)) : L < 16 * occupied x b (2^L) := by
  by_contra! hf
  obtain ⟨n,r,hn,hr,hf',hlo,hhi,hgrid⟩ := grid_parameters (blocks x b (2^L)) hL hf
  have hnr : n ≤ r*b := le_trans (by omega : n ≤ r) (Nat.le_mul_of_pos_right _ hb)
  have hc : evens x (2^L*b) ≤ r*b :=
    (count_le_occupied_mul x b _).trans (Nat.mul_le_mul_right _ hf')
  have hl : 4*n*(64*(r*b)) ≤ 2^L*b := by
    rw [← Nat.mul_assoc 64, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hlo
  have hu : 2^L*b ≤ 288*n*(r*b) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hhi
  apply no_even_grid hx hn hnr hc hl hu
  intro i hi j hj he
  have hd : j/b < 62*r := (Nat.div_lt_iff_lt_mul hb).2 (by rwa [Nat.mul_assoc])
  let a := 63*r + i*(64*r) + 2*r
  have ha : a+j/b < 2^L := by
    have hm := Nat.mul_le_mul_right (64*r) (show i+2 ≤ 4*n by omega)
    rw [Nat.add_mul i] at hm
    unfold a
    omega
  have heq : (a+j/b)*b + j%b = 63*(r*b) + i*(64*(r*b)) + 2*(r*b) + j := by
    have hm := Nat.div_add_mod j b
    unfold a
    rw [Nat.add_mul, Nat.mul_comm (j/b), Nat.add_assoc, hm]
    ring
  apply hgrid i hi (j/b) hd
  exact in_block ha (Nat.mod_lt _ hb) (by rw [heq]; exact he)

theorem one_scale {x L : ℕ} (hL : 256 ≤ L) (hx : x+1 ≤ 2^(2^L/32)) :
    L < 16 * evens x (2^L) := by
  simpa only [occupied_one] using
    block_count_pos (x:=x) hL (by decide : 0 < 1) (by simpa using hx)

end Growth
