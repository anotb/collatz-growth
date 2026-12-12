/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring

/-! # Placing an arbitrary sparse set near equally spaced boundaries -/

@[expose] public section
namespace Growth
open Finset

private lemma same_box {a b p : ℕ} (hp : 0 < p) (h : a / p = b / p) :
    a < b+p ∧ b < a+p := by
  have ha := Nat.mod_add_div a p
  have hb := Nat.mod_add_div b p
  rw [h] at ha
  have := Nat.mod_lt a hp
  have := Nat.mod_lt b hp
  omega

private lemma near_multiple {a b p N : ℕ} (hp : 0 < p) (hba : b ≤ a)
    (h : (a % N) / p = (b % N) / p) :
    ∃ k, a-b < N*k+p ∧ N*k < a-b+p := by
  obtain ⟨h₁,h₂⟩ := same_box hp h
  refine ⟨a/N-b/N,?_⟩
  rw [Nat.mul_sub]
  have ha := Nat.mod_add_div a N
  have hb := Nat.mod_add_div b N
  have hq := Nat.mul_le_mul_left N (show b / N ≤ a / N from Nat.div_le_div_right hba)
  omega

/-- Simultaneous approximation with an integer modulus. -/
theorem choose_grid (S : Finset ℕ) {N p : ℕ} (hp : 0 < p) (hN : N = 128*p) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 128^S.card ∧
        ∀ j ∈ S, ∃ k : ℕ, 256*q*j < N*k+p ∧ N*k < 256*q*j+p := by
  let f : Fin (128^S.card+1) → S → Fin 128 := fun a j =>
    ⟨(256*a.val*j.val % N)/p, (Nat.div_lt_iff_lt_mul hp).mpr
      (hN ▸ Nat.mod_lt (256*a.val*j.val) (show 0 < N by omega))⟩
  have lt : Fintype.card (S → Fin 128) < Fintype.card (Fin (128^S.card+1)) := by
    simp
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f lt
  have aux : ∀ a b : Fin (128^S.card+1), b.val < a.val → f a = f b →
      ∃ q : ℕ, 0 < q ∧ q ≤ 128^S.card ∧
        ∀ j ∈ S, ∃ k : ℕ, 256*q*j < N*k+p ∧ N*k < 256*q*j+p := by
    intro a b hab hf
    refine ⟨a.val-b.val,by omega,by omega,?_⟩
    intro j hj
    have heq : (256*a.val*j % N)/p = (256*b.val*j % N)/p :=
      congrArg Fin.val (congrFun hf ⟨j,hj⟩)
    rw [Nat.mul_sub, Nat.sub_mul]
    exact near_multiple hp (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hab.le)) heq
  rcases lt_or_gt_of_ne (show u.val ≠ v.val from fun h => huv (Fin.ext h)) with h|h
  · exact aux v u h he.symm
  · exact aux u v h he

private lemma gap_size {B N r p : ℕ} (hB : 0 < B) (hN : N = 128*p)
    (hu : N < 64*B*(r+1)) (hr : 1024*B ≤ r) :
    B*(64*B) + p ≤ B*r := by
  have h := Nat.mul_le_mul_left B hr
  have h1 := Nat.mul_le_mul_left B hB
  have h2 : B ≤ B*B := by simpa using h1
  rw [show B*(64*B) = 64*(B*B) by ring]
  rw [show 64*B*(r+1) = 64*(B*r)+64*B by ring] at hu
  rw [show B*(1024*B) = 1024*(B*B) by ring] at h
  omega

/-- None of the marked dates lie in the last 62r positions of a block. -/
theorem grid_avoids {B N r p i j : ℕ}
    (hB : 0 < B) (hN : N = 128*p)
    (hl : 64*B*r ≤ N) (hu : N < 64*B*(r+1)) (hr : 1024*B ≤ r)
    (hi : i+1 ≤ B)
    (hjl : (i+1)*(64*r)+r ≤ j) (hju : j+r ≤ (i+2)*(64*r)) :
    ¬∃ k : ℕ, B*j < N*k+p ∧ N*k < B*j+p := by
  have hgap := gap_size hB hN hu hr
  have low : N*(i+1)+p ≤ B*j := by
    have hm := Nat.mul_le_mul_right (i+1) hu.le
    have hm' := Nat.mul_le_mul_right (64*B) hi
    have hj := Nat.mul_le_mul_left B hjl
    rw [show 64*B*(r+1)*(i+1) = B*((i+1)*(64*r))+(i+1)*(64*B) by ring] at hm
    rw [Nat.mul_add] at hj
    omega
  have up : B*j+p ≤ N*(i+2) := by
    have hm := Nat.mul_le_mul_right (i+2) hl
    have hj := Nat.mul_le_mul_left B hju
    rw [show 64*B*r*(i+2) = B*((i+2)*(64*r)) by ring] at hm
    rw [Nat.mul_add] at hj
    omega
  rintro ⟨k,hk,hk'⟩
  by_cases h : k ≤ i+1
  · have := Nat.mul_le_mul_left N h
    omega
  · have := Nat.mul_le_mul_left N (show i+2 ≤ k by omega)
    omega

lemma le_two_pow_growth (t : ℕ) : t ≤ 2^t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have := Nat.two_pow_pos t
    rw [pow_succ]
    omega

/-- The first 2r dates of each block may be marked. All remaining positions avoid S. -/
theorem grid_parameters (S : Finset ℕ) {L : ℕ} (hl : 256 ≤ L) (hf : 16*S.card ≤ L) :
    ∃ n r : ℕ, 64 ≤ n ∧ 1024*(4*n) ≤ r ∧ S.card ≤ r ∧
      4*n*(64*r) ≤ 2^L ∧ 2^L ≤ 288*n*r ∧
      ∀ i < 3*n+n-1, ∀ j < 62*r, 63*r + i*(64*r) + 2*r + j ∉ S := by
  let p := 2^(L-7)
  have hp : 0 < p := Nat.two_pow_pos _
  have heq : 2^L = 128*p := by
    unfold p
    rw [show (128:ℕ) = 2^7 by decide, ← pow_add, Nat.add_sub_of_le (by omega : 7 ≤ L)]
  obtain ⟨q,hq,hqs,hit⟩ := choose_grid S hp heq
  let B := 256*q
  let n := 64*q
  let r := 2^L / (64*B)
  have hn : 64 ≤ n := by unfold n; omega
  have hbn : B = 4*n := by unfold n B; omega
  have hb : 0 < B := by omega
  have h64 : 0 < 64*B := by omega
  have hb' : B ≤ 2^(8+7*S.card) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_left 256 hqs
  have hr : 1024*B ≤ r := by
    apply (Nat.le_div_iff_mul_le h64).mpr
    calc
      _ = 2^16 * (B*B) := by ring
      _ ≤ 2^16 * (2^(8+7*S.card)*2^(8+7*S.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hb' hb')
      _ ≤ 2^L := by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs : S.card ≤ r := by
    apply (Nat.le_div_iff_mul_le h64).mpr
    calc
      _ ≤ 2^S.card * (2^6 * 2^(8+7*S.card)) :=
        Nat.mul_le_mul (le_two_pow_growth _) (Nat.mul_le_mul_left 64 hb')
      _ ≤ 2^L := by
        rw [←pow_add, ←pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have low : 64*B*r ≤ 2^L := Nat.mul_div_le _ _
  have high : 2^L < 64*B*(r+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul h64).mp (show r < r+1 by omega)
  have bot : 4*n*(64*r) ≤ 2^L := by
    rw [← hbn, ← Nat.mul_assoc, Nat.mul_comm B 64]
    exact low
  have top : 2^L ≤ 288*n*r := by
    have h8 : 8 ≤ r := by omega
    have hmul := Nat.mul_le_mul_left n h8
    rw [Nat.mul_comm n 8] at hmul
    rw [hbn, show 64*(4*n)*(r+1) = 256*(n*r) + 256*n by ring] at high
    rw [Nat.mul_assoc 288]
    omega
  refine ⟨n,r,hn,by omega,hs,bot,top,?_⟩
  intro i hi j hj hmem
  let t := 63*r + i*(64*r) + 2*r + j
  have hl' : (i+1)*(64*r)+r ≤ t := by
    unfold t
    rw [Nat.add_mul, one_mul]
    omega
  have hu' : t+r ≤ (i+2)*(64*r) := by
    unfold t
    rw [Nat.add_mul]
    omega
  exact grid_avoids hb heq low high hr (by omega : i+1 ≤ B) hl' hu' (hit t hmem)

end Growth
