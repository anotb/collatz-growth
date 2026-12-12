/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Growth.Orbit
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # A bound on growth allowing repeated visits -/

@[expose] public section
namespace Growth
open Finset

/-- On a finite set of distinct natural numbers, the product of the
ratios (y+2)/(y+1) is largest on an initial interval. -/
lemma telescoping_set (s : Finset ℕ) :
    (∏ y ∈ s, (y+2)) ≤ (s.card+1)*(∏ y ∈ s, (y+1)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    let a := s.max' h
    have ha : a ∈ s := s.max'_mem h
    have hb : s ⊆ range (a+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (s.le_max' i hi))
    have hcard : s.card ≤ a+1 := by simpa using card_le_card hb
    have kn := card_erase_add_one ha
    have cmp : s.card*(a+2) ≤ (s.card+1)*(a+1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_add s.card a 1]
      omega
    rw [← prod_erase_mul s (fun y => y+2) ha, ← prod_erase_mul s (fun y => y+1) ha]
    calc
      _ ≤ ((s.erase a).card+1)*(∏ y ∈ s.erase a, (y+1))*(a+2) :=
        Nat.mul_le_mul_right _ (ih _ (erase_ssubset ha))
      _ = s.card*(a+2)*(∏ y ∈ s.erase a, (y+1)) := by rw [kn]; ac_rfl
      _ ≤ (s.card+1)*(a+1)*(∏ y ∈ s.erase a, (y+1)) := Nat.mul_le_mul_right _ cmp
      _ = _ := by ac_rfl

/-- Exact product formula with correction only at even inputs. -/
lemma even_product (x s : ℕ) :
    2^s * 3^evens x s * (step^[s] x + 1) * (∏ i ∈ dates x s, (step^[i] x+1)) =
    3^s * (x+1) * (∏ i ∈ dates x s, (step^[i] x+2)) := by
  induction s with
  | zero => simp [dates]
  | succ s ih =>
    simp only [dates, prod_filter, prod_range_succ] at ih ⊢
    rw [Function.iterate_succ_apply', evens_succ, pow_succ 2, pow_succ 3 s]
    by_cases he : step^[s] x % 2 = 0
    · have h : 2*(step (step^[s] x) + 1) = step^[s] x + 2 := by
        rw [step, ite_eq_left he]
        omega
      simp only [ite_eq_left he, pow_succ]
      rw [← h]
      calc
        _ = 3*(2*(step (step^[s] x) + 1)) *
            (2^s * 3^evens x s * (step^[s] x + 1) *
            ∏ i ∈ range s, if step^[i] x % 2 = 0 then step^[i] x+1 else 1) := by ac_rfl
        _ = _ := by rw [ih]; ac_rfl
    · have h : 2*(step (step^[s] x) + 1) = 3*(step^[s] x + 1) := by
        rw [step, ite_eq_right he]
        omega
      simp only [ite_eq_right he, add_zero, mul_one]
      calc
        _ = (2*(step (step^[s] x) + 1))*(2^s * 3^evens x s *
             ∏ i ∈ range s, if step^[i] x % 2 = 0 then step^[i] x+1 else 1) := by ac_rfl
        _ = 3*(2^s * 3^evens x s * (step^[s] x + 1) *
            ∏ i ∈ range s, if step^[i] x % 2 = 0 then step^[i] x+1 else 1) := by rw [h]; ac_rfl
        _ = _ := by rw [ih]; ac_rfl

lemma distinct_bound {x s : ℕ}
    (hd : Set.InjOn (fun i => step^[i] x) ↑(dates x s)) :
    2^s * 3^evens x s * (step^[s] x+1) ≤ 3^s*(x+1)*(evens x s+1) := by
  have hp : 0 < ∏ i ∈ dates x s, (step^[i] x + 1) :=
    Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have h := telescoping_set ((dates x s).image fun i => step^[i] x)
  rw [card_image_of_injOn hd, prod_image hd, prod_image hd] at h
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [even_product, Nat.mul_assoc (3^s*(x+1))]
  exact Nat.mul_le_mul_left _ h

private lemma reduce_count {e c : ℕ} (he : e ≤ c) : 3^e * (c+1) ≤ 3^c * (e+1) := by
  induction c,he using Nat.le_induction with
  | base => exact le_rfl
  | succ c hc ih =>
    calc
      _ ≤ 3^e * (3*(c+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (3^e*(c+1)) := by ac_rfl
      _ ≤ 3 * (3^c*(e+1)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl

lemma distinct_reduced {x s e : ℕ} (he : e ≤ evens x s)
    (hd : Set.InjOn (fun i => step^[i] x) ↑(dates x s)) :
    2^s * 3^e * (step^[s] x+1) ≤ 3^s*(x+1)*(e+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^evens x s from Nat.pow_pos (by decide))
  calc
    _ = (2^s * 3^evens x s * (step^[s] x+1)) * 3^e := by ac_rfl
    _ ≤ (3^s*(x+1)*(evens x s+1)) * 3^e := Nat.mul_le_mul_right _ (distinct_bound hd)
    _ = 3^s*(x+1)*(3^e*(evens x s+1)) := by ac_rfl
    _ ≤ 3^s*(x+1)*(3^evens x s*(e+1)) := Nat.mul_le_mul_left _ (reduce_count he)
    _ = _ := by ac_rfl

/-- If two earlier values agree, each later value is one of those already seen. -/
lemma repeat_shortens {x i j m : ℕ} (hij : i < j) (heq : step^[i] x = step^[j] x)
    (hm : j ≤ m) : ∃ u < j, step^[m] x = step^[u] x := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨i,hij,heq.symm⟩
  | succ m hm ih =>
    obtain ⟨u,hu,eq⟩ := ih
    have h : step^[m+1] x = step^[u+1] x := by
      rw [Function.iterate_succ_apply', eq, Function.iterate_succ_apply']
    rcases (Nat.succ_le_of_lt hu).eq_or_lt with hj|hj
    · exact ⟨i,hij,by rw [h,show u+1=j from hj,heq]⟩
    · exact ⟨u+1,hj,h⟩

private lemma leftover {d e : ℕ} (h : 3*e ≤ d) : 2^d*3^e ≤ 3^d := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk,pow_add,pow_mul,pow_add 3,pow_mul]
  calc
    _ = (2^3 * 3)^e * 2^k := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

/-- There is no hypothesis on cycles. Either the early correction factors
are distinct, or a repeated value saves at least 3e steps. -/
theorem height_from_count {x s m e : ℕ} (he : e ≤ evens x s) (hs : s+3*e ≤ m) :
    2^m * 3^e * (step^[m] x+1) ≤ 3^m*(x+1)*(e+1) := by
  by_cases hd : Set.InjOn (fun i => step^[i] x) ↑(dates x s)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ m by omega)
    have hi := distinct_reduced he hd
    have ht : step^[s+d] x = step^[d] (step^[s] x) := by
      rw [Nat.add_comm s d, Function.iterate_add_apply]
    rw [pow_add, ht, pow_add 3]
    calc
      _ = (2^s*3^e)*(2^d*(step^[d] (step^[s] x)+1)) := by ac_rfl
      _ ≤ (2^s*3^e)*(3^d*(step^[s] x+1)) := Nat.mul_le_mul_left _ (shifted_upper _ _)
      _ = 3^d*(2^s*3^e*(step^[s] x+1)) := by ac_rfl
      _ ≤ 3^d*(3^s*(x+1)*(e+1)) := Nat.mul_le_mul_left _ hi
      _ = _ := by ac_rfl
  · simp only [Set.InjOn, Finset.mem_coe, dates, mem_filter, mem_range] at hd
    push Not at hd
    obtain ⟨i,⟨hi,_⟩,j,⟨hj,_⟩,heq,hneq⟩ := hd
    have hs' : ∃ u < s, step^[m] x = step^[u] x := by
      rcases lt_or_gt_of_ne hneq with h|h
      · obtain ⟨u,hu,eq⟩ := repeat_shortens h heq (by omega : j ≤ m)
        exact ⟨u,hu.trans hj,eq⟩
      · obtain ⟨u,hu,eq⟩ := repeat_shortens h heq.symm (by omega : i ≤ m)
        exact ⟨u,hu.trans hi,eq⟩
    obtain ⟨u,hu,eq⟩ := hs'
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show u ≤ m by omega)
    have hd' := leftover (show 3*e ≤ d by omega)
    rw [eq,hd,pow_add,pow_add 3]
    calc
      _ = (2^d*3^e)*(2^u*(step^[u] x+1)) := by ac_rfl
      _ ≤ 3^d*(3^u*(x+1)) := Nat.mul_le_mul hd' (shifted_upper _ _)
      _ = 3^u*3^d*(x+1) := by ac_rfl
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

end Growth
