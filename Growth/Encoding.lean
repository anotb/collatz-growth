/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

/-!
# Integer separation for an affine recurrence

The recurrence is B z(t+1) = A z(t) + D e(t). A collision of two digit sums
at time zero forces another collision at the next time, since the small error
sums agree modulo B. Far along the recurrence the main terms distinguish every
digit vector. Everything, including the estimates on the main terms, is integral.
-/

@[expose] public section
namespace Growth
open Finset

variable {A B D U n L K T : ℕ}

def dot (z : ℕ → ℕ) (u : Fin n → Fin L) (t : ℕ) : ℕ :=
  ∑ i : Fin n, (u i).val * z (t + i.val)

def code (A B : ℕ) (u : Fin n → Fin L) : ℕ :=
  ∑ i : Fin n, (u i).val * (A ^ i.val * B ^ (n - 1 - i.val))

lemma dot_le {z : ℕ → ℕ} (u : Fin n → Fin L) {t : ℕ}
    (hz : ∀ i < n, z (t + i) ≤ U) : dot z u t ≤ n * L * U := by
  calc
    _ ≤ ∑ _i : Fin n, L * U := by
      exact sum_le_sum fun i _ => Nat.mul_le_mul (u i).isLt.le (hz _ i.isLt)
    _ = _ := by simp [Nat.mul_assoc]

lemma code_le (u : Fin n → Fin L) (h : B ≤ A) (ha : 0 < A) :
    code A B u ≤ n * L * A ^ n := by
  calc
    _ ≤ ∑ _i : Fin n, L * A ^ n := by
      apply sum_le_sum
      intro i _
      refine Nat.mul_le_mul (u i).isLt.le ?_
      calc
        _ ≤ A^i.val * A^(n-1-i.val) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
        _ ≤ A^n := by
          rw [← pow_add]
          apply Nat.pow_le_pow_right ha
          omega
    _ = _ := by simp [Nat.mul_assoc]

lemma code_succ (A B : ℕ) (u : Fin (n+1) → Fin L) :
    code A B u = B * code A B (fun i : Fin n => u i.castSucc) +
      (u (Fin.last n)).val * A^n := by
  unfold code
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  congr 1
  · refine sum_congr rfl ?_
    intro i _
    simp only [Fin.val_castSucc]
    rw [show n+1-1-i.val = n-1-i.val+1 by omega, pow_succ]
    ac_rfl
  · simp

lemma code_injective (hc : Nat.Coprime B A) (hb : 0 < B) (hl : L ≤ B) :
    Function.Injective (code (n := n) (L := L) A B) := by
  induction n with
  | zero =>
    intro u v _
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    intro u v he
    rw [code_succ, code_succ] at he
    have hm : (u (Fin.last n)).val * A^n ≡ (v (Fin.last n)).val * A^n [MOD B] := by
      simpa [Nat.ModEq, Nat.add_mod] using congrArg (fun x => x % B) he
    have e := (Nat.ModEq.cancel_right_of_coprime (hc.pow_right n) hm).eq_of_lt_of_lt
      (lt_of_lt_of_le (u _).isLt hl) (lt_of_lt_of_le (v _).isLt hl)
    rw [e] at he
    have hstep := ih (Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel he))
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.ext e
    · exact congrFun hstep j

lemma dot_step {z e : ℕ → ℕ} (u : Fin n → Fin L) {t : ℕ}
    (hs : ∀ i < n, B * z (t+i+1) = A * z (t+i) + D * e (t+i)) :
    B * dot z u (t+1) = A * dot z u t + D * dot e u t := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_right_comm t 1, Nat.mul_left_comm B, hs _ i.isLt, Nat.mul_add]
  congr 1 <;> ac_rfl

lemma propagate {z e : ℕ → ℕ} {u v : Fin n → Fin L}
    (hb : 0 < B) (hc : Nat.Coprime B D) (he : n * L * U < B)
    (hs : ∀ i < T+n-1, B * z (i+1) = A * z i + D * e i)
    (hu : ∀ i < T+n-1, e i ≤ U)
    (h : dot z u 0 = dot z v 0) :
    ∀ t ≤ T, dot z u t = dot z v t := by
  intro t
  induction t with
  | zero => exact fun _ => h
  | succ t ih =>
    intro ht
    have step : ∀ w : Fin n → Fin L,
        B * dot z w (t+1) = A * dot z w t + D * dot e w t :=
      fun w => dot_step w (fun i hi => hs _ (by omega))
    have mx (w : Fin n → Fin L) : dot e w t < B :=
      lt_of_le_of_lt (dot_le w (fun i hi => hu (t+i) (by omega))) he
    have eq : D * dot e u t ≡ D * dot e v t [MOD B] := by
      apply Nat.ModEq.add_left_cancel' (A * dot z u t)
      rw [← step u, ih (by omega), ← step v]
      simp [Nat.ModEq]
    have ed := (Nat.ModEq.cancel_left_of_coprime hc eq).eq_of_lt_of_lt (mx u) (mx v)
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [step u, step v, ed, ih (by omega)]

lemma compare_shift {z e : ℕ → ℕ}
    (hs : ∀ i < T+n-1, B * z (i+1) = A * z i + D * e i)
    (hu : ∀ i < T+n-1, e i ≤ U)
    (hk : D * U + B * K ≤ A * K) :
    ∀ i < n, A^i * z T ≤ B^i * z (T+i) ∧
        B^i * (z (T+i) + K) ≤ A^i * (z T + K) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    obtain ⟨lo,up⟩ := ih (by omega)
    have hs' := hs (T+i) (by omega)
    have hu' := Nat.mul_le_mul_left D (hu (T+i) (by omega))
    have uk : B*(z (T+i+1)+K) ≤ A*(z (T+i)+K) := by
      rw [mul_add B, hs', mul_add A]
      omega
    rw [show T+(i+1) = T+i+1 by omega, pow_succ, pow_succ]
    constructor
    · calc
        _ = A * (A^i * z T) := by ac_rfl
        _ ≤ A * (B^i * z (T+i)) := Nat.mul_le_mul_left A lo
        _ = B^i * (A * z (T+i)) := by ac_rfl
        _ ≤ B^i * (B * z (T+i+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [mul_assoc]
    · calc
        _ = B^i * (B * (z (T+i+1)+K)) := by rw [mul_assoc]
        _ ≤ B^i * (A * (z (T+i)+K)) := Nat.mul_le_mul_left _ uk
        _ = A * (B^i * (z (T+i)+K)) := by ac_rfl
        _ ≤ A * (A^i * (z T+K)) := Nat.mul_le_mul_left _ up
        _ = _ := by ac_rfl

lemma compare_dot {z e : ℕ → ℕ} (u : Fin n → Fin L)
    (hs : ∀ i < T+n-1, B * z (i+1) = A * z i + D * e i)
    (hu : ∀ i < T+n-1, e i ≤ U)
    (hk : D * U + B * K ≤ A * K) :
    code A B u * z T ≤ B^(n-1) * dot z u T ∧
    B^(n-1) * dot z u T ≤ code A B u * (z T + K) := by
  simp only [code, dot, Finset.mul_sum, Finset.sum_mul]
  constructor
  · apply sum_le_sum
    intro i _
    have h := (compare_shift hs hu hk i.val i.isLt).1
    calc
      _ = ((u i).val * B^(n-1-i.val)) * (A^i.val*z T) := by ac_rfl
      _ ≤ ((u i).val * B^(n-1-i.val)) * (B^i.val*z (T+i.val)) :=
        Nat.mul_le_mul_left _ h
      _ = (B^(n-1-i.val) * B^i.val) * ((u i).val * z (T+i.val)) := by ac_rfl
      _ = _ := by rw [←pow_add, Nat.sub_add_cancel (by omega : i.val ≤ n-1)]
  · apply sum_le_sum
    intro i _
    have h := (compare_shift hs hu hk i.val i.isLt).2
    calc
      _ = (B^(n-1-i.val) * B^i.val) * ((u i).val * z (T+i.val)) := by
        rw [←pow_add, Nat.sub_add_cancel (by omega : i.val ≤ n-1)]
      _ = ((u i).val * B^(n-1-i.val)) * (B^i.val*z (T+i.val)) := by ac_rfl
      _ ≤ ((u i).val * B^(n-1-i.val)) * (A^i.val*(z T+K)) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.le_add_right _ K)).trans h)
      _ = _ := by ac_rfl

/-- A collision in the first n entries is impossible once the later scale dominates
all possible errors in a truncated expansion. -/
theorem encode_injective {z e : ℕ → ℕ}
    (hb : 0 < B) (ha : B ≤ A) (hc : Nat.Coprime B D) (hd : Nat.Coprime B A)
    (hl : L ≤ B) (he : n * L * U < B)
    (hs : ∀ i < T+n-1, B * z (i+1) = A * z i + D * e i)
    (hu : ∀ i < T+n-1, e i ≤ U)
    (hk : D * U + B * K ≤ A * K)
    (hbig : n * L * A^n * K < z T) :
    Function.Injective (fun u : Fin n → Fin L => dot z u 0) := by
  intro u v h
  have hT := propagate hb hc he hs hu h T le_rfl
  have bound (u : Fin n → Fin L) :
      code A B u * z T ≤ B^(n-1) * dot z u T ∧
      B^(n-1) * dot z u T < code A B u * z T + z T := by
    obtain ⟨lo,hi⟩ := compare_dot u hs hu hk
    refine ⟨lo, hi.trans_lt ?_⟩
    rw [mul_add]
    exact Nat.add_lt_add_left ((Nat.mul_le_mul_right K (code_le u ha (hb.trans_le ha))).trans_lt hbig) _
  have mono (u v : Fin n → Fin L) (hh : dot z u T = dot z v T) : code A B u ≤ code A B v := by
    by_contra! hlt
    have h1 := Nat.mul_le_mul_right (z T) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at h1
    have h2 := (bound u).1
    rw [hh] at h2
    exact (Nat.not_lt_of_le (h1.trans h2)) (bound v).2
  exact code_injective hd hb hl (le_antisymm (mono u v hT) (mono v u hT.symm))

theorem encoding_bound {z e : ℕ → ℕ} {Z : ℕ}
    (hb : 0 < B) (ha : B ≤ A) (hc : Nat.Coprime B D) (hd : Nat.Coprime B A)
    (hl : L ≤ B) (he : n * L * U < B)
    (hs : ∀ i < T+n-1, B * z (i+1) = A * z i + D * e i)
    (hu : ∀ i < T+n-1, e i ≤ U)
    (hk : D * U + B * K ≤ A * K)
    (hbig : n * L * A^n * K < z T)
    (hz : ∀ i < n, z i ≤ Z) :
    L^n ≤ n*L*Z + 1 := by
  let f : (Fin n → Fin L) → Fin (n*L*Z+1) :=
    fun u => ⟨dot z u 0, Nat.lt_succ_of_le (dot_le u (fun i hi => by simpa using hz i hi))⟩
  have inj : Function.Injective f := fun u v h =>
    encode_injective hb ha hc hd hl he hs hu hk hbig (congrArg Fin.val h)
  simpa using Fintype.card_le_of_injective f inj

end Growth
