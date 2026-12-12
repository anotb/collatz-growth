/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Growth.Envelope

/-! # A consequence stated without logarithms -/

@[expose] public section
namespace Growth

/-- The maximal multiplier (3/2)^m is unattainable even up to any
fixed polynomial loss. The starting value and degree are fixed first. -/
theorem subpower (x d : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, 2^m * m^d * step^[m] x < 3^m := by
  let k₀ := x + 247
  let v := 2*(k₀+11)^2+5
  have h₀ : 247 ≤ k₀ := by unfold k₀; omega
  have hx : x+1 ≤ 2^(2^k₀) :=
    (show x+1 ≤ k₀ by unfold k₀; omega).trans
      ((le_two_pow_growth k₀).trans (le_two_pow_growth _))
  have hk : k₀ ≤ v := by
    have h : k₀+11 ≤ (k₀+11)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    unfold v
    omega
  refine ⟨2^(v+160*(d+1)),?_⟩
  intro m hm
  have hv : 2^v ≤ m := (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans hm
  have hpos : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos _) hm
  have hm' : x+1 ≤ m :=
    (show x+1 ≤ k₀ by unfold k₀; omega).trans
      (hk.trans ((le_two_pow_growth _).trans hv))
  let j := Nat.log 2 m + 1
  have hj := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hpos.ne').2 hm
  have ht : m < 2^j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have he : j*(d+1) ≤ j^2/160 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 160)).mpr
    rw [Nat.mul_assoc, Nat.mul_comm (d+1), sq]
    exact Nat.mul_le_mul_left j (by unfold j; omega)
  have hweight : m^d*(x+1) ≤ 3^(j^2/160) := by
    calc
      _ ≤ m^d*m := Nat.mul_le_mul_left _ hm'
      _ = m^(d+1) := (pow_succ _ _).symm
      _ ≤ (2^j)^(d+1) := Nat.pow_le_pow_left ht.le _
      _ = 2^(j*(d+1)) := (pow_mul _ _ _).symm
      _ ≤ 2^(j^2/160) := Nat.pow_le_pow_right (by decide) he
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  apply Nat.lt_of_mul_lt_mul_right (a := x+1)
  calc
    _ = 2^m*(m^d*(x+1))*step^[m] x := by ac_rfl
    _ < 2^m*(3^(j^2/160))*(step^[m] x+1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hweight))
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _)
          (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))))
    _ ≤ 3^m*(x+1) := envelope h₀ hx hv

end Growth
