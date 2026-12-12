module

import Solution

/-! Check the public proof against a standalone set of statements. -/

namespace ExternalCheck

def T (n : ℕ) : ℕ := if n%2 = 0 then n/2 else (3*n+1)/2

def E (x m : ℕ) := ((Finset.range m).filter fun i => T^[i] x % 2 = 0).card

example : ∀ x L : ℕ, 256 ≤ L → x+1 ≤ 2^(2^L/32) → L < 16*E x (2^L) :=
  CollatzGrowth.local_bound

example : ∀ x b m : ℕ, 247 ≤ b → x+1 ≤ 2^(2^b) → 2^(b+5) ≤ m →
    (Nat.log 2 m + 1)^2 + (Nat.log 2 m - 5) ≤ 160*E x m + (b+11)^2 :=
  CollatzGrowth.count

example : ∀ x s m e : ℕ, e ≤ E x s → s+3*e ≤ m →
    2^m * 3^e * (T^[m] x+1) ≤ 3^m*(x+1)*(e+1) :=
  CollatzGrowth.height

example : ∀ x b m : ℕ, 247 ≤ b → x+1 ≤ 2^(2^b) → 2^(2*(b+11)^2+5) ≤ m →
    2^m * 3^((Nat.log 2 m+1)^2/160) * (T^[m] x+1) ≤ 3^m*(x+1) :=
  CollatzGrowth.bound

example : ∀ x d : ℕ, ∃ M : ℕ, ∀ m ≥ M, 2^m * m^d * T^[m] x < 3^m :=
  CollatzGrowth.growth

/-- Reconstruct block occupancy directly from the count of even inputs. -/
def B (x b m : ℕ) := ((Finset.range m).filter fun i => 0 < E (T^[i*b] x) b).card

example : ∀ x b L : ℕ, 0 < b → 256 ≤ L → x+1 ≤ 2^(2^L*b/32) → L < 16*B x b (2^L) :=
  CollatzGrowth.local_blocks

example : ∀ x b h m : ℕ, 0 < b → 247 ≤ h → x+1 ≤ 2^(2^h*b) → 2^(h+5) ≤ m →
    (Nat.log 2 m + 1)^2 + (Nat.log 2 m - 5) ≤ 160*B x b m + (h+11)^2 :=
  CollatzGrowth.blocks

example : ∀ x H b N s : ℕ, 0 < b → x+1 ≤ 2^H → ∀ S : Finset ℕ, 320*S.card ≤ s^2 →
    (∀ t < N, T^[t] x % 2 = 0 → ∃ a ∈ S, a ≤ t ∧ t < a+b) → N < 2^(258+s)*(H+b) :=
  CollatzGrowth.cover

-- Two consecutive pairs of steps from 5 each have an even input.
example : B 5 2 2 = 2 := by decide

-- The convention counts 8, 4, 2. The halving inside 5 ↦ 8 is excluded.
example : T^[4] 5 = 1 ∧ E 5 4 = 3 := by decide
example : E 1 10 = 5 := by decide

end ExternalCheck
