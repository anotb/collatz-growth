/-
Copyright (c) 2026 Rahil Banthia. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Logic.Function.Iterate
public import Growth.Height
public import Growth.Cover

/-! # A lower bound on even inputs to every positive Collatz trajectory

All times count shortcut steps. Any halving built into an odd step is excluded
from the count. The base of the integer logarithm is two.
-/

@[expose] public section
namespace CollatzGrowth

/-- The shortcut map on natural numbers. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2

/-- Count even inputs at times zero through m-1, including repeated visits. -/
def E (x m : ℕ) : ℕ := ((Finset.range m).filter fun i => T^[i] x % 2 = 0).card

/-- Partition the first m*b steps into m blocks of b consecutive steps.
Count the blocks which contain at least one even input. -/
def B (x b m : ℕ) : ℕ :=
  ((Finset.range m).filter fun i => 0 < E (T^[i*b] x) b).card

/-- The number of even inputs is at least logarithmic on a single scale. -/
theorem local_bound (x L : ℕ) (hL : 256 ≤ L) (hx : x+1 ≤ 2^(2^L/32)) :
    L < 16*E x (2^L) :=
  Growth.one_scale hL hx

/-- The number of even inputs grows at least quadratically in log time,
with a single additive loss depending on the initial scale. -/
theorem count (x k₀ m : ℕ) (h₀ : 247 ≤ k₀) (hx : x+1 ≤ 2^(2^k₀)) (hm : 2^(k₀+5) ≤ m) :
    (Nat.log 2 m + 1)^2 + (Nat.log 2 m - 5) ≤ 160*E x m + (k₀+11)^2 :=
  Growth.count160 h₀ hx hm

/-- The block length is arbitrary and can vary with the starting value and time. -/
theorem local_blocks (x b L : ℕ) (hb : 0 < b) (hL : 256 ≤ L)
    (hx : x+1 ≤ 2^(2^L*b/32)) :
    L < 16 * B x b (2^L) :=
  Growth.block_count_pos hL hb hx

/-- The squared-logarithm estimate holds for occupied blocks as well. -/
theorem blocks (x b k₀ m : ℕ) (hb : 0 < b) (h₀ : 247 ≤ k₀)
    (hx : x+1 ≤ 2^(2^k₀*b)) (hm : 2^(k₀+5) ≤ m) :
    (Nat.log 2 m + 1)^2 + (Nat.log 2 m - 5) ≤ 160*B x b m + (k₀+11)^2 :=
  Growth.count_blocks hb h₀ hx hm

/-- A cover by intervals of b consecutive dates, with arbitrary start times S.
For example one may take s equal to the ceiling of the square root of 320*|S|. -/
theorem cover (x H b N s : ℕ) (hb : 0 < b) (hx : x+1 ≤ 2^H)
    (S : Finset ℕ) (hs : 320*S.card ≤ s^2)
    (hc : ∀ t < N, T^[t] x % 2 = 0 → ∃ a ∈ S, a ≤ t ∧ t < a+b) :
    N < 2^(258+s)*(H+b) :=
  Growth.uniform_cover hb hx S hs hc

/-- Each of the first e even visits saves a factor of three in the
height estimate, with a total correction at most e+1. The last 3e
steps allow for the possibility that the trajectory has repeated. -/
theorem height (x s m e : ℕ) (he : e ≤ E x s) (hs : s+3*e ≤ m) :
    2^m * 3^e * (T^[m] x+1) ≤ 3^m*(x+1)*(e+1) :=
  Growth.height_from_count he hs

/-- A uniform height estimate with an explicit starting time. -/
theorem bound (x k₀ m : ℕ) (h₀ : 247 ≤ k₀) (hx : x+1 ≤ 2^(2^k₀))
    (hm : 2^(2*(k₀+11)^2+5) ≤ m) :
    2^m * 3^((Nat.log 2 m + 1)^2/160) * (T^[m] x+1) ≤ 3^m * (x+1) :=
  Growth.envelope h₀ hx hm

/-- Every fixed positive orbit is eventually smaller than (3/2)^m divided
by any prescribed fixed power of m. Exponential growth is still possible
under this bound. -/
theorem growth (x d : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, 2^m * m^d * T^[m] x < 3^m :=
  Growth.subpower x d

end CollatzGrowth
