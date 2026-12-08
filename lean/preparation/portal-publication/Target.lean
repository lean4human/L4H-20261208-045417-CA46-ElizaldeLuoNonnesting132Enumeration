import Mathlib.Data.List.Range
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PowerSeries.Basic

open PowerSeries

/-- A realization of the pattern assigns increasing values to its ranks
    and appears as a subsequence of the word. -/
def ElizaldeLuo132.occurs (pattern word : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ value : ℕ → ℕ,
    (∀ r, 1 ≤ r → r < ranks → value r < value (r + 1)) ∧
    (∀ r, 1 ≤ r → r ≤ ranks → value r ∈ word) ∧
    (pattern.map value).Sublist word

/-- Words on two copies of each letter from 1 through n with neither a nesting
    nor an occurrence of 132. -/
def ElizaldeLuo132.avoiders (n : ℕ) : Set (List ℕ) :=
  {word | word.Perm ((List.range' 1 n).flatMap fun i => [i, i]) ∧
    ¬ occurs [1, 2, 2, 1] word ∧ ¬ occurs [2, 1, 1, 2] word ∧
    ¬ occurs [1, 3, 2] word}

/-- The ordinary counting series, with degree n indexing words of length 2n. -/
noncomputable def ElizaldeLuo132.series : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((avoiders n).ncard : ℤ)

/-- The 132 part of Elizalde–Luo, arXiv:2412.00336v1, Problem 1.
    Archer–Laudone, arXiv:2502.13309v2, Theorem 2.8 gives the cubic for
    231. Complementing the labels carries 231 to 132 and preserves nesting. -/
def wishpool_target_prop : Prop :=
  let x : PowerSeries ℤ := X
  let P := ElizaldeLuo132.series
  x ^ 3 * P ^ 3 - (x ^ 3 + 3 * x ^ 2 + x) * P ^ 2 +
    (2 * x ^ 2 - x + 1) * P + x - 1 = 0
