import Nonnesting132.Counts
import Nonnesting132.Cubic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

namespace Nonnesting132

open PowerSeries
open scoped BigOperators

noncomputable def countingSeries (b e : Bool) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (count n b e : ℤ)

private theorem coeff_countingSeries (n : ℕ) (b e : Bool) :
    coeff n (countingSeries b e) = count n b e := by
  rw [countingSeries, coeff_mk]

private theorem coeff_product (n : ℕ) (a b c d : Bool) :
    coeff n (countingSeries a b * countingSeries c d) =
      ∑ j ∈ Finset.range (n + 1), (count j a b : ℤ) * count (n - j) c d := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_countingSeries]

theorem series_unrestricted_end (b : Bool) :
    countingSeries b false =
      (if b then X else 1) + X *
        (countingSeries b false * countingSeries false false +
         countingSeries b true * countingSeries false false +
         countingSeries b false * countingSeries true false +
         2 * (countingSeries b true * countingSeries true false)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    cases b <;> simp [coeff_countingSeries, count_zero]
  | succ m =>
    have hbase : coeff (m + 1) (if b then (X : PowerSeries ℤ) else 1) =
        if b = true ∧ m = 0 then 1 else 0 := by
      cases b <;> simp [coeff_X, coeff_one, eq_comm]
    simp only [map_add, hbase, coeff_succ_X_mul, two_mul, coeff_product,
      coeff_countingSeries]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · cases b <;> norm_num [count_zero, count_one, Finset.sum_range_succ]
    · have h := congrArg (fun v : ℕ => (v : ℤ)) (count_unrestricted_end m hm b)
      push_cast [Nat.cast_sum] at h
      simpa only [Nat.ne_of_gt hm, and_false, ite_false, zero_add, Finset.sum_add_distrib,
        two_mul, add_mul] using h

theorem series_required_end (b : Bool) :
    countingSeries b true = X *
      (countingSeries b false + countingSeries b true + (if b then 1 else 0)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    cases b <;> simp [coeff_countingSeries, coeff_zero_X_mul, count_zero]
  | succ m =>
    simp only [coeff_countingSeries, coeff_succ_X_mul, map_add]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · cases b <;> norm_num [coeff_one, count_zero, count_one]
    · have hbase : coeff m (if b then 1 else (0 : PowerSeries ℤ)) = 0 := by
        cases b <;> simp [coeff_one, Nat.ne_of_gt hm]
      simp only [hbase, add_zero]
      exact_mod_cast count_required_end m hm b

theorem countingSeries_cubic :
    let x : PowerSeries ℤ := X
    let p := countingSeries false false
    x ^ 3 * p ^ 3 - (x ^ 3 + 3 * x ^ 2 + x) * p ^ 2 +
      (2 * x ^ 2 - x + 1) * p + x - 1 = 0 := by
  dsimp only
  apply cubic_of_recursions _ _ (countingSeries true false)
    (countingSeries false true) (countingSeries true true) X_ne_zero
  · intro h
    have h0 := congrArg (coeff 0) h
    simp [map_sub, coeff_one, coeff_X] at h0
  · intro h
    have h0 := congrArg (coeff 0) h
    simp at h0
  · have hp := series_unrestricted_end false
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    linear_combination hp
  · have hr := series_required_end false
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hr
    linear_combination hr
  · have hs := series_required_end true
    simp only [↓reduceIte] at hs
    linear_combination hs
  · have hq := series_unrestricted_end true
    simp only [↓reduceIte] at hq
    linear_combination hq

private def unrestrictedEquiv (n : ℕ) : Words n false false ≃ avoiders231 n where
  toFun w := ⟨w.val, w.property.1⟩
  invFun w := ⟨w.val, w.property, by simp, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem original_series_eq : ElizaldeLuo132.series = countingSeries false false := by
  apply PowerSeries.ext
  intro n
  rw [ElizaldeLuo132.series, coeff_mk, coeff_countingSeries, ncard_avoiders_eq, count,
    Nat.card_congr (unrestrictedEquiv n), Nat.card_coe_set_eq]

end Nonnesting132
