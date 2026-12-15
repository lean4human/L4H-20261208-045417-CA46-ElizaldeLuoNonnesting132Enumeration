import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Nonnesting132

/-- Eliminate the three boundary-counting series using ring identities and cancellation. -/
theorem cubic_of_recursions {R : Type*} [CommRing R] [IsDomain R]
    (x p q r s : R) (hx : x ≠ 0) (hneg : 1 - x ≠ 0) (hpos : 1 + x ≠ 0)
    (hp : p = 2 * x * r * q + x * p * q + x * r * p + x * p ^ 2 + 1)
    (hr : r = x * p + x * r)
    (hs : s = x + x * q + x * s)
    (hq : q = 2 * x * s * q + x * q ^ 2 + x * s * p + x * q * p + x) :
    x ^ 3 * p ^ 3 - (x ^ 3 + 3 * x ^ 2 + x) * p ^ 2 +
      (2 * x ^ 2 - x + 1) * p + x - 1 = 0 := by
  let A := x * (1 + x) * p
  let N := (1 - x) * (p - 1) - x * p ^ 2
  let B := 1 - x - 2 * x ^ 2 - x * p
  let C := -x * (1 - x) - x ^ 2 * p
  let D := x * (1 + x)
  have hA : A * q = N := by
    dsimp [A, N]
    linear_combination (x - 1) * hp - x * (2 * q + p) * hr
  have hB : B * q + C - D * q ^ 2 = 0 := by
    dsimp [B, C, D]
    linear_combination (1 - x) * hq + x * (2 * q + p) * hs
  have hresultant : B * N * A + C * A ^ 2 - D * N ^ 2 = 0 := by
    rw [← hA]
    linear_combination A ^ 2 * hB
  have hfactor :
      B * N * A + C * A ^ 2 - D * N ^ 2 =
        (x * (1 - x) * (1 + x)) *
          (x ^ 3 * p ^ 3 - (x ^ 3 + 3 * x ^ 2 + x) * p ^ 2 +
            (2 * x ^ 2 - x + 1) * p + x - 1) := by
    dsimp [A, B, C, D, N]
    ring
  rw [hfactor] at hresultant
  exact (mul_eq_zero.mp hresultant).resolve_left (mul_ne_zero (mul_ne_zero hx hneg) hpos)

end Nonnesting132
