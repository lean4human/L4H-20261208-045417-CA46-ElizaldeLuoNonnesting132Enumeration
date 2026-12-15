import Target
import Mathlib.Data.List.Perm.Basic

namespace Nonnesting132

open List

theorem occurs132_iff {w : List ℕ} :
    ElizaldeLuo132.occurs [1, 3, 2] w ↔
      ∃ a b c : ℕ, a < b ∧ b < c ∧ [a, c, b] <+ w := by
  constructor
  · rintro ⟨f, hinc, _, hsub⟩
    exact ⟨f 1, f 2, f 3, hinc 1 (by decide) (by decide), hinc 2 (by decide) (by decide), hsub⟩
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    let f (r : ℕ) := if r = 1 then a else if r = 2 then b else c
    refine ⟨f, ?_, ?_, hsub⟩
    · intro r h1 hr
      change r < 3 at hr
      have he : r = 1 ∨ r = 2 := by omega
      rcases he with rfl | rfl
      · exact hab
      · exact hbc
    · intro r h1 hr
      change r ≤ 3 at hr
      have he : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases he with rfl | rfl | rfl
      · exact hsub.subset (by simp [f])
      · exact hsub.subset (by simp [f])
      · exact hsub.subset (by simp [f])

theorem occurs1221_iff {w : List ℕ} :
    ElizaldeLuo132.occurs [1, 2, 2, 1] w ↔
      ∃ a b : ℕ, a < b ∧ [a, b, b, a] <+ w := by
  constructor
  · rintro ⟨f, hinc, _, hsub⟩
    exact ⟨f 1, f 2, hinc 1 (by decide) (by decide), hsub⟩
  · rintro ⟨a, b, hab, hsub⟩
    let f (r : ℕ) := if r = 1 then a else b
    refine ⟨f, ?_, ?_, hsub⟩
    · intro r h1 hr
      change r < 2 at hr
      obtain rfl : r = 1 := by omega
      exact hab
    · intro r h1 hr
      change r ≤ 2 at hr
      have he : r = 1 ∨ r = 2 := by omega
      rcases he with rfl | rfl
      · exact hsub.subset (by simp [f])
      · exact hsub.subset (by simp [f])

theorem occurs2112_iff {w : List ℕ} :
    ElizaldeLuo132.occurs [2, 1, 1, 2] w ↔
      ∃ a b : ℕ, b < a ∧ [a, b, b, a] <+ w := by
  constructor
  · rintro ⟨f, hinc, _, hsub⟩
    exact ⟨f 2, f 1, hinc 1 (by decide) (by decide), hsub⟩
  · rintro ⟨a, b, hab, hsub⟩
    let f (r : ℕ) := if r = 1 then b else a
    refine ⟨f, ?_, ?_, hsub⟩
    · intro r h1 hr
      change r < 2 at hr
      obtain rfl : r = 1 := by omega
      exact hab
    · intro r h1 hr
      change r ≤ 2 at hr
      have he : r = 1 ∨ r = 2 := by omega
      rcases he with rfl | rfl
      · exact hsub.subset (by simp [f])
      · exact hsub.subset (by simp [f])

theorem avoiders_iff {n : ℕ} {w : List ℕ} :
    w ∈ ElizaldeLuo132.avoiders n ↔
      w.Perm ((List.range' 1 n).flatMap fun i => [i, i]) ∧
      (∀ a b : ℕ, a ≠ b → ¬ ([a, b, b, a] <+ w)) ∧
      (∀ a b c : ℕ, a < b → b < c → ¬ ([a, c, b] <+ w)) := by
  change w.Perm _ ∧ ¬ ElizaldeLuo132.occurs [1, 2, 2, 1] w ∧
    ¬ ElizaldeLuo132.occurs [2, 1, 1, 2] w ∧ ¬ ElizaldeLuo132.occurs [1, 3, 2] w ↔ _
  simp only [occurs1221_iff, occurs2112_iff, occurs132_iff, not_exists, not_and]
  constructor
  · rintro ⟨hp, h₁, h₂, h₃⟩
    refine ⟨hp, ?_, fun a b c hab hbc => h₃ a b c hab hbc⟩
    intro a b hne hsub
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h₁ a b hlt hsub
    · exact h₂ a b hgt hsub
  · rintro ⟨hp, hnest, h₃⟩
    exact ⟨hp, fun a b hab => hnest a b (Nat.ne_of_lt hab),
      fun a b hab => hnest a b (Nat.ne_of_gt hab), h₃⟩

end Nonnesting132
