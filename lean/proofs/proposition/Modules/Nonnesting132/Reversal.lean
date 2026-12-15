import Nonnesting132.Patterns
import Mathlib.Data.Set.Card

namespace Nonnesting132

open List

def doubled (n : ℕ) : List ℕ :=
  (List.range' 1 n).flatMap fun x => [x, x]

theorem doubled_succ (n : ℕ) : doubled (n + 1) = doubled n ++ [n + 1, n + 1] := by
  simp [doubled, List.range'_concat, Nat.add_comm]

theorem mem_doubled {x n : ℕ} : x ∈ doubled n ↔ 1 ≤ x ∧ x ≤ n := by
  simp [doubled, List.mem_range'_1]
  omega

theorem count_doubled (x n : ℕ) :
    (doubled n).count x = if 1 ≤ x ∧ x ≤ n then 2 else 0 := by
  induction n with
  | zero =>
    change 0 = _
    split <;> omega
  | succ n ih =>
    rw [doubled_succ, List.count_append, ih]
    by_cases he : x = n + 1
    · subst x
      have h : 1 ≤ n + 1 := by omega
      simp [h]
    · have hiff : (1 ≤ x ∧ x ≤ n + 1) ↔ 1 ≤ x ∧ x ≤ n := by omega
      simp [hiff, Ne.symm he]

def nestingFree (w : List ℕ) : Prop :=
  ∀ a b : ℕ, a ≠ b → ¬ [a, b, b, a] <+ w

def contains132 (w : List ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧ [a, c, b] <+ w

def contains231 (w : List ℕ) : Prop :=
  ∃ a b c : ℕ, a < b ∧ b < c ∧ [b, c, a] <+ w

def avoiders231 (n : ℕ) : Set (List ℕ) :=
  {w | w.Perm (doubled n) ∧ nestingFree w ∧ ¬ contains231 w}

theorem reverse_nesting {w : List ℕ} (hw : nestingFree w) :
    nestingFree w.reverse := by
  intro a b hab hsub
  exact hw a b hab (by simpa using hsub.reverse)

theorem reverse_contains132 {w : List ℕ} (h : contains132 w) :
    contains231 w.reverse := by
  obtain ⟨a, b, c, hab, hbc, hs⟩ := h
  exact ⟨a, b, c, hab, hbc, by simpa using hs.reverse⟩

theorem reverse_contains231 {w : List ℕ} (h : contains231 w) :
    contains132 w.reverse := by
  obtain ⟨a, b, c, hab, hbc, hs⟩ := h
  exact ⟨a, b, c, hab, hbc, by simpa using hs.reverse⟩

theorem reverse_avoiders_iff {n : ℕ} {w : List ℕ} :
    w.reverse ∈ avoiders231 n ↔ w ∈ ElizaldeLuo132.avoiders n := by
  rw [avoiders_iff]
  constructor
  · rintro ⟨hp, hn, h231⟩
    refine ⟨(List.reverse_perm w).symm.trans hp, ?_, ?_⟩
    · simpa [nestingFree] using reverse_nesting hn
    · intro a b c hab hbc hsub
      exact h231 (reverse_contains132 ⟨a, b, c, hab, hbc, hsub⟩)
  · rintro ⟨hp, hn, h132⟩
    refine ⟨(List.reverse_perm w).trans hp, reverse_nesting hn, ?_⟩
    intro h
    obtain ⟨a, b, c, hab, hbc, hs⟩ := reverse_contains231 h
    exact h132 a b c hab hbc (by simpa using hs)

theorem ncard_avoiders_eq (n : ℕ) :
    (ElizaldeLuo132.avoiders n).ncard = (avoiders231 n).ncard := by
  apply Set.BijOn.ncard_eq (f := List.reverse)
  refine ⟨fun _ hx => reverse_avoiders_iff.mpr hx,
    fun _ _ _ _ he => List.reverse_inj.mp he, ?_⟩
  intro w hw
  exact ⟨w.reverse, reverse_avoiders_iff.mp (by simpa using hw), List.reverse_reverse w⟩

end Nonnesting132
