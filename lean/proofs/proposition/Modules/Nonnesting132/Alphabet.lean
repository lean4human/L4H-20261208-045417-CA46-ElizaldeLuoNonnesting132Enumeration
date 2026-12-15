import Nonnesting132.Parents
import Mathlib.Data.List.Count

namespace Nonnesting132

open List

def top (A : List ℕ) : ℕ := A.foldr max 0

private theorem top_upper (A : List ℕ) : ∀ x ∈ A, x ≤ top A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    intro x hx
    change x ≤ max a (top A)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact (ih x hx).trans (Nat.le_max_right _ _)

private theorem top_mem_or_zero (A : List ℕ) : top A = 0 ∨ top A ∈ A := by
  induction A with
  | nil => exact Or.inl rfl
  | cons a A ih =>
    change max a (top A) = 0 ∨ max a (top A) ∈ a :: A
    by_cases h : a ≤ top A
    · rw [max_eq_right h]
      exact ih.imp id (List.mem_cons_of_mem _)
    · rw [max_eq_left (by omega)]
      exact Or.inr (by simp)

def upperDeck (k m : ℕ) : List ℕ := (doubled (m - k)).map (fun x => k + x)

theorem count_upperDeck (k m x : ℕ) (hkm : k ≤ m) :
    (upperDeck k m).count x = if k < x ∧ x ≤ m then 2 else 0 := by
  by_cases h : k ≤ x
  · let y := x - k
    have hy : k + y = x := by dsimp [y]; omega
    conv_lhs => rw [← hy]
    rw [upperDeck, List.count_map_of_injective _ _ (by intro a b he; omega), count_doubled]
    have he : (1 ≤ y ∧ y ≤ m - k) ↔ (k < x ∧ x ≤ m) := by dsimp [y]; omega
    simp [he]
  · have hn : x ∉ upperDeck k m := by
      simp only [upperDeck, List.mem_map]
      rintro ⟨y, _, he⟩
      omega
    rw [List.count_eq_zero.mpr hn]
    simp [show ¬ k < x by omega]

theorem separated_alphabets {m : ℕ} {A B : List ℕ}
    (hp : (A ++ B).Perm (doubled m)) (hs : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    top A ≤ m ∧ A.Perm (doubled (top A)) ∧ B.Perm (upperDeck (top A) m) := by
  let k := top A
  have hm : ∀ x ∈ A ++ B, 1 ≤ x ∧ x ≤ m :=
    fun _ hx => mem_doubled.mp (hp.mem_iff.mp hx)
  have hkm : k ≤ m := by
    rcases top_mem_or_zero A with h | h
    · simp [k, h]
    · exact (hm k (List.mem_append_left _ h)).2
  have hB : ∀ y ∈ B, k < y := by
    intro y hy
    rcases top_mem_or_zero A with h | h
    · have hh := (hm y (List.mem_append_right _ hy)).1
      rw [show k = 0 from h]
      omega
    · exact hs k h y hy
  refine ⟨hkm, List.perm_iff_count.mpr ?_, List.perm_iff_count.mpr ?_⟩
  · intro x
    change A.count x = (doubled k).count x
    rw [count_doubled]
    have ht := hp.count_eq x
    rw [List.count_append, count_doubled] at ht
    by_cases h : 1 ≤ x ∧ x ≤ k
    · have hz : B.count x = 0 := List.count_eq_zero.2 (fun hx => (Nat.not_lt_of_ge h.2) (hB x hx))
      simp [hz, h, h.2.trans hkm] at ht ⊢
      exact ht
    · have hz : A.count x = 0 := List.count_eq_zero.2
        (fun hx => h ⟨(hm x (List.mem_append_left _ hx)).1, top_upper A x hx⟩)
      simp [hz, h]
  · intro x
    change B.count x = (upperDeck k m).count x
    rw [count_upperDeck k m x hkm]
    have ht := hp.count_eq x
    rw [List.count_append, count_doubled] at ht
    by_cases h : k < x ∧ x ≤ m
    · have hx1 : 1 ≤ x := by omega
      have hz : A.count x = 0 := List.count_eq_zero.2 (fun hx => (Nat.not_lt_of_ge (top_upper A x hx)) h.1)
      simp [hz, h, hx1] at ht ⊢
      exact ht
    · have hz : B.count x = 0 := List.count_eq_zero.2
        (fun hx => h ⟨hB x hx, (hm x (List.mem_append_right _ hx)).2⟩)
      simp [hz, h]

end Nonnesting132
