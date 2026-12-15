import Nonnesting132.Alphabet

namespace Nonnesting132

open List

def raise (k : ℕ) (w : List ℕ) := w.map (k + ·)

def lower (k : ℕ) (w : List ℕ) := w.map (· - k)

theorem lower_raise (k : ℕ) (w : List ℕ) : lower k (raise k w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (k + a - k) :: lower k (raise k w) = a :: w
    rw [ih, Nat.add_sub_cancel_left]

theorem raise_lower {k : ℕ} {w : List ℕ} (hk : ∀ x ∈ w, k ≤ x) :
    raise k (lower k w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := hk a (by simp)
    have hw := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    change (k + (a - k)) :: raise k (lower k w) = a :: w
    rw [hw, Nat.add_sub_of_le ha]

theorem raise_avoids {k : ℕ} {w : List ℕ} (hn : nestingFree w) (ha : ¬ contains231 w) :
    nestingFree (raise k w) ∧ ¬ contains231 (raise k w) := by
  have hge : ∀ x ∈ raise k w, k ≤ x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    omega
  constructor
  · intro a b hab hs
    have h1 := hge a (hs.subset (by simp))
    have h2 := hge b (hs.subset (by simp))
    have h := (hs.map (· - k))
    change [a - k, b - k, b - k, a - k] <+ lower k (raise k w) at h
    rw [lower_raise] at h
    exact hn (a - k) (b - k) (by omega) h
  · rintro ⟨a, b, c, hab, hbc, hs⟩
    have h1 := hge a (hs.subset (by simp))
    have h2 := hge b (hs.subset (by simp))
    have h3 := hge c (hs.subset (by simp))
    have h := hs.map (· - k)
    change [b - k, c - k, a - k] <+ lower k (raise k w) at h
    rw [lower_raise] at h
    exact ha ⟨a - k, b - k, c - k, by omega, by omega, h⟩

theorem lower_avoids {k : ℕ} {w : List ℕ} (hk : ∀ x ∈ w, k ≤ x)
    (hn : nestingFree w) (ha : ¬ contains231 w) :
    nestingFree (lower k w) ∧ ¬ contains231 (lower k w) := by
  constructor
  · intro a b hab hs
    have h := hs.map (k + ·)
    change [k + a, k + b, k + b, k + a] <+ raise k (lower k w) at h
    rw [raise_lower hk] at h
    exact hn (k + a) (k + b) (by omega) h
  · rintro ⟨a, b, c, hab, hbc, hs⟩
    have h := hs.map (k + ·)
    change [k + b, k + c, k + a] <+ raise k (lower k w) at h
    rw [raise_lower hk] at h
    exact ha ⟨k + a, k + b, k + c, by omega, by omega, h⟩

theorem upperDeck_mem {k m x : ℕ} (hk : k ≤ m) (hx : x ∈ upperDeck k m) :
    k < x ∧ x ≤ m := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have hy' := mem_doubled.mp hy
  omega

theorem lower_avoider {k m : ℕ} {w : List ℕ} (hk : k ≤ m)
    (hp : w.Perm (upperDeck k m)) (hn : nestingFree w) (ha : ¬ contains231 w) :
    lower k w ∈ avoiders231 (m - k) := by
  have hge : ∀ x ∈ w, k ≤ x := fun _ hx => (upperDeck_mem hk (hp.mem_iff.mp hx)).1.le
  have hp' : (lower k w).Perm (lower k (raise k (doubled (m - k)))) := hp.map _
  rw [lower_raise] at hp'
  exact ⟨hp', lower_avoids hge hn ha⟩

theorem combine_decks {k m : ℕ} {A B : List ℕ} (hk : k ≤ m)
    (hA : A.Perm (doubled k)) (hB : B.Perm (upperDeck k m)) :
    (A ++ B).Perm (doubled m) := by
  apply List.perm_iff_count.mpr
  intro x
  rw [List.count_append, hA.count_eq, hB.count_eq, count_upperDeck k m x hk,
    count_doubled, count_doubled]
  split <;> split <;> split <;> omega

theorem order_decks {k m : ℕ} {A B : List ℕ} (hk : k ≤ m)
    (hA : A.Perm (doubled k)) (hB : B.Perm (upperDeck k m)) :
    ∀ x ∈ A, ∀ y ∈ B, x < y := by
  intro x hx y hy
  exact Nat.lt_of_le_of_lt (mem_doubled.mp (hA.mem_iff.mp hx)).2
    (upperDeck_mem hk (hB.mem_iff.mp hy)).1

theorem top_of_deck {k : ℕ} {A : List ℕ} (hA : A.Perm (doubled k)) : top A = k := by
  induction A with
  | nil =>
    have hz := hA.length_eq
    cases k with
    | zero => rfl
    | succ k => simp [doubled_succ] at hz
  | cons x xs =>
    have hupper : ∀ a ∈ x :: xs, a ≤ k :=
      fun a ha => (mem_doubled.mp (hA.mem_iff.mp ha)).2
    have htop : ∀ L : List ℕ, (∀ a ∈ L, a ≤ k) → top L ≤ k := by
      intro L hL
      induction L with
      | nil => exact Nat.zero_le _
      | cons a as ih =>
        exact Nat.max_le.mpr ⟨hL a (by simp), ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))⟩
    refine Nat.le_antisymm (htop _ hupper) ?_
    by_cases hk : k = 0
    · simp [hk]
    · have hm : k ∈ x :: xs := hA.mem_iff.mpr (mem_doubled.mpr ⟨by omega, le_rfl⟩)
      have hb : ∀ L : List ℕ, k ∈ L → k ≤ top L := by
        intro L hL
        induction L with
        | nil => simp at hL
        | cons a as ih =>
          change k ≤ max a (top as)
          rcases List.mem_cons.mp hL with rfl | hL
          · exact Nat.le_max_left _ _
          · exact (ih hL).trans (Nat.le_max_right _ _)
      exact hb _ hm

end Nonnesting132
