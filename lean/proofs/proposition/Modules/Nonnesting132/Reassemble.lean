import Nonnesting132.Alphabet
import Mathlib.Data.List.Permutation

namespace Nonnesting132

open List

private theorem sublist_append_edges {p A B : List ℕ} {x y : ℕ}
    (hx : p.head? = some x) (hy : p.getLast? = some y) (hs : p <+ A ++ B) :
    p <+ A ∨ p <+ B ∨ x ∈ A ∧ y ∈ B := by
  obtain ⟨left, right, rfl, hleft, hright⟩ := List.sublist_append_iff.mp hs
  by_cases hL : left = []
  · subst left
    exact Or.inr (Or.inl hright)
  by_cases hR : right = []
  · subst right
    simp only [List.append_nil]
    exact Or.inl hleft
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hL
  obtain ⟨bs, b, rfl⟩ : ∃ bs b, right = bs ++ [b] :=
    ⟨right.dropLast, right.getLast hR, (List.dropLast_concat_getLast hR).symm⟩
  have hxa : a = x := by simpa using hx
  have hyb : b = y := by
    rw [List.getLast?_append] at hy
    simpa using hy
  subst a b
  exact Or.inr (Or.inr ⟨hleft.subset (by simp), hright.subset (by simp)⟩)

theorem append_separated_avoidance {A B : List ℕ}
    (horder : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (ha : nestingFree A) (hb : nestingFree B)
    (ha' : ¬ contains231 A) (hb' : ¬ contains231 B) :
    nestingFree (A ++ B) ∧ ¬ contains231 (A ++ B) := by
  constructor
  · intro a b hne hs
    rcases sublist_append_edges (x := a) (y := a) (by simp) (by simp) hs with
      hs | hs | ⟨hA, hB⟩
    · exact ha a b hne hs
    · exact hb a b hne hs
    · exact (Nat.lt_irrefl a) (horder a hA a hB)
  · rintro ⟨a, b, c, hab, hbc, hs⟩
    rcases sublist_append_edges (x := b) (y := a) (by simp) (by simp) hs with
      hs | hs | ⟨hA, hB⟩
    · exact ha' ⟨a, b, c, hab, hbc, hs⟩
    · exact hb' ⟨a, b, c, hab, hbc, hs⟩
    · exact (Nat.lt_asymm hab) (horder b hA a hB)

/-- A sublist created by swapping two adjacent entries uses both of them. -/
private theorem use_swapped_adjacent {P L R : List ℕ} {a b : ℕ}
    (hp : P <+ L ++ b :: a :: R) :
    P <+ L ++ a :: b :: R ∨ ∃ U V, P = U ++ b :: a :: V ∧ U <+ L ∧ V <+ R := by
  obtain ⟨U, T, rfl, hU, hT⟩ := List.sublist_append_iff.mp hp
  rcases List.sublist_cons_iff.mp hT with hskipB | ⟨tail, htail, huseB⟩
  · have htail : a :: R <+ a :: b :: R := (List.sublist_cons_self b R).cons_cons a
    exact Or.inl (hU.append (hskipB.trans htail))
  · subst T
    rcases List.sublist_cons_iff.mp huseB with hskipA | ⟨V, he, huseA⟩
    · exact Or.inl (hU.append ((hskipA.cons_cons b).cons a))
    · exact Or.inr ⟨U, V, by rw [he], hU, huseA⟩

theorem swap_middle_avoidance {L R : List ℕ} {a b : ℕ}
    (hab : a < b) (hmax : ∀ x ∈ L, x ≤ a) (hmin : ∀ x ∈ R, b ≤ x)
    (hn : nestingFree (L ++ a :: b :: R)) (h231 : ¬ contains231 (L ++ a :: b :: R)) :
    nestingFree (L ++ b :: a :: R) ∧ ¬ contains231 (L ++ b :: a :: R) := by
  constructor
  · intro x y hxy hs
    rcases use_swapped_adjacent hs with h | ⟨U, V, he, hU, hV⟩
    · exact hn x y hxy h
    cases U with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨hxb, hya, hVeq⟩ := he
      subst x y
      subst V
      exact (Nat.not_le_of_lt hab) (hmin a (hV.subset (by simp)))
    | cons u us =>
      cases us with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        omega
      | cons v vs =>
        cases vs with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
          have hbL : b ∈ L := hU.subset (by simp [← he.2.2.1, ← he.2.1])
          exact (Nat.not_le_of_lt hab) (hmax b hbL)
        | cons z zs =>
          have hlen := congrArg List.length he
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega
  · rintro ⟨x, y, z, hxy, hyz, hs⟩
    rcases use_swapped_adjacent hs with h | ⟨U, V, he, hU, hV⟩
    · exact h231 ⟨x, y, z, hxy, hyz, h⟩
    cases U with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      omega
    | cons u us =>
      cases us with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        have hu := hmax u (hU.subset (by simp))
        omega
      | cons v vs =>
        have hlen := congrArg List.length he
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega


private theorem singleton_or_empty {l : List ℕ} (h : l.length ≤ 1) :
    l = [] ∨ ∃ x, l = [x] := by
  cases l with
  | nil => exact Or.inl rfl
  | cons x xs =>
    have hx : xs.length = 0 := by simp only [List.length_cons] at h; omega
    exact Or.inr ⟨x, by simp [List.length_eq_zero_iff.mp hx]⟩

private theorem middle_avoidance {L P Q K R : List ℕ}
    (hP : P.length ≤ 1) (hQ : Q.length ≤ 1) (hK : K.Perm (P ++ Q))
    (horder : ∀ x ∈ L ++ P, ∀ y ∈ Q ++ R, x < y)
    (hmax : ∀ a ∈ P, ∀ x ∈ L, x ≤ a) (hmin : ∀ b ∈ Q, ∀ x ∈ R, b ≤ x)
    (hnA : nestingFree (L ++ P)) (hnB : nestingFree (Q ++ R))
    (haA : ¬ contains231 (L ++ P)) (haB : ¬ contains231 (Q ++ R)) :
    nestingFree (L ++ K ++ R) ∧ ¬ contains231 (L ++ K ++ R) := by
  have hsafe := append_separated_avoidance horder hnA hnB haA haB
  rcases singleton_or_empty hP with rfl | ⟨a, rfl⟩
  · have hK' : K = Q := by
      rcases singleton_or_empty hQ with rfl | ⟨b, rfl⟩
      · exact hK.eq_nil
      · exact hK.eq_singleton
    subst K
    simpa only [List.append_nil, List.append_assoc] using hsafe
  · rcases singleton_or_empty hQ with rfl | ⟨b, rfl⟩
    · obtain rfl : K = [a] := hK.eq_singleton
      simpa using hsafe
    · rcases List.perm_pair.mp hK with he | he
      · subst K
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hsafe
      · subst K
        have hab := horder a (by simp) b (by simp)
        have ho : L ++ [a] ++ ([b] ++ R) = L ++ a :: b :: R := by
          rw [List.append_assoc]
          rfl
        rw [ho] at hsafe
        have hs := swap_middle_avoidance hab (hmax a (by simp)) (hmin b (by simp))
          hsafe.1 hsafe.2
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hs

/-- Inserting the maximum around the selected left and right boundary letters
preserves both avoidance conditions. -/
theorem rebuild_avoider {m : ℕ} {L P Q K R : List ℕ}
    (hp : (L ++ P ++ (Q ++ R)).Perm (doubled m))
    (hP : P.length ≤ 1) (hQ : Q.length ≤ 1) (hK : K.Perm (P ++ Q))
    (horder : ∀ x ∈ L ++ P, ∀ y ∈ Q ++ R, x < y)
    (hmax : ∀ a ∈ P, ∀ x ∈ L, x ≤ a) (hmin : ∀ b ∈ Q, ∀ x ∈ R, b ≤ x)
    (hnA : nestingFree (L ++ P)) (hnB : nestingFree (Q ++ R))
    (haA : ¬ contains231 (L ++ P)) (haB : ¬ contains231 (Q ++ R)) :
    L ++ (m + 1) :: (K ++ (m + 1) :: R) ∈ avoiders231 (m + 1) := by
  have hold : (L ++ K ++ R).Perm (doubled m) := by
    have hperm := (hK.append_left L).append_right R
    apply hperm.trans
    simpa only [List.append_assoc] using hp
  have hbound : ∀ x ∈ L ++ K ++ R, x < m + 1 := fun _ hx =>
    Nat.lt_succ_of_le (mem_doubled.mp (hold.mem_iff.mp hx)).2
  have hrel : PeakConditions L K R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      have hxA := List.mem_append_left P hx
      rcases List.mem_append.mp hy with hy | hy
      · rcases List.mem_append.mp (hK.mem_iff.mp hy) with hy | hy
        · exact hmax y hy x hx
        · exact (horder x hxA y (List.mem_append_left _ hy)).le
      · exact (horder x hxA y (List.mem_append_right _ hy)).le
    · intro x hx y hy
      have hyB := List.mem_append_right Q hy
      rcases List.mem_append.mp hx with hx | hx
      · exact (horder x (List.mem_append_left _ hx) y hyB).le
      · rcases List.mem_append.mp (hK.mem_iff.mp hx) with hx | hx
        · exact (horder x (List.mem_append_right _ hx) y hyB).le
        · exact hmin x hx y hy
    · intro x hx hy
      exact (Nat.lt_irrefl x) (horder x (List.mem_append_left _ hx) x (List.mem_append_right _ hy))
    · apply hK.nodup_iff.mpr
      have hlenNodup : ∀ {l : List ℕ}, l.length ≤ 1 → l.Nodup := by
        intro l hl
        rcases singleton_or_empty hl with rfl | ⟨x, rfl⟩ <;> simp
      refine List.nodup_append.mpr ⟨hlenNodup hP, hlenNodup hQ, ?_⟩
      intro x hx y hy
      exact Nat.ne_of_lt (horder x (List.mem_append_right _ hx) y (List.mem_append_left _ hy))
  have hsafe := middle_avoidance hP hQ hK horder hmax hmin hnA hnB haA haB
  refine ⟨?_, avoids_around_peak
    (fun x hx => hbound x (List.mem_append_left _ (List.mem_append_left _ hx)))
    (fun x hx => hbound x (List.mem_append_left _ (List.mem_append_right _ hx)))
    (fun x hx => hbound x (List.mem_append_right _ hx)) hsafe.1 hsafe.2 hrel⟩
  rw [doubled_succ]
  exact (perm_after_inserting L K R).trans (hold.append_right _)

end Nonnesting132
