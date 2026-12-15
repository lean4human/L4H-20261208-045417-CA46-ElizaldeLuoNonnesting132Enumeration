import Nonnesting132.Reversal

namespace Nonnesting132

open List

/-- Inserting a specified letter either supplies an entry of a sublist or is skipped. -/
private theorem sublist_insert_iff {l A B : List ℕ} {M : ℕ} :
    l <+ A ++ M :: B ↔
      l <+ A ++ B ∨ ∃ left right, l = left ++ M :: right ∧ left <+ A ∧ right <+ B := by
  constructor
  · intro h
    obtain ⟨left, tail, rfl, hl, hr⟩ := List.sublist_append_iff.mp h
    rcases List.sublist_cons_iff.mp hr with ht | ⟨right, rfl, ht⟩
    · exact Or.inl (hl.append ht)
    · exact Or.inr ⟨left, right, rfl, hl, ht⟩
  · rintro (h | ⟨left, right, rfl, hl, hr⟩)
    · exact h.trans ((List.Sublist.refl A).append (List.sublist_cons_self _ _))
    · exact hl.append (hr.cons_cons M)

/-- A split at the first copy of a distinguished letter is unique. -/
private theorem first_split {M : ℕ} {A B C D : List ℕ}
    (hA : M ∉ A) (hC : M ∉ C) (h : A ++ M :: B = C ++ M :: D) :
    A = C ∧ B = D := by
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => simpa using h
    | cons c C =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact (hC (by simp [h.1])).elim
  | cons a A ih =>
    cases C with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact (hA (by simp [h.1])).elim
    | cons c C =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih (fun hn => hA (List.mem_cons_of_mem _ hn))
        (fun hn => hC (List.mem_cons_of_mem _ hn)) h.2
      exact ⟨by rw [h.1], rfl⟩

private theorem marked_sublist {M : ℕ} {l r A B : List ℕ}
    (hl : M ∉ l) (hA : M ∉ A) :
    l ++ M :: r <+ A ++ M :: B ↔
      l ++ M :: r <+ A ++ B ∨ l <+ A ∧ r <+ B := by
  rw [sublist_insert_iff]
  constructor
  · rintro (h | ⟨l', r', he, hL, hR⟩)
    · exact Or.inl h
    · obtain ⟨rfl, rfl⟩ := first_split hl (fun hm => hA (hL.subset hm)) he
      exact Or.inr ⟨hL, hR⟩
  · rintro (h | ⟨hL, hR⟩)
    · exact Or.inl h
    · exact Or.inr ⟨l, r, rfl, hL, hR⟩

private theorem sublist_of_omits_mark {M : ℕ} {l A B : List ℕ} (hl : M ∉ l)
    (h : l <+ A ++ M :: B) : l <+ A ++ B := by
  rcases sublist_insert_iff.mp h with h | ⟨l', r', he, _, _⟩
  · exact h
  · exact (hl (by simp [he])).elim

private theorem absent_mark_not_sublist {M : ℕ} {l A : List ℕ}
    (hl : M ∈ l) (hA : M ∉ A) : ¬ l <+ A :=
  fun h => hA (h.subset hl)

private theorem singleton_marked_iff {M : ℕ} {l r A B C : List ℕ}
    (hl : M ∉ l) (hr : M ∉ r) (ha : M ∉ A) (hb : M ∉ B) (hc : M ∉ C) :
    l ++ M :: r <+ A ++ M :: (B ++ M :: C) ↔
      l <+ A ∧ r <+ B ++ C ∨ l <+ A ++ B ∧ r <+ C := by
  rw [marked_sublist hl ha]
  have hoff : l ++ M :: r <+ (A ++ B) ++ M :: C ↔ l <+ A ++ B ∧ r <+ C := by
    rw [marked_sublist hl (by simp [ha, hb]), or_iff_right]
    exact absent_mark_not_sublist (M := M) (by simp) (by simp [ha, hb, hc])
  simp only [List.append_assoc] at hoff
  rw [hoff]
  constructor
  · rintro (h | ⟨hL, hR⟩)
    · exact Or.inr h
    · exact Or.inl ⟨hL, sublist_of_omits_mark hr hR⟩
  · rintro (⟨hL, hR⟩ | h)
    · exact Or.inr ⟨hL, hR.trans ((List.Sublist.refl B).append (List.sublist_cons_self _ _))⟩
    · exact Or.inl h

private theorem double_marked_iff {M : ℕ} {l b r A B C : List ℕ}
    (hl : M ∉ l) (hm : M ∉ b) (ha : M ∉ A) (hb : M ∉ B) (hc : M ∉ C) :
    l ++ M :: (b ++ M :: r) <+ A ++ M :: (B ++ M :: C) ↔
      l <+ A ∧ b <+ B ∧ r <+ C := by
  rw [marked_sublist hl ha, or_iff_right]
  · rw [marked_sublist hm hb, or_iff_right]
    exact absent_mark_not_sublist (M := M) (by simp) (by simp [hb, hc])
  · intro h
    have h' : l ++ M :: (b ++ M :: r) <+ (A ++ B) ++ M :: C := by
      simpa only [List.append_assoc] using h
    rcases (marked_sublist hl (by simp [ha, hb])).mp h' with h' | ⟨_, hr⟩
    · exact absent_mark_not_sublist (M := M) (by simp) (by simp [ha, hb, hc]) h'
    · exact absent_mark_not_sublist (M := M) (by simp) hc hr


private theorem split_first_max {M : ℕ} {w : List ℕ} (hw : M ∈ w) :
    ∃ A B, M ∉ A ∧ w = A ++ M :: B := by
  induction w with
  | nil => simp at hw
  | cons x xs ih =>
    by_cases h : x = M
    · subst x
      exact ⟨[], xs, by simp, rfl⟩
    · obtain ⟨A, B, ha, rfl⟩ := ih ((List.mem_cons.mp hw).resolve_left (Ne.symm h))
      exact ⟨x :: A, B, by simp [ha, Ne.symm h], rfl⟩

private theorem split_double_max {M : ℕ} {w : List ℕ} (hw : w.count M = 2) :
    ∃ A B C, M ∉ A ∧ M ∉ B ∧ M ∉ C ∧ w = A ++ M :: (B ++ M :: C) := by
  obtain ⟨A, T, ha, rfl⟩ := split_first_max (List.count_pos_iff.mp (by omega : 0 < w.count M))
  have ha0 := List.count_eq_zero.mpr ha
  have ht : T.count M = 1 := by
    simp [List.count_append, ha0] at hw
    omega
  obtain ⟨B, C, hb, rfl⟩ := split_first_max (List.count_pos_iff.mp (by omega : 0 < T.count M))
  have hb0 := List.count_eq_zero.mpr hb
  have hc : M ∉ C := List.count_eq_zero.mp (by
    simp [List.count_append, hb0] at ht
    omega)
  exact ⟨A, B, C, ha, hb, hc, rfl⟩

theorem peak_unique {M : ℕ} {L K R L' K' R' : List ℕ}
    (hL : M ∉ L) (hK : M ∉ K) (hL' : M ∉ L') (hK' : M ∉ K')
    (h : L ++ M :: (K ++ M :: R) = L' ++ M :: (K' ++ M :: R')) :
    L = L' ∧ K = K' ∧ R = R' := by
  obtain ⟨hl, htail⟩ := first_split hL hL' h
  exact ⟨hl, first_split hK hK' htail⟩

theorem split_peak {n : ℕ} {w : List ℕ} (hw : w ∈ avoiders231 (n + 1)) :
    ∃ L K R, n + 1 ∉ L ∧ n + 1 ∉ K ∧ n + 1 ∉ R ∧
      w = L ++ (n + 1) :: (K ++ (n + 1) :: R) := by
  have hcount := hw.1.count_eq (n + 1)
  rw [count_doubled, ite_eq_left ⟨by omega, le_rfl⟩] at hcount
  exact split_double_max hcount

/-- Order and occurrence conditions at the two copies of the largest letter. -/
structure PeakConditions (L K R : List ℕ) : Prop where
  before_le : ∀ x ∈ L, ∀ y ∈ K ++ R, x ≤ y
  after_ge : ∀ x ∈ L ++ K, ∀ y ∈ R, x ≤ y
  disjoint : ∀ x ∈ L, x ∉ R
  middle_nodup : K.Nodup

theorem peak_conditions {M : ℕ} {L K R : List ℕ}
    (hL : ∀ x ∈ L, x < M) (hK : ∀ x ∈ K, x < M) (hR : ∀ x ∈ R, x < M)
    (hnest : nestingFree (L ++ M :: (K ++ M :: R)))
    (h231 : ¬ contains231 (L ++ M :: (K ++ M :: R))) :
    PeakConditions L K R := by
  have hl : M ∉ L := fun h => (Nat.lt_irrefl M) (hL M h)
  have hk : M ∉ K := fun h => (Nat.lt_irrefl M) (hK M h)
  have hr : M ∉ R := fun h => (Nat.lt_irrefl M) (hR M h)
  refine ⟨?_, ?_, ?_, List.pairwise_of_forall_sublist ?_⟩
  · intro x hx y hy
    by_contra! hxy
    have hyM := (List.mem_append.mp hy).elim (hK y) (hR y)
    have hsub : [x] ++ M :: [y] <+ L ++ M :: (K ++ M :: R) :=
      (singleton_marked_iff (by simp [Nat.ne_of_gt (hL x hx)])
        (by simp [Nat.ne_of_gt hyM]) hl hk hr).2
        (Or.inl ⟨List.singleton_sublist.2 hx, List.singleton_sublist.2 hy⟩)
    exact h231 ⟨y, x, M, hxy, hL x hx, hsub⟩
  · intro x hx y hy
    by_contra! hxy
    have hxM := (List.mem_append.mp hx).elim (hL x) (hK x)
    have hsub : [x] ++ M :: [y] <+ L ++ M :: (K ++ M :: R) :=
      (singleton_marked_iff (by simp [Nat.ne_of_gt hxM])
        (by simp [Nat.ne_of_gt (hR y hy)]) hl hk hr).2
        (Or.inr ⟨List.singleton_sublist.2 hx, List.singleton_sublist.2 hy⟩)
    exact h231 ⟨y, x, M, hxy, hxM, hsub⟩
  · intro x hx hx'
    have hsub : [x] ++ M :: ([] ++ M :: [x]) <+ L ++ M :: (K ++ M :: R) :=
      (double_marked_iff (by simp [Nat.ne_of_gt (hL x hx)]) (by simp) hl hk hr).2
        ⟨List.singleton_sublist.2 hx, List.nil_sublist _, List.singleton_sublist.2 hx'⟩
    exact hnest x M (Nat.ne_of_lt (hL x hx)) hsub
  · intro x y hs hxy
    subst y
    have hxM := hK x (hs.subset (by simp))
    have hsub : [] ++ M :: ([x, x] ++ M :: []) <+ L ++ M :: (K ++ M :: R) :=
      (double_marked_iff (by simp) (by simp [Nat.ne_of_gt hxM]) hl hk hr).2
        ⟨List.nil_sublist _, hs, List.nil_sublist _⟩
    exact hnest M x (Nat.ne_of_gt hxM) hsub

theorem PeakConditions.middle_mem_either {L K R : List ℕ} (h : PeakConditions L K R)
    (hcount : ∀ x ∈ K, (L ++ K ++ R).count x = 2)
    {x : ℕ} (hx : x ∈ K) : x ∈ L ∨ x ∈ R := by
  have hK := List.nodup_iff_count_le_one.mp h.middle_nodup x
  by_contra! hs
  have hL := List.count_eq_zero.mpr hs.1
  have hR := List.count_eq_zero.mpr hs.2
  have he := hcount x hx
  simp only [List.count_append, hL, hR] at he
  omega

theorem PeakConditions.middle_left_eq {L K R : List ℕ} (h : PeakConditions L K R)
    {x y : ℕ} (hxL : x ∈ L) (hxK : x ∈ K) (hyL : y ∈ L) (hyK : y ∈ K) :
    x = y :=
  Nat.le_antisymm (h.before_le x hxL y (List.mem_append_left _ hyK))
    (h.before_le y hyL x (List.mem_append_left _ hxK))

theorem PeakConditions.middle_right_eq {L K R : List ℕ} (h : PeakConditions L K R)
    {x y : ℕ} (hxR : x ∈ R) (hxK : x ∈ K) (hyR : y ∈ R) (hyK : y ∈ K) :
    x = y :=
  Nat.le_antisymm (h.after_ge x (List.mem_append_right _ hxK) y hyR)
    (h.after_ge y (List.mem_append_right _ hyK) x hxR)

private theorem erase_two_of_omits_mark {M : ℕ} {p A B C : List ℕ} (hp : M ∉ p)
    (h : p <+ A ++ M :: (B ++ M :: C)) : p <+ A ++ B ++ C := by
  have h' : p <+ (A ++ B) ++ M :: C := by
    simpa only [List.append_assoc] using sublist_of_omits_mark hp h
  exact sublist_of_omits_mark hp h'

private theorem small_sublist {M : ℕ} {p w : List ℕ}
    (hw : ∀ x ∈ w, x ≤ M) (h : p <+ w) {x : ℕ} (hx : x ∈ p) : x ≤ M :=
  hw x (h.subset hx)


theorem avoids_around_peak {M : ℕ} {L K R : List ℕ}
    (hL : ∀ x ∈ L, x < M) (hK : ∀ x ∈ K, x < M) (hR : ∀ x ∈ R, x < M)
    (hnest : nestingFree (L ++ K ++ R)) (h231 : ¬ contains231 (L ++ K ++ R))
    (hpeak : PeakConditions L K R) :
    nestingFree (L ++ M :: (K ++ M :: R)) ∧ ¬ contains231 (L ++ M :: (K ++ M :: R)) := by
  have hl : M ∉ L := fun h => (Nat.lt_irrefl M) (hL M h)
  have hk : M ∉ K := fun h => (Nat.lt_irrefl M) (hK M h)
  have hr : M ∉ R := fun h => (Nat.lt_irrefl M) (hR M h)
  have hw : ∀ x ∈ L ++ M :: (K ++ M :: R), x ≤ M := by
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx | rfl | hx
    · exact (hL x hx).le
    · exact le_rfl
    · exact (hK x hx).le
    · exact le_rfl
    · exact (hR x hx).le
  constructor
  · intro a b hab hsub
    by_cases ha : a = M
    · subst a
      have hs : [] ++ M :: ([b, b] ++ M :: []) <+ L ++ M :: (K ++ M :: R) := hsub
      have hbb := ((double_marked_iff (by simp) (by simp [hab]) hl hk hr).1 hs).2.1
      exact hpeak.middle_nodup.forall_sublist hbb rfl
    by_cases hb : b = M
    · subst b
      have hs : [a] ++ M :: ([] ++ M :: [a]) <+ L ++ M :: (K ++ M :: R) := hsub
      obtain ⟨hleft, _, hright⟩ := (double_marked_iff (by simpa using Ne.symm hab)
        (by simp) hl hk hr).1 hs
      exact hpeak.disjoint a (List.singleton_sublist.1 hleft) (List.singleton_sublist.1 hright)
    exact hnest a b hab (erase_two_of_omits_mark (by simp [Ne.symm ha, Ne.symm hb]) hsub)
  · rintro ⟨a, b, c, hab, hbc, hsub⟩
    have hcM := small_sublist hw hsub (show c ∈ [b, c, a] by simp)
    by_cases h : c = M
    · subst c
      have hs : [b] ++ M :: [a] <+ L ++ M :: (K ++ M :: R) := hsub
      rcases (singleton_marked_iff (by simp [Nat.ne_of_gt hbc]) (by simp; omega)
        hl hk hr).1 hs with ⟨hle, hri⟩ | ⟨hle, hri⟩
      · exact (Nat.not_le_of_lt hab) (hpeak.before_le _ (List.singleton_sublist.1 hle)
          _ (List.singleton_sublist.1 hri))
      · exact (Nat.not_le_of_lt hab) (hpeak.after_ge _ (List.singleton_sublist.1 hle)
          _ (List.singleton_sublist.1 hri))
    exact h231 ⟨a, b, c, hab, hbc, erase_two_of_omits_mark (by simp; omega) hsub⟩

end Nonnesting132
