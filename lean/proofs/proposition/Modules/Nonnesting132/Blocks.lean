import Nonnesting132.Peak

namespace Nonnesting132

open List

def leftMiddle (L K : List ℕ) : List ℕ := K.filter fun x => x ∈ L

def rightMiddle (L K : List ℕ) : List ℕ := K.filter fun x => x ∉ L

theorem mem_leftMiddle {x : ℕ} {L K : List ℕ} :
    x ∈ leftMiddle L K ↔ x ∈ K ∧ x ∈ L := by
  simp [leftMiddle, List.mem_filter]

theorem mem_rightMiddle {x : ℕ} {L K R : List ℕ} (h : PeakConditions L K R)
    (hcount : ∀ a ∈ K, (L ++ K ++ R).count a = 2) :
    x ∈ rightMiddle L K ↔ x ∈ K ∧ x ∈ R := by
  simp only [rightMiddle, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, hn⟩
    exact ⟨hx, (h.middle_mem_either hcount hx).resolve_left hn⟩
  · rintro ⟨hx, hr⟩
    exact ⟨hx, fun hl => h.disjoint x hl hr⟩

private theorem length_le_one_of_nodup_eq {l : List ℕ} (hn : l.Nodup)
    (he : ∀ a ∈ l, ∀ b ∈ l, a = b) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs =>
      obtain rfl : a = b := he a (by simp) b (by simp)
      simp at hn

theorem leftMiddle_length {L K R : List ℕ} (h : PeakConditions L K R) :
    (leftMiddle L K).length ≤ 1 := by
  apply length_le_one_of_nodup_eq (h.middle_nodup.filter _)
  intro a ha b hb
  obtain ⟨haK, haL⟩ := mem_leftMiddle.mp ha
  obtain ⟨hbK, hbL⟩ := mem_leftMiddle.mp hb
  exact h.middle_left_eq haL haK hbL hbK

theorem rightMiddle_length {L K R : List ℕ} (h : PeakConditions L K R)
    (hcount : ∀ a ∈ K, (L ++ K ++ R).count a = 2) :
    (rightMiddle L K).length ≤ 1 := by
  apply length_le_one_of_nodup_eq (h.middle_nodup.filter _)
  intro a ha b hb
  obtain ⟨haK, haR⟩ := (mem_rightMiddle h hcount).mp ha
  obtain ⟨hbK, hbR⟩ := (mem_rightMiddle h hcount).mp hb
  exact h.middle_right_eq haR haK hbR hbK

theorem middle_partition (L K : List ℕ) :
    (leftMiddle L K ++ rightMiddle L K).Perm K := by
  simpa [leftMiddle, rightMiddle] using
    List.filter_append_perm (fun x => decide (x ∈ L)) K

theorem parent_blocks_strict {L K R : List ℕ} (h : PeakConditions L K R)
    (hcount : ∀ a ∈ K, (L ++ K ++ R).count a = 2) :
    ∀ x ∈ L ++ leftMiddle L K, ∀ y ∈ rightMiddle L K ++ R, x < y := by
  intro x hx y hy
  have hxL : x ∈ L := (List.mem_append.mp hx).elim id (fun h => (mem_leftMiddle.mp h).2)
  have hyR : y ∈ R := (List.mem_append.mp hy).elim (fun h' => ((mem_rightMiddle h hcount).mp h').2) id
  exact Nat.lt_of_le_of_ne (h.before_le x hxL y (List.mem_append_right _ hyR))
    (fun he => h.disjoint x hxL (he.symm ▸ hyR))

theorem left_boundary_max {L K R : List ℕ} (h : PeakConditions L K R)
    {a : ℕ} (ha : a ∈ leftMiddle L K) :
    ∀ x ∈ L ++ leftMiddle L K, x ≤ a := by
  intro x hx
  have hxL := (List.mem_append.mp hx).elim id (fun hm => (mem_leftMiddle.mp hm).2)
  exact h.before_le x hxL a (List.mem_append_left _ (mem_leftMiddle.mp ha).1)

theorem right_boundary_min {L K R : List ℕ} (h : PeakConditions L K R)
    (hcount : ∀ a ∈ K, (L ++ K ++ R).count a = 2)
    {a : ℕ} (ha : a ∈ rightMiddle L K) :
    ∀ x ∈ rightMiddle L K ++ R, a ≤ x := by
  intro x hx
  have hxR := (List.mem_append.mp hx).elim (fun hm => ((mem_rightMiddle h hcount).mp hm).2) id
  exact h.after_ge a (List.mem_append_right _ ((mem_rightMiddle h hcount).mp ha).1) x hxR

end Nonnesting132
