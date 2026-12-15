import Nonnesting132.Blocks

namespace Nonnesting132

open List

theorem perm_after_inserting {M : ℕ} (A B C : List ℕ) :
    (A ++ M :: (B ++ M :: C)).Perm ((A ++ B ++ C) ++ [M, M]) := by
  calc
    _ ~ M :: (A ++ B ++ M :: C) := by
      simpa only [List.append_assoc] using
        (List.perm_middle (a := M) (l₁ := A) (l₂ := B ++ M :: C))
    _ ~ M :: M :: (A ++ B ++ C) := by
      apply List.Perm.cons
      simpa only [List.append_assoc] using
        (List.perm_middle (a := M) (l₁ := A ++ B) (l₂ := C))
    _ ~ _ := List.perm_append_comm (l₁ := [M, M]) (l₂ := A ++ B ++ C)

private theorem drop_peak_perm {m : ℕ} {L K R : List ℕ}
    (hw : L ++ (m + 1) :: (K ++ (m + 1) :: R) ∈ avoiders231 (m + 1)) :
    (L ++ K ++ R).Perm (doubled m) := by
  have h : (L ++ (m + 1) :: (K ++ (m + 1) :: R)).Perm (doubled (m + 1)) := hw.1
  rw [doubled_succ] at h
  exact (List.perm_append_right_iff _).mp ((perm_after_inserting L K R).symm.trans h)

theorem avoider_mem {m : ℕ} {w : List ℕ} (hw : w ∈ avoiders231 m)
    {a : ℕ} (ha : a ∈ w) : 1 ≤ a ∧ a ≤ m :=
  mem_doubled.mp (hw.1.mem_iff.mp ha)

private theorem sublist_left_block {M : ℕ} (L K R : List ℕ) :
    L ++ leftMiddle L K <+ L ++ M :: (K ++ M :: R) :=
  (List.Sublist.refl L).append
    ((List.filter_sublist.trans (List.sublist_append_left _ _)).cons _)

private theorem sublist_right_block {M : ℕ} (L K R : List ℕ) :
    rightMiddle L K ++ R <+ L ++ M :: (K ++ M :: R) :=
  List.sublist_append_of_sublist_right
    ((List.filter_sublist.append (List.sublist_cons_self _ _)).cons _)

theorem sublist_nestingFree {w v : List ℕ} (hs : v <+ w) (hw : nestingFree w) :
    nestingFree v :=
  fun a b hab hsub => hw a b hab (hsub.trans hs)

theorem sublist_avoid231 {w v : List ℕ} (hs : v <+ w) (hw : ¬ contains231 w) :
    ¬ contains231 v := by
  rintro ⟨a, b, c, hab, hbc, hsub⟩
  exact hw ⟨a, b, c, hab, hbc, hsub.trans hs⟩

theorem blocks_of_avoider {m : ℕ} {L K R : List ℕ}
    (hw : L ++ (m + 1) :: (K ++ (m + 1) :: R) ∈ avoiders231 (m + 1)) :
    let A := L ++ leftMiddle L K
    let B := rightMiddle L K ++ R
    (A ++ B).Perm (doubled m) ∧
      (∀ x ∈ A, ∀ y ∈ B, x < y) ∧
      nestingFree A ∧ ¬ contains231 A ∧ nestingFree B ∧ ¬ contains231 B ∧
      (leftMiddle L K).length ≤ 1 ∧ (rightMiddle L K).length ≤ 1 ∧
      (∀ a ∈ leftMiddle L K, ∀ x ∈ A, x ≤ a) ∧
      (∀ a ∈ rightMiddle L K, ∀ x ∈ B, a ≤ x) := by
  dsimp only
  have hold := drop_peak_perm hw
  have hbound : ∀ x ∈ L ++ K ++ R, x ≤ m :=
    fun _ hx => (mem_doubled.mp (hold.mem_iff.mp hx)).2
  have hcount : ∀ a ∈ K, (L ++ K ++ R).count a = 2 := by
    intro a ha
    have h := mem_doubled.mp (hold.mem_iff.mp (List.mem_append_left _ (List.mem_append_right _ ha)))
    rw [hold.count_eq, count_doubled]
    simp [h]
  have hpeak := peak_conditions
    (fun x hx => Nat.lt_succ_of_le (hbound x (List.mem_append_left _ (List.mem_append_left _ hx))))
    (fun x hx => Nat.lt_succ_of_le (hbound x (List.mem_append_left _ (List.mem_append_right _ hx))))
    (fun x hx => Nat.lt_succ_of_le (hbound x (List.mem_append_right _ hx))) hw.2.1 hw.2.2
  have hleft := sublist_left_block (M := m + 1) L K R
  have hright := sublist_right_block (M := m + 1) L K R
  refine ⟨?_, parent_blocks_strict hpeak hcount,
    sublist_nestingFree hleft hw.2.1, sublist_avoid231 hleft hw.2.2,
    sublist_nestingFree hright hw.2.1, sublist_avoid231 hright hw.2.2,
    leftMiddle_length hpeak, rightMiddle_length hpeak hcount,
    fun _ ha => left_boundary_max hpeak ha, fun _ ha => right_boundary_min hpeak hcount ha⟩
  have hp := ((middle_partition L K).append_left L).append_right R
  exact (by simpa only [List.append_assoc] using hp.trans hold)

end Nonnesting132
