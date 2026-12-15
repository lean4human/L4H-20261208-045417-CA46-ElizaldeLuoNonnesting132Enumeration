import Nonnesting132.Reassemble
import Nonnesting132.Shift

namespace Nonnesting132

open List

/-- The two complete blocks are obtained by restoring the short boundary
lists to the left and right blocks respectively. -/
structure Layout (m : ℕ) where
  cut : ℕ
  cut_le : cut ≤ m
  left : List ℕ
  fromLeft : List ℕ
  fromRight : List ℕ
  middle : List ℕ
  right : List ℕ
  left_valid : left ++ fromLeft ∈ avoiders231 cut
  right_perm : (fromRight ++ right).Perm (upperDeck cut m)
  right_nesting : nestingFree (fromRight ++ right)
  right_avoids : ¬ contains231 (fromRight ++ right)
  fromLeft_short : fromLeft.length ≤ 1
  fromRight_short : fromRight.length ≤ 1
  middle_perm : middle.Perm (fromLeft ++ fromRight)
  left_boundary : ∀ a ∈ fromLeft, a = cut
  right_boundary : ∀ b ∈ fromRight, b = cut + 1

def Layout.word {m : ℕ} (d : Layout m) : List ℕ :=
  d.left ++ (m + 1) :: (d.middle ++ (m + 1) :: d.right)

theorem Layout.word_valid {m : ℕ} (d : Layout m) :
    d.word ∈ avoiders231 (m + 1) := by
  apply rebuild_avoider (combine_decks d.cut_le d.left_valid.1 d.right_perm)
    d.fromLeft_short d.fromRight_short d.middle_perm
    (order_decks d.cut_le d.left_valid.1 d.right_perm)
  · intro a ha x hx
    rw [d.left_boundary a ha]
    exact (avoider_mem d.left_valid (List.mem_append_left _ hx)).2
  · intro b hb x hx
    rw [d.right_boundary b hb]
    exact Nat.succ_le_of_lt
      (upperDeck_mem d.cut_le (d.right_perm.mem_iff.mp (List.mem_append_right _ hx))).1
  · exact d.left_valid.2.1
  · exact d.right_nesting
  · exact d.left_valid.2.2
  · exact d.right_avoids

theorem Layout.exists_for_word {m : ℕ} {w : List ℕ} (hw : w ∈ avoiders231 (m + 1)) :
    ∃ d : Layout m, d.word = w := by
  obtain ⟨L, K, R, _, _, _, rfl⟩ := split_peak hw
  have h := blocks_of_avoider hw
  dsimp only at h
  let A := L ++ leftMiddle L K
  let B := rightMiddle L K ++ R
  obtain ⟨hcut, ha, hb⟩ := separated_alphabets h.1 h.2.1
  have eA : A ∈ avoiders231 (top A) := ⟨ha, h.2.2.1, h.2.2.2.1⟩
  have hnB := h.2.2.2.2.1
  have haB := h.2.2.2.2.2.1
  have hshL := h.2.2.2.2.2.2.1
  have hshR := h.2.2.2.2.2.2.2.1
  have hmax := h.2.2.2.2.2.2.2.2.1
  have hmin := h.2.2.2.2.2.2.2.2.2
  refine ⟨⟨top A, hcut, L, leftMiddle L K, rightMiddle L K, K, R, eA, hb, hnB, haB, hshL, hshR,
    (middle_partition L K).symm, ?_, ?_⟩, rfl⟩
  · intro a haa
    have haA : a ∈ A := List.mem_append_right _ haa
    have hale := (avoider_mem eA haA).2
    refine Nat.le_antisymm hale ?_
    have htopPos : 1 ≤ top A := (avoider_mem eA haA).1.trans hale
    have ht : top A ∈ A := eA.1.mem_iff.mpr (mem_doubled.mpr ⟨htopPos, le_rfl⟩)
    exact hmax a haa _ ht
  · intro b hbb
    have hbB : b ∈ B := List.mem_append_left _ hbb
    have hbr := upperDeck_mem hcut (hb.mem_iff.mp hbB)
    refine Nat.le_antisymm ?_ (Nat.succ_le_of_lt hbr.1)
    have hmem : top A + 1 ∈ B := hb.mem_iff.mpr (List.mem_map.mpr
      ⟨1, mem_doubled.mpr ⟨le_rfl, by omega⟩, rfl⟩)
    exact hmin b hbb _ hmem


private theorem perm_small_eq {L R : List ℕ} (hp : L.Perm R) (hs : R.length ≤ 1) :
    L = R := by
  cases R with
  | nil => exact hp.eq_nil
  | cons x xs =>
    have hz : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hs; omega)
    subst xs
    exact hp.eq_singleton

private theorem Layout.left_mem {m : ℕ} (d : Layout m) {x : ℕ} (hx : x ∈ d.fromLeft) :
    x ∈ d.left := by
  have hrange := avoider_mem d.left_valid (List.mem_append_right _ hx)
  have hc := d.left_valid.1.count_eq x
  rw [List.count_append, count_doubled, ite_eq_left hrange] at hc
  have hlen := List.count_le_length (a := x) (l := d.fromLeft)
  exact List.count_pos_iff.mp (by have := d.fromLeft_short; omega)

private theorem Layout.right_mem {m : ℕ} (d : Layout m) {x : ℕ} (hx : x ∈ d.fromRight) :
    x ∈ d.right := by
  have hmem := d.right_perm.mem_iff.mp (List.mem_append_left _ hx)
  have hc := d.right_perm.count_eq x
  rw [List.count_append, count_upperDeck _ _ _ d.cut_le,
    ite_eq_left (upperDeck_mem d.cut_le hmem)] at hc
  have hlen := List.count_le_length (a := x) (l := d.fromRight)
  exact List.count_pos_iff.mp (by have := d.fromRight_short; omega)

private theorem Layout.right_not_left {m : ℕ} (d : Layout m) {x : ℕ}
    (hx : x ∈ d.fromRight) : x ∉ d.left := by
  intro hy
  have ht := order_decks d.cut_le d.left_valid.1 d.right_perm
    x (List.mem_append_left _ hy) x (List.mem_append_left _ hx)
  exact (Nat.lt_irrefl _) ht

private theorem Layout.recovers_left {m : ℕ} (d : Layout m) :
    leftMiddle d.left d.middle = d.fromLeft := by
  apply perm_small_eq _ d.fromLeft_short
  have hf := d.middle_perm.filter (fun x => decide (x ∈ d.left))
  have hl : d.fromLeft.filter (fun x => decide (x ∈ d.left)) = d.fromLeft :=
    List.filter_eq_self.2 (fun _ hx => decide_eq_true (d.left_mem hx))
  have hr : d.fromRight.filter (fun x => decide (x ∈ d.left)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [d.right_not_left hx]
  simpa only [leftMiddle, List.filter_append, hl, hr, List.append_nil] using hf

private theorem Layout.recovers_right {m : ℕ} (d : Layout m) :
    rightMiddle d.left d.middle = d.fromRight := by
  apply perm_small_eq _ d.fromRight_short
  have hf := d.middle_perm.filter (fun x => decide (x ∉ d.left))
  have hl : d.fromLeft.filter (fun x => decide (x ∉ d.left)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [d.left_mem hx]
  have hr : d.fromRight.filter (fun x => decide (x ∉ d.left)) = d.fromRight :=
    List.filter_eq_self.2 (fun _ hx => decide_eq_true (d.right_not_left hx))
  simpa only [rightMiddle, List.filter_append, hl, hr, List.nil_append] using hf

private theorem Layout.left_no_peak {m : ℕ} (d : Layout m) : m + 1 ∉ d.left := by
  intro hx
  have h := (avoider_mem d.left_valid (List.mem_append_left _ hx)).2.trans d.cut_le
  omega

private theorem Layout.middle_no_peak {m : ℕ} (d : Layout m) : m + 1 ∉ d.middle := by
  intro hx
  rcases List.mem_append.mp (d.middle_perm.mem_iff.mp hx) with hx | hx
  · exact d.left_no_peak (d.left_mem hx)
  · have h := (upperDeck_mem d.cut_le (d.right_perm.mem_iff.mp (List.mem_append_left _ hx))).2
    omega

theorem Layout.word_injective {m : ℕ} : Function.Injective (@Layout.word m) := by
  intro a b he
  obtain ⟨hL, hK, hR⟩ := peak_unique a.left_no_peak a.middle_no_peak
    b.left_no_peak b.middle_no_peak he
  have hp : a.fromLeft = b.fromLeft := by
    rw [← a.recovers_left, ← b.recovers_left, hL, hK]
  have hq : a.fromRight = b.fromRight := by
    rw [← a.recovers_right, ← b.recovers_right, hL, hK]
  have hcut : a.cut = b.cut := by
    rw [← top_of_deck a.left_valid.1, ← top_of_deck b.left_valid.1, hL, hp]
  cases a
  cases b
  dsimp only at hL hK hR hp hq hcut
  subst_vars
  rfl

noncomputable def layoutEquiv (m : ℕ) : Layout m ≃ {w // w ∈ avoiders231 (m + 1)} :=
  Equiv.ofBijective (fun d => ⟨d.word, d.word_valid⟩) ⟨
    fun _ _ he => Layout.word_injective (congrArg Subtype.val he),
    fun ⟨w, hw⟩ => by
      obtain ⟨d, h⟩ := Layout.exists_for_word hw
      exact ⟨d, Subtype.ext h⟩⟩

end Nonnesting132
