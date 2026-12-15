import Nonnesting132.Pieces

namespace Nonnesting132

open List

theorem doubled_length (n : ℕ) : (doubled n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [doubled_succ, List.length_append, ih]
    rfl

theorem avoider_length {m : ℕ} {w : List ℕ} (hw : w ∈ avoiders231 m) :
    w.length = 2 * m :=
  hw.1.length_eq.trans (doubled_length m)

theorem avoider_zero : avoiders231 0 = {[]} := by
  ext w
  constructor
  · intro h
    exact h.1.eq_nil
  · rintro rfl
    exact ⟨List.Perm.refl _, by simp [nestingFree], by simp [contains231]⟩

theorem avoider_one : avoiders231 1 = {[1, 1]} := by
  ext w
  constructor
  · intro h
    exact (List.perm_pair.mp h.1).elim id id
  · rintro rfl
    refine ⟨List.Perm.refl _, ?_, ?_⟩
    · intro a b hab hs
      have hlen := hs.length_le
      simp at hlen
    · rintro ⟨a, b, c, hab, hbc, hs⟩
      have hlen := hs.length_le
      simp at hlen

theorem Layout.starts_one {m : ℕ} (d : Layout m) (hm : 0 < m) :
    d.word.head? = some 1 ↔ (d.left ++ d.fromLeft).head? = some 1 := by
  cases hL : d.left with
  | nil =>
    have hl := avoider_length d.left_valid
    rw [hL, List.nil_append] at hl
    have hs := d.fromLeft_short
    have hz : d.fromLeft = [] := List.length_eq_zero_iff.mp (by omega)
    simp [Layout.word, hL, hz, show m ≠ 0 from by omega]
  | cons x xs => simp [Layout.word, hL]

theorem Layout.ends_peak {m : ℕ} (d : Layout m) :
    d.word.getLast? = some (m + 1) ↔ d.cut = m := by
  have hel : (d.fromRight ++ d.right).length = 2 * (m - d.cut) := by
    rw [d.right_perm.length_eq, upperDeck, List.length_map, doubled_length]
  have hR : d.right = [] ↔ d.cut = m := by
    rw [← List.length_eq_zero_iff]
    have hsh := d.fromRight_short
    simp only [List.length_append] at hel
    have hk := d.cut_le
    omega
  rw [← hR]
  constructor
  · intro h
    by_contra hr
    have hlast := List.getLast?_eq_some_getLast hr
    unfold Layout.word at h
    simp only [List.getLast?_append, List.getLast?_cons, hlast, Option.getD_some, Option.some_or] at h
    have he := Option.some.inj h
    have hM : m + 1 ∈ d.right := he ▸ List.getLast_mem hr
    have hb := upperDeck_mem d.cut_le (d.right_perm.mem_iff.mp (List.mem_append_right _ hM))
    omega
  · intro h
    simp [Layout.word, h, List.getLast?_cons]

end Nonnesting132
