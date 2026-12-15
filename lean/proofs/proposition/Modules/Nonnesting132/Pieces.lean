import Nonnesting132.Layout
import Mathlib.Data.List.Permutation

namespace Nonnesting132

open List

inductive Placement where
  | neither
  | leftOnly
  | rightOnly
  | leftThenRight
  | rightThenLeft
  deriving DecidableEq

def Placement.usesLeft : Placement → Bool
  | .neither | .rightOnly => false
  | .leftOnly | .leftThenRight | .rightThenLeft => true

def Placement.usesRight : Placement → Bool
  | .neither | .leftOnly => false
  | .rightOnly | .leftThenRight | .rightThenLeft => true

def Placement.middle (p : Placement) (k : ℕ) : List ℕ :=
  match p with
  | .neither => []
  | .leftOnly => [k]
  | .rightOnly => [k + 1]
  | .leftThenRight => [k, k + 1]
  | .rightThenLeft => [k + 1, k]

def LeftWord (n : ℕ) (used : Bool) :=
  { w : List ℕ // w ∈ avoiders231 n ∧ (used = true → w.getLast? = some n) }

def RightWord (n : ℕ) (used : Bool) :=
  { w : List ℕ // w ∈ avoiders231 n ∧ (used = true → w.head? = some 1) }

def Pieces (m : ℕ) :=
  Σ k : Fin (m + 1), Σ p : Placement,
      LeftWord k p.usesLeft × RightWord (m - k) p.usesRight

private theorem last_split {w : List ℕ} {a : ℕ} (h : w.getLast? = some a) :
    w.dropLast ++ [a] = w := by
  have hn : w ≠ [] := by rintro rfl; cases h
  have he := List.dropLast_concat_getLast hn
  have hg : w.getLast hn = a := by
    have ht := congrArg List.getLast? he
    simpa [h] using ht
  rw [hg] at he
  exact he

private theorem first_part {w : List ℕ} {a : ℕ} (h : w.head? = some a) :
    a :: w.tail = w := by
  cases w with
  | nil => cases h
  | cons b bs =>
    obtain rfl : b = a := by simpa using h
    rfl

def leftBorrow (k : ℕ) (used : Bool) : List ℕ := if used then [k] else []
def rightBorrow (k : ℕ) (used : Bool) : List ℕ := if used then [k + 1] else []
def leftRemain (used : Bool) (w : List ℕ) := if used then w.dropLast else w
def rightRemain (k : ℕ) (used : Bool) (w : List ℕ) :=
  raise k (if used then w.tail else w)

theorem restore_left {k : ℕ} {u : Bool} (w : LeftWord k u) :
    leftRemain u w.val ++ leftBorrow k u = w.val := by
  rcases w with ⟨w, _, hb⟩
  cases u
  · simp [leftRemain, leftBorrow]
  · exact last_split (hb rfl)

theorem restore_right {k n : ℕ} {u : Bool} (w : RightWord n u) :
    rightBorrow k u ++ rightRemain k u w.val = raise k w.val := by
  rcases w with ⟨w, _, hb⟩
  cases u
  · rfl
  · have he := congrArg (raise k) (first_part (hb rfl))
    exact he

theorem LeftWord.avoid {k : ℕ} {u : Bool} (w : LeftWord k u) :
    w.val ∈ avoiders231 k := w.property.1

theorem RightWord.avoid {k : ℕ} {u : Bool} (w : RightWord k u) :
    w.val ∈ avoiders231 k := w.property.1

def assembleLayout {m : ℕ} : Pieces m → Layout m
  | ⟨k, p, A, B⟩ => {
    cut := k
    cut_le := Nat.lt_succ_iff.mp k.isLt
    left := leftRemain p.usesLeft A.val
    fromLeft := leftBorrow k p.usesLeft
    fromRight := rightBorrow k p.usesRight
    middle := p.middle k
    right := rightRemain k p.usesRight B.val
    left_valid := by rw [restore_left A]; exact A.avoid
    right_perm := by
      rw [restore_right B]
      exact B.avoid.1.map _
    right_nesting := by
      rw [restore_right B]
      exact (raise_avoids B.avoid.2.1 B.avoid.2.2).1
    right_avoids := by
      rw [restore_right B]
      exact (raise_avoids B.avoid.2.1 B.avoid.2.2).2
    fromLeft_short := by cases p <;> simp [leftBorrow, Placement.usesLeft]
    fromRight_short := by cases p <;> simp [rightBorrow, Placement.usesRight]
    middle_perm := by
      cases p
      · exact List.Perm.refl _
      · exact List.Perm.refl _
      · exact List.Perm.refl _
      · exact List.Perm.refl _
      · exact List.Perm.swap _ _ _
    left_boundary := by
      simp only [leftBorrow]
      split <;> simp
    right_boundary := by
      simp only [rightBorrow]
      split <;> simp
  }


private theorem empty_or_boundary {L : List ℕ} {a : ℕ} (hl : L.length ≤ 1)
    (ha : ∀ x ∈ L, x = a) :
    L = [] ∨ L = [a] := by
  cases L with
  | nil => exact Or.inl rfl
  | cons x xs =>
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    have he := ha x (by simp)
    exact Or.inr (by simp [hxs, he])

private theorem layout_placement {m : ℕ} (d : Layout m) :
    ∃ p : Placement,
      leftBorrow d.cut p.usesLeft = d.fromLeft ∧
      rightBorrow d.cut p.usesRight = d.fromRight ∧ p.middle d.cut = d.middle := by
  have hp := d.middle_perm
  rcases empty_or_boundary d.fromLeft_short d.left_boundary with hL | hL <;>
    rcases empty_or_boundary d.fromRight_short d.right_boundary with hR | hR
  · rw [hL, hR] at hp
    exact ⟨.neither, hL.symm, hR.symm, hp.eq_nil.symm⟩
  · rw [hL, hR] at hp
    exact ⟨.rightOnly, hL.symm, hR.symm, hp.eq_singleton.symm⟩
  · rw [hL, hR] at hp
    exact ⟨.leftOnly, hL.symm, hR.symm, hp.eq_singleton.symm⟩
  · rw [hL, hR] at hp
    rcases List.perm_pair.mp hp with h | h
    · exact ⟨.leftThenRight, hL.symm, hR.symm, h.symm⟩
    · exact ⟨.rightThenLeft, hL.symm, hR.symm, h.symm⟩

private theorem placement_injective {k : ℕ} {p q : Placement}
    (hL : leftBorrow k p.usesLeft = leftBorrow k q.usesLeft)
    (hR : rightBorrow k p.usesRight = rightBorrow k q.usesRight)
    (hM : p.middle k = q.middle k) :
    p = q := by
  cases p <;> cases q <;>
    simp_all [leftBorrow, rightBorrow, Placement.usesLeft, Placement.usesRight, Placement.middle]

theorem assemble_injective {m : ℕ} : Function.Injective (@assembleLayout m) := by
  rintro ⟨k, p, A, B⟩ ⟨k', p', A', B'⟩ h
  have hk : k = k' := Fin.ext (congrArg Layout.cut h)
  subst k'
  have hp : p = p' := placement_injective (congrArg Layout.fromLeft h)
    (congrArg Layout.fromRight h) (congrArg Layout.middle h)
  subst p'
  have hA : A = A' := Subtype.ext (by
    rw [← restore_left A, ← restore_left A']
    exact congrArg (fun d : Layout m => d.left ++ d.fromLeft) h)
  have hB : B = B' := Subtype.ext (by
    rw [← lower_raise k B.val, ← lower_raise k B'.val, ← restore_right B, ← restore_right B']
    exact congrArg (fun d : Layout m => lower k (d.fromRight ++ d.right)) h)
  subst A' B'
  rfl

theorem assemble_surjective {m : ℕ} : Function.Surjective (@assembleLayout m) := by
  intro d
  obtain ⟨p, hL, hR, hM⟩ := layout_placement d
  let k : Fin (m + 1) := ⟨d.cut, Nat.lt_succ_of_le d.cut_le⟩
  let B₀ := d.fromRight ++ d.right
  have hge : ∀ x ∈ B₀, d.cut ≤ x :=
    fun _ hx => (upperDeck_mem d.cut_le (d.right_perm.mem_iff.mp hx)).1.le
  let A : LeftWord k p.usesLeft := ⟨d.left ++ d.fromLeft, d.left_valid, by
    intro h
    rw [h, leftBorrow] at hL
    rw [← hL]
    simp [k]⟩
  let B : RightWord (m - k) p.usesRight :=
    ⟨lower k B₀, lower_avoider d.cut_le d.right_perm d.right_nesting d.right_avoids, by
      intro h
      rw [h, rightBorrow] at hR
      dsimp [B₀, k]
      rw [← hR]
      simp [lower]⟩
  let c : Pieces m := ⟨k, p, A, B⟩
  let e := assembleLayout c
  have heL : e.left = d.left := by
    have he : e.left ++ e.fromLeft = d.left ++ d.fromLeft := restore_left A
    change e.left ++ leftBorrow d.cut p.usesLeft = _ at he
    rw [hL] at he
    exact (List.append_left_inj d.fromLeft).mp he
  have heR : e.right = d.right := by
    have he : e.fromRight ++ e.right = raise k B.val := restore_right B
    change rightBorrow d.cut p.usesRight ++ e.right = raise d.cut (lower d.cut B₀) at he
    rw [hR, raise_lower hge] at he
    exact (List.append_right_inj d.fromRight).mp he
  have heM : e.middle = d.middle := hM
  exact ⟨c, Layout.word_injective (by unfold Layout.word; rw [heL, heR, heM])⟩

noncomputable def piecesEquiv (m : ℕ) : Pieces m ≃ Layout m :=
  Equiv.ofBijective assembleLayout ⟨assemble_injective, assemble_surjective⟩

end Nonnesting132
