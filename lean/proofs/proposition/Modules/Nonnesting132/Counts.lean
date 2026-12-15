import Nonnesting132.Boundary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite

namespace Nonnesting132

open List
open scoped BigOperators

def Words (n : ℕ) (start finish : Bool) :=
  { w : List ℕ // w ∈ avoiders231 n ∧
    (start = true → w.head? = some 1) ∧ (finish = true → w.getLast? = some n) }

def Cuts (m : ℕ) (finish : Bool) := { k : Fin (m + 1) // finish = true → k.val = m }


def RequestedPieces (m : ℕ) (start finish : Bool) :=
  Σ c : Cuts m finish, Σ p : Placement,
    Words c.val start p.usesLeft × RightWord (m - c.val) p.usesRight

private def requestedToPieces {m : ℕ} {start finish : Bool} :
    RequestedPieces m start finish → Pieces m
  | ⟨c, p, A, B⟩ => ⟨c.val, p, ⟨A.val, A.property.1, A.property.2.2⟩, B⟩

private theorem requestedToPieces_injective {m : ℕ} {start finish : Bool} :
    Function.Injective (@requestedToPieces m start finish) := by
  rintro ⟨c, p, A, B⟩ ⟨c', p', A', B'⟩ h
  have hc : c = c' := Subtype.ext (congrArg Sigma.fst h)
  subst c'
  have hsecond : (Sigma.mk p ((⟨A.val, A.property.1, A.property.2.2⟩ : LeftWord c.val p.usesLeft), B) :
      Σ p : Placement, LeftWord c.val p.usesLeft × RightWord (m - c.val) p.usesRight) =
      Sigma.mk p' (⟨A'.val, A'.property.1, A'.property.2.2⟩, B') := by
    exact eq_of_heq ((Sigma.mk.inj_iff.mp h).2)
  have hp : p = p' := congrArg Sigma.fst hsecond
  subst p'
  have hpair := eq_of_heq ((Sigma.mk.inj_iff.mp hsecond).2)
  have hA : A = A' := Subtype.ext (congrArg (fun x => x.1.val) hpair)
  have hB : B = B' := congrArg Prod.snd hpair
  subst A' B'
  rfl

private theorem assemble_starts {m : ℕ} (hm : 0 < m) (c : Pieces m) :
    (assembleLayout c).word.head? = some 1 ↔ c.2.2.1.val.head? = some 1 := by
  obtain ⟨k, q, A, B⟩ := c
  rw [Layout.starts_one _ hm]
  change (leftRemain q.usesLeft A.val ++ leftBorrow k q.usesLeft).head? = _ ↔ _
  rw [restore_left A]

noncomputable def requestedEquiv (m : ℕ) (hm : 0 < m) (start finish : Bool) :
    RequestedPieces m start finish ≃ Words (m + 1) start finish := by
  let assemble : Pieces m ≃ {w // w ∈ avoiders231 (m + 1)} :=
    (piecesEquiv m).trans (layoutEquiv m)
  let f : RequestedPieces m start finish → Words (m + 1) start finish := fun c =>
    ⟨(assemble (requestedToPieces c)).val, (assemble (requestedToPieces c)).property,
      fun h => (assemble_starts hm (requestedToPieces c)).mpr (c.2.2.1.property.2.1 h),
      fun h => (Layout.ends_peak (assembleLayout (requestedToPieces c))).mpr (c.1.property h)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro c c' he
    apply requestedToPieces_injective
    apply assemble.injective
    exact Subtype.ext (congrArg (fun w : Words (m + 1) start finish => w.val) he)
  · intro w
    obtain ⟨⟨k, p, A, B⟩, hpre⟩ := assemble.surjective ⟨w.val, w.property.1⟩
    have hword : (assembleLayout (⟨k, p, A, B⟩ : Pieces m)).word = w.val :=
      congrArg Subtype.val hpre
    have hA : start = true → A.val.head? = some 1 := by
      intro h
      apply (assemble_starts hm (⟨k, p, A, B⟩ : Pieces m)).mp
      rw [hword]
      exact w.property.2.1 h
    have hcut : finish = true → k.val = m := by
      intro h
      apply (Layout.ends_peak (assembleLayout (⟨k, p, A, B⟩ : Pieces m))).mp
      rw [hword]
      exact w.property.2.2 h
    refine ⟨⟨⟨k, hcut⟩, p, ⟨A.val, A.avoid, hA, A.property.2⟩, B⟩, ?_⟩
    exact Subtype.ext hword

theorem avoiders_finite (n : ℕ) : (avoiders231 n).Finite := by
  apply Set.Finite.subset ((doubled n).permutations.toFinset.finite_toSet)
  intro w hw
  simpa using List.mem_permutations.mpr hw.1

noncomputable instance avoidersFintype (n : ℕ) : Fintype (avoiders231 n) :=
  (avoiders_finite n).fintype

noncomputable instance wordsFintype (n : ℕ) (start finish : Bool) : Fintype (Words n start finish) :=
  Fintype.ofInjective (fun w : Words n start finish => (⟨w.val, w.property.1⟩ : avoiders231 n))
    (fun _ _ h => Subtype.ext (congrArg (fun w : avoiders231 n => w.val) h))

noncomputable instance rightFintype (n : ℕ) (u : Bool) : Fintype (RightWord n u) :=
  Fintype.ofInjective (fun w : RightWord n u => (⟨w.val, w.avoid⟩ : avoiders231 n))
    (fun _ _ h => Subtype.ext (congrArg (fun w : avoiders231 n => w.val) h))


instance : Fintype Placement where
  elems := {.neither, .leftOnly, .rightOnly, .leftThenRight, .rightThenLeft}
  complete p := by cases p <;> simp

private theorem placement_sum (f : Placement → ℕ) :
    ∑ p, f p = f .neither + f .leftOnly + f .rightOnly +
      f .leftThenRight + f .rightThenLeft := by
  change ∑ p ∈ ({.neither, .leftOnly, .rightOnly, .leftThenRight, .rightThenLeft} : Finset Placement), f p = _
  simp only [Finset.sum_insert (by decide : Placement.neither ∉
    ({.leftOnly, .rightOnly, .leftThenRight, .rightThenLeft} : Finset Placement)),
    Finset.sum_insert (by decide : Placement.leftOnly ∉
      ({.rightOnly, .leftThenRight, .rightThenLeft} : Finset Placement)),
    Finset.sum_insert (by decide : Placement.rightOnly ∉
      ({.leftThenRight, .rightThenLeft} : Finset Placement)),
    Finset.sum_insert (by decide : Placement.leftThenRight ∉
      ({.rightThenLeft} : Finset Placement)), Finset.sum_singleton]
  omega

noncomputable instance cutsFintype (m : ℕ) (b : Bool) : Fintype (Cuts m b) :=
  Fintype.ofInjective (fun x : Cuts m b => x.val) Subtype.val_injective

private def allCuts (m : ℕ) : Cuts m false ≃ Fin (m + 1) where
  toFun := Subtype.val
  invFun j := ⟨j, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance lastCut (m : ℕ) : Unique (Cuts m true) where
  default := ⟨Fin.last m, fun _ => rfl⟩
  uniq j := Subtype.ext (Fin.ext (j.property rfl))

noncomputable def count (n : ℕ) (start finish : Bool) : ℕ :=
  Nat.card (Words n start finish)

theorem count_zero (start finish : Bool) :
    count 0 start finish = if start || finish then 0 else 1 := by
  cases start <;> cases finish
  · let e : Words 0 false false ≃ Unit := {
      toFun := fun _ => ()
      invFun := fun _ => ⟨[], by simp [avoider_zero], by simp, by simp⟩
      left_inv := fun w => Subtype.ext (by simpa [avoider_zero] using w.property.1)
      right_inv := fun _ => rfl
    }
    simpa [count] using Nat.card_congr e
  · have : IsEmpty (Words 0 false true) := ⟨fun w => by
      have h : w.val = [] := by simpa [avoider_zero] using w.property.1
      have ht := w.property.2.2 rfl
      simp [h] at ht⟩
    simp [count, Nat.card_eq_fintype_card]
  · have : IsEmpty (Words 0 true false) := ⟨fun w => by
      have h : w.val = [] := by simpa [avoider_zero] using w.property.1
      have ht := w.property.2.1 rfl
      simp [h] at ht⟩
    simp [count, Nat.card_eq_fintype_card]
  · have : IsEmpty (Words 0 true true) := ⟨fun w => by
      have h : w.val = [] := by simpa [avoider_zero] using w.property.1
      have ht := w.property.2.1 rfl
      simp [h] at ht⟩
    simp [count, Nat.card_eq_fintype_card]

theorem count_one (start finish : Bool) : count 1 start finish = 1 := by
  let e : Words 1 start finish ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨[1, 1], by simp [avoider_one], by simp, by simp⟩
    left_inv := fun w => (Subtype.ext (by simpa [avoider_one] using w.property.1)).symm
    right_inv := fun _ => rfl
  }
  simpa [count] using Nat.card_congr e

private theorem right_card (n : ℕ) (u : Bool) : Nat.card (RightWord n u) = count n u false :=
  Nat.card_congr {
    toFun := fun w => ⟨w.val, w.avoid, w.property.2, by simp⟩
    invFun := fun w => ⟨w.val, w.property.1, w.property.2.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

private theorem count_succ_sum (m : ℕ) (hm : 0 < m) (b e : Bool) :
    count (m + 1) b e =
      ∑ c : Cuts m e, ∑ p : Placement,
        count c.val b p.usesLeft * count (m - c.val) p.usesRight false := by
  rw [count, ← Nat.card_congr (requestedEquiv m hm b e)]
  unfold RequestedPieces
  rw [Nat.card_sigma]
  simp only [Nat.card_sigma, Nat.card_prod, right_card, count]

theorem count_unrestricted_end (m : ℕ) (hm : 0 < m) (b : Bool) :
    count (m + 1) b false =
      ∑ j ∈ Finset.range (m + 1),
        (count j b false * count (m - j) false false +
         count j b true * count (m - j) false false +
         count j b false * count (m - j) true false +
         2 * count j b true * count (m - j) true false) := by
  rw [count_succ_sum m hm]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (allCuts m)
  intro c
  rw [placement_sum]
  change _ =
    count c.val b false * count (m - c.val) false false +
    count c.val b true * count (m - c.val) false false +
    count c.val b false * count (m - c.val) true false +
    2 * count c.val b true * count (m - c.val) true false
  simp only [Placement.usesLeft, Placement.usesRight, Nat.two_mul, Nat.add_mul]
  omega

theorem count_required_end (m : ℕ) (hm : 0 < m) (b : Bool) :
    count (m + 1) b true = count m b false + count m b true := by
  rw [count_succ_sum m hm, Fintype.sum_unique, placement_sum]
  have hlast : ((default : Cuts m true).val : ℕ) = m :=
    (default : Cuts m true).property rfl
  simp [Placement.usesLeft, Placement.usesRight, hlast, count_zero]

end Nonnesting132
