module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.CoarseBox
import Mathlib.Data.List.GetD

/-! Intersecting a fresh coarse box with an earlier completed box. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

open IntervalCertificate
open LowerUpperPairSide (physical)

def intersectBoxes (coarse earlier : Box) : Box := List.ofFn fun i : Fin 14 =>
  (max (coarse.lower i.val) (earlier.lower i.val), min (coarse.upper i.val) (earlier.upper i.val))

theorem intersectBoxes_sound {coarse earlier : Box} {a h b c e f : ℝ} {X : Fin 4 → Point}
    (hc : coarse.Holds (physical a h b c e f X)) (he : earlier.Holds (physical a h b c e f X)) :
    Box.Holds (intersectBoxes coarse earlier) (physical a h b c e f X) := by
  intro i
  by_cases hi : i < 14
  · have hh : i < (intersectBoxes coarse earlier).length := by simpa [intersectBoxes] using hi
    rw [Box.lower,Box.upper,List.getD_eq_getElem _ _ hh]
    have hbox : (intersectBoxes coarse earlier)[i] =
        (max (coarse.lower i) (earlier.lower i), min (coarse.upper i) (earlier.upper i)) := by
      simp only [intersectBoxes,List.getElem_ofFn]
    rw [hbox]
    push_cast
    exact ⟨max_le (hc i).1 (he i).1, le_min (hc i).2 (he i).2⟩
  · have hh : (intersectBoxes coarse earlier).length ≤ i := by
      simpa [intersectBoxes] using Nat.le_of_not_lt hi
    rw [Box.lower,Box.upper,List.getD_eq_default _ _ hh]
    obtain ⟨j,rfl⟩ : ∃ j, i = j+14 := ⟨i-14,by omega⟩
    simp [physical]

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
