module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.Metric
public import Heilbronn.Ten.SevenBoundary.SingleExterior.TopThreeFive
public import Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine
public import Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine
public import Heilbronn.Ten.SevenBoundary.SingleExterior.BottomSideLine
public import Heilbronn.Ten.SevenBoundary.SingleExterior.VerticalSideLine
public import Heilbronn.Ten.SevenBoundary.SingleExterior.ThreeFive

/-! The complete line catalogue for the actual seven-contact octagon. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior

open SameUpperCap (capHull)
open EightBoundary (lineWord)

private theorem complement_word {L W W' : Fin 8 → Bool} (reverse : Bool)
    (h : ∀ i, xor reverse (L i) = W i) (hc : ∀ i, (!(W i)) = W' i) :
    ∀ i, xor (!reverse) (L i) = W' i := by
  intro i
  rw [← hc,← h]
  cases reverse <;> cases L i <;> rfl

theorem excluded {a h b c d e f : ℝ} {G O P : Point}
    (S : Setting a h b c d e f G O P) : False := by
  obtain ⟨start,len,reverse,hfour,hs⟩ := S.line_arc
  fin_cases len
  · exact S.no_one_arc start reverse hs
  · exact Metric.no_two_arc S start reverse hs
  · by_cases htop : start = 5
    · subst start
      exact TopThreeFive.excluded S reverse hs
    · exact ThreeFive.excluded S start htop reverse hs
  · have ho := hfour rfl
    have ht : start = 0 ∨ start = 1 ∨ start = 2 ∨ start = 3 := by
      fin_cases start <;> first | decide | contradiction
    rcases ht with rfl | rfl | rfl | rfl
    · exact VerticalSideLine.excluded S (!reverse) (complement_word reverse hs (by decide +kernel))
    · exact CornerLine.excluded S (!reverse) (complement_word reverse hs (by decide +kernel))
    · exact BottomSideLine.excluded S reverse hs
    · exact OppositeCornerLine.excluded S reverse hs

end Heilbronn.Ten.SevenBoundary.SingleExterior
