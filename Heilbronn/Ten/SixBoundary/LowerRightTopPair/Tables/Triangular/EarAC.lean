module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage164Coordinates

/-! In the triangular top branch the first lower ear is empty. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular

open Cover SignTrace
open LowerUpperPairSide (pointAt)

theorem acp_pos {a h b c e f : ℝ} {X : Fin 4 → Point} (S : Setting a h b c e f X)
    (ht : sarea (f,1) (X 2) (X 3) < 0) : 0 < sarea (0,a) (c,0) (X 0) := by
  have hn : sarea (0,a) (c,0) (X 0) ≠ 0 := S.domain.nonzero (a := 0) (b := 2) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases hn.lt_or_gt with hp | hp
  · have hgiven : AllHold (SFact.Holds (pointAt a h b c e f X)) Context60.given := by
      simp only [AllHold,Context60.given,List.forall_mem_cons]
      exact ⟨Bracket.fact_intro (0,2,6) false hp,List.forall_mem_nil _⟩
    exact (Stage164Coordinates.excluded S ht hgiven).elim
  · exact hp

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular
