module

public import Heilbronn.Ten.SixBoundary.UpperPairSidePair.Geometry
import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Geometry

/-! The complete initial sign table from the fixed IIRR domain. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperPairSidePair

open Cover SignTrace
open TwoLowerSide (vertices anchorSigns anchorSigns_hold)

def freeSigns : List SFact :=
  [Bracket.fact (0,2,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,1,6) false,
    Bracket.fact (2,3,6) true,
    Bracket.fact (2,1,6) false,
    Bracket.fact (3,1,6) false,
    Bracket.fact (4,5,6) true,
    Bracket.fact (4,1,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (0,2,7) true,
    Bracket.fact (0,3,7) true,
    Bracket.fact (0,1,7) false,
    Bracket.fact (2,3,7) true,
    Bracket.fact (2,1,7) false,
    Bracket.fact (3,1,7) false,
    Bracket.fact (4,5,7) true,
    Bracket.fact (4,1,7) true,
    Bracket.fact (5,1,7) true,
    Bracket.fact (0,2,8) true,
    Bracket.fact (0,3,8) true,
    Bracket.fact (0,1,8) false,
    Bracket.fact (2,3,8) true,
    Bracket.fact (2,1,8) false,
    Bracket.fact (3,1,8) false,
    Bracket.fact (4,5,8) true,
    Bracket.fact (4,1,8) true,
    Bracket.fact (5,1,8) true,
    Bracket.fact (0,2,9) true,
    Bracket.fact (0,3,9) true,
    Bracket.fact (0,1,9) false,
    Bracket.fact (2,3,9) true,
    Bracket.fact (2,1,9) false,
    Bracket.fact (3,1,9) false,
    Bracket.fact (4,5,9) true,
    Bracket.fact (4,1,9) true,
    Bracket.fact (5,1,9) true,
    Bracket.fact (3,4,6) true,
    Bracket.fact (2,4,6) true,
    Bracket.fact (3,4,7) true,
    Bracket.fact (2,4,7) true,
    Bracket.fact (0,4,8) false,
    Bracket.fact (0,5,8) false,
    Bracket.fact (2,4,8) false,
    Bracket.fact (2,5,8) false,
    Bracket.fact (3,4,8) false,
    Bracket.fact (3,5,8) false,
    Bracket.fact (0,4,9) false,
    Bracket.fact (0,5,9) false,
    Bracket.fact (2,4,9) false,
    Bracket.fact (2,5,9) false,
    Bracket.fact (3,4,9) false,
    Bracket.fact (3,5,9) false,
    Bracket.fact (1,6,7) false,
    Bracket.fact (4,8,9) false,
    Bracket.fact (3,8,9) true,
    Bracket.fact (2,8,9) true]

def startingSigns : List SFact := anchorSigns ++ freeSigns

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem startingSigns_hold (p : Placement a h b c e f X) :
    AllHold (SFact.Holds W) startingSigns := by
  intro fact hf
  rcases List.mem_append.mp hf with ha | hf
  · exact anchorSigns_hold p.anchors _ ha
  have hbp := p.bottom_signs 0
  have hbq := p.bottom_signs 1
  have hbr := p.bottom_signs 2
  have hbs := p.bottom_signs 3
  obtain ⟨_,_,hefr,hfhr,hehr,hcfr,_⟩ := SidePairCases.right_signs p.anchors (p.square 2) p.outerR
  obtain ⟨_,_,hefs,hfhs,hehs,hcfs,_⟩ := SidePairCases.right_signs p.anchors (p.square 3) p.rightS
  have hehr : 0 < sarea (1,e) (0,h) (X 2) := by rw [sarea_swap₁₂]; exact neg_pos.mpr hehr
  have hehs : 0 < sarea (1,e) (0,h) (X 3) := by rw [sarea_swap₁₂]; exact neg_pos.mpr hehs
  have hdr := UpperSidePairTop.right_diagonal_signs p.anchors (p.square 2) p.outerR
  have hds := UpperSidePairTop.right_diagonal_signs p.anchors (p.square 3) p.rightS
  have hers : sarea (1,e) (X 2) (X 3) < 0 := by
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr p.innerS.2.2
  have hh : AllHold (SFact.Holds W) freeSigns := by
    simp only [AllHold,freeSigns,List.forall_mem_cons]
    exact ⟨Bracket.fact_intro (0,2,6) true (hbp.1),
      Bracket.fact_intro (0,3,6) true (hbp.2.1),
      Bracket.fact_intro (0,1,6) false (hbp.2.2.1),
      Bracket.fact_intro (2,3,6) true (hbp.2.2.2.1),
      Bracket.fact_intro (2,1,6) false (hbp.2.2.2.2.1),
      Bracket.fact_intro (3,1,6) false (hbp.2.2.2.2.2),
      Bracket.fact_intro (4,5,6) true (p.upperP.2.2.1),
      Bracket.fact_intro (4,1,6) true ((p.upper_in_HCE 0 p.upperP).2.2),
      Bracket.fact_intro (5,1,6) true (p.upperP.2.2.2),
      Bracket.fact_intro (0,2,7) true (hbq.1),
      Bracket.fact_intro (0,3,7) true (hbq.2.1),
      Bracket.fact_intro (0,1,7) false (hbq.2.2.1),
      Bracket.fact_intro (2,3,7) true (hbq.2.2.2.1),
      Bracket.fact_intro (2,1,7) false (hbq.2.2.2.2.1),
      Bracket.fact_intro (3,1,7) false (hbq.2.2.2.2.2),
      Bracket.fact_intro (4,5,7) true (p.upperQ.2.2.1),
      Bracket.fact_intro (4,1,7) true ((p.upper_in_HCE 1 p.upperQ).2.2),
      Bracket.fact_intro (5,1,7) true (p.upperQ.2.2.2),
      Bracket.fact_intro (0,2,8) true (hbr.1),
      Bracket.fact_intro (0,3,8) true (hbr.2.1),
      Bracket.fact_intro (0,1,8) false (hbr.2.2.1),
      Bracket.fact_intro (2,3,8) true (hbr.2.2.2.1),
      Bracket.fact_intro (2,1,8) false (hbr.2.2.2.2.1),
      Bracket.fact_intro (3,1,8) false (hbr.2.2.2.2.2),
      Bracket.fact_intro (4,5,8) true (hefr),
      Bracket.fact_intro (4,1,8) true (hehr),
      Bracket.fact_intro (5,1,8) true (hfhr),
      Bracket.fact_intro (0,2,9) true (hbs.1),
      Bracket.fact_intro (0,3,9) true (hbs.2.1),
      Bracket.fact_intro (0,1,9) false (hbs.2.2.1),
      Bracket.fact_intro (2,3,9) true (hbs.2.2.2.1),
      Bracket.fact_intro (2,1,9) false (hbs.2.2.2.2.1),
      Bracket.fact_intro (3,1,9) false (hbs.2.2.2.2.2),
      Bracket.fact_intro (4,5,9) true (hefs),
      Bracket.fact_intro (4,1,9) true (hehs),
      Bracket.fact_intro (5,1,9) true (hfhs),
      Bracket.fact_intro (3,4,6) true (p.upperP.2.1),
      Bracket.fact_intro (2,4,6) true (p.upper_BE_pos 0 p.upperP),
      Bracket.fact_intro (3,4,7) true (p.upperQ.2.1),
      Bracket.fact_intro (2,4,7) true (p.upper_BE_pos 1 p.upperQ),
      Bracket.fact_intro (0,4,8) false (hdr.1),
      Bracket.fact_intro (0,5,8) false (hdr.2.1),
      Bracket.fact_intro (2,4,8) false (hdr.2.2.1),
      Bracket.fact_intro (2,5,8) false (hdr.2.2.2),
      Bracket.fact_intro (3,4,8) false (p.outerR),
      Bracket.fact_intro (3,5,8) false (hcfr),
      Bracket.fact_intro (0,4,9) false (hds.1),
      Bracket.fact_intro (0,5,9) false (hds.2.1),
      Bracket.fact_intro (2,4,9) false (hds.2.2.1),
      Bracket.fact_intro (2,5,9) false (hds.2.2.2),
      Bracket.fact_intro (3,4,9) false (p.rightS),
      Bracket.fact_intro (3,5,9) false (hcfs),
      Bracket.fact_intro (1,6,7) false (p.upper_order),
      Bracket.fact_intro (4,8,9) false (hers),
      Bracket.fact_intro (3,8,9) true (p.innerS.2.1),
      Bracket.fact_intro (2,8,9) true (p.bottom_pair_sign),List.forall_mem_nil _⟩
  exact hh fact hf

end Heilbronn.Ten.SixBoundary.UpperPairSidePair
