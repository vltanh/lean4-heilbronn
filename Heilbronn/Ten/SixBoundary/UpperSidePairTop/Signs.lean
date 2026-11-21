module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Geometry

/-! The complete initial sign table from the fixed IRRT index. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop

open Cover SignTrace
open TwoLowerSide (vertices anchorSigns anchorSigns_hold)

def freeSigns : List SFact :=
  [Bracket.fact (0,2,6) true,
    Bracket.fact (0,3,6) true,
    Bracket.fact (0,1,6) false,
    Bracket.fact (2,3,6) true,
    Bracket.fact (2,1,6) false,
    Bracket.fact (3,1,6) false,
    Bracket.fact (0,2,7) true,
    Bracket.fact (0,3,7) true,
    Bracket.fact (0,1,7) false,
    Bracket.fact (2,3,7) true,
    Bracket.fact (2,1,7) false,
    Bracket.fact (3,1,7) false,
    Bracket.fact (0,2,8) true,
    Bracket.fact (0,3,8) true,
    Bracket.fact (0,1,8) false,
    Bracket.fact (2,3,8) true,
    Bracket.fact (2,1,8) false,
    Bracket.fact (3,1,8) false,
    Bracket.fact (0,2,9) true,
    Bracket.fact (0,3,9) true,
    Bracket.fact (0,1,9) false,
    Bracket.fact (2,3,9) true,
    Bracket.fact (2,1,9) false,
    Bracket.fact (3,1,9) false,
    Bracket.fact (4,5,6) true,
    Bracket.fact (4,1,6) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (4,5,8) true,
    Bracket.fact (4,1,8) true,
    Bracket.fact (5,1,8) true,
    Bracket.fact (4,5,9) true,
    Bracket.fact (4,1,9) true,
    Bracket.fact (5,1,9) true,
    Bracket.fact (4,5,7) false,
    Bracket.fact (4,1,7) false,
    Bracket.fact (5,1,7) true,
    Bracket.fact (0,4,7) true,
    Bracket.fact (0,5,7) false,
    Bracket.fact (2,4,7) true,
    Bracket.fact (2,5,7) false,
    Bracket.fact (3,4,7) true,
    Bracket.fact (3,5,7) false,
    Bracket.fact (3,4,6) true,
    Bracket.fact (2,4,6) true,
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
    Bracket.fact (4,8,9) false,
    Bracket.fact (3,8,9) true,
    Bracket.fact (2,8,9) true,
    Bracket.fact (4,7,8) true,
    Bracket.fact (4,7,9) true]

def startingSigns : List SFact := anchorSigns ++ freeSigns

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X

theorem Placement.noncollinear (p : Placement a h b c e f X)
    (i j k : ℕ) (hi : i < 10) (hj : j < 10) (hk : k < 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Bracket.eval W (i,j,k) ≠ 0 := by
  simp only [Bracket.eval,vertices,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk]
  exact p.area_ne ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ (fun h => hij (congrArg Fin.val h))
    (fun h => hjk (congrArg Fin.val h)) (fun h => hik (congrArg Fin.val h))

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
  obtain ⟨_,_,hceq,hfhq,hhq,hcfq,_⟩ := SidePairCases.top_signs p.anchors (p.square 1) p.topQ
  obtain ⟨_,_,hefr,hfhr,hhr,hcfr,_⟩ := SidePairCases.right_signs p.anchors (p.square 2) p.outerR
  obtain ⟨_,_,hefs,hfhs,hhs,hcfs,_⟩ := SidePairCases.right_signs p.anchors (p.square 3) p.rightS
  have hdiagq := p.top_diagonal_signs
  have hdiagr := right_diagonal_signs p.anchors (p.square 2) p.outerR
  have hdiags := right_diagonal_signs p.anchors (p.square 3) p.rightS
  have hehq : sarea (1,e) (0,h) (X 1) < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hhq
  have hehr : 0 < sarea (1,e) (0,h) (X 2) := by rw [sarea_swap₁₂]; exact neg_pos.mpr hhr
  have hehs : 0 < sarea (1,e) (0,h) (X 3) := by rw [sarea_swap₁₂]; exact neg_pos.mpr hhs
  have hers : sarea (1,e) (X 2) (X 3) < 0 := by
    rw [sarea_swap₁₂]
    exact neg_lt_zero.mpr p.innerS.2.2
  simp only [freeSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Bracket.fact_intro (0,2,6) true (hbp.1),
      Bracket.fact_intro (0,3,6) true (hbp.2.1),
      Bracket.fact_intro (0,1,6) false (hbp.2.2.1),
      Bracket.fact_intro (2,3,6) true (hbp.2.2.2.1),
      Bracket.fact_intro (2,1,6) false (hbp.2.2.2.2.1),
      Bracket.fact_intro (3,1,6) false (hbp.2.2.2.2.2),
      Bracket.fact_intro (0,2,7) true (hbq.1),
      Bracket.fact_intro (0,3,7) true (hbq.2.1),
      Bracket.fact_intro (0,1,7) false (hbq.2.2.1),
      Bracket.fact_intro (2,3,7) true (hbq.2.2.2.1),
      Bracket.fact_intro (2,1,7) false (hbq.2.2.2.2.1),
      Bracket.fact_intro (3,1,7) false (hbq.2.2.2.2.2),
      Bracket.fact_intro (0,2,8) true (hbr.1),
      Bracket.fact_intro (0,3,8) true (hbr.2.1),
      Bracket.fact_intro (0,1,8) false (hbr.2.2.1),
      Bracket.fact_intro (2,3,8) true (hbr.2.2.2.1),
      Bracket.fact_intro (2,1,8) false (hbr.2.2.2.2.1),
      Bracket.fact_intro (3,1,8) false (hbr.2.2.2.2.2),
      Bracket.fact_intro (0,2,9) true (hbs.1),
      Bracket.fact_intro (0,3,9) true (hbs.2.1),
      Bracket.fact_intro (0,1,9) false (hbs.2.2.1),
      Bracket.fact_intro (2,3,9) true (hbs.2.2.2.1),
      Bracket.fact_intro (2,1,9) false (hbs.2.2.2.2.1),
      Bracket.fact_intro (3,1,9) false (hbs.2.2.2.2.2),
      Bracket.fact_intro (4,5,6) true (p.upperP.2.2.1),
      Bracket.fact_intro (4,1,6) true (p.upper_in_HCE.2.2),
      Bracket.fact_intro (5,1,6) true (p.upperP.2.2.2),
      Bracket.fact_intro (4,5,8) true (hefr),
      Bracket.fact_intro (4,1,8) true (hehr),
      Bracket.fact_intro (5,1,8) true (hfhr),
      Bracket.fact_intro (4,5,9) true (hefs),
      Bracket.fact_intro (4,1,9) true (hehs),
      Bracket.fact_intro (5,1,9) true (hfhs),
      Bracket.fact_intro (4,5,7) false (p.topQ),
      Bracket.fact_intro (4,1,7) false (hehq),
      Bracket.fact_intro (5,1,7) true (hfhq),
      Bracket.fact_intro (0,4,7) true (hdiagq.1),
      Bracket.fact_intro (0,5,7) false (hdiagq.2.1),
      Bracket.fact_intro (2,4,7) true (hdiagq.2.2.1),
      Bracket.fact_intro (2,5,7) false (hdiagq.2.2.2),
      Bracket.fact_intro (3,4,7) true (hceq),
      Bracket.fact_intro (3,5,7) false (hcfq),
      Bracket.fact_intro (3,4,6) true (p.upperP.2.1),
      Bracket.fact_intro (2,4,6) true (p.upper_BEP_pos),
      Bracket.fact_intro (0,4,8) false (hdiagr.1),
      Bracket.fact_intro (0,5,8) false (hdiagr.2.1),
      Bracket.fact_intro (2,4,8) false (hdiagr.2.2.1),
      Bracket.fact_intro (2,5,8) false (hdiagr.2.2.2),
      Bracket.fact_intro (3,4,8) false (p.outerR),
      Bracket.fact_intro (3,5,8) false (hcfr),
      Bracket.fact_intro (0,4,9) false (hdiags.1),
      Bracket.fact_intro (0,5,9) false (hdiags.2.1),
      Bracket.fact_intro (2,4,9) false (hdiags.2.2.1),
      Bracket.fact_intro (2,5,9) false (hdiags.2.2.2),
      Bracket.fact_intro (3,4,9) false (p.rightS),
      Bracket.fact_intro (3,5,9) false (hcfs),
      Bracket.fact_intro (4,8,9) false (hers),
      Bracket.fact_intro (3,8,9) true (p.innerS.2.1),
      Bracket.fact_intro (2,8,9) true (p.bottom_pair_sign),
      Bracket.fact_intro (4,7,8) true (p.top_side_sign 2 (by decide) p.outerR),
      Bracket.fact_intro (4,7,9) true (p.top_side_sign 3 (by decide) p.rightS)]

end Heilbronn.Ten.SixBoundary.UpperSidePairTop
