module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.Box
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.InitialGeometry
public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! Initial signs from the two-lower fan and the three upper-label orders. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint left_through_lower top_side_signed)
open Nine.SixBoundary (transpose sarea_transpose)
open ThreeLowerSide (right_edges right_through_y)
open Pentagon (atLabels ray_trans lower_upper_signs)
open SidePairOppositeCentral (anchorSigns lower_extra_signs rightSigns leftSigns)
open ThreeLowerTwoTop (TopEdges top_edges top_through_y)

def lowerSigns : List SFact :=
  [Bracket.fact (0,1,2) false,
   Bracket.fact (0,1,3) false,
   Bracket.fact (0,1,4) false,
   Bracket.fact (0,2,3) true,
   Bracket.fact (0,2,4) true,
   Bracket.fact (0,3,4) true,
   Bracket.fact (1,2,3) true,
   Bracket.fact (1,2,4) true,
   Bracket.fact (1,3,4) true,
   Bracket.fact (2,3,4) true,
   Bracket.fact (0,5,6) true,
   Bracket.fact (1,5,6) false,
   Bracket.fact (0,7,8) true,
   Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) true,
   Bracket.fact (0,1,5) false,
   Bracket.fact (0,2,5) true,
   Bracket.fact (1,2,5) false,
   Bracket.fact (1,4,5) false,
   Bracket.fact (2,3,5) true,
   Bracket.fact (3,4,5) true,
   Bracket.fact (1,3,5) false,
   Bracket.fact (2,4,5) true,
   Bracket.fact (0,1,6) false,
   Bracket.fact (0,2,6) true,
   Bracket.fact (1,2,6) false,
   Bracket.fact (1,4,6) false,
   Bracket.fact (2,3,6) true,
   Bracket.fact (3,4,6) true,
   Bracket.fact (1,3,6) false,
   Bracket.fact (2,4,6) true]

def sharedUpperSigns (j : ℕ) : List SFact :=
  [Bracket.fact (0,1,j) false,
   Bracket.fact (0,2,j) true,
   Bracket.fact (1,5,j) true,
   Bracket.fact (2,5,j) false,
   Bracket.fact (1,6,j) true,
   Bracket.fact (2,6,j) false]

def regionalSigns (j : ℕ) : Cell → List SFact
  | .lower => []
  | .central =>
    [Bracket.fact (1,2,j) true,
   Bracket.fact (1,4,j) false,
   Bracket.fact (2,3,j) true,
   Bracket.fact (3,4,j) true]
  | .right =>
    [Bracket.fact (1,2,j) true,
   Bracket.fact (1,4,j) false,
   Bracket.fact (2,3,j) false,
   Bracket.fact (3,4,j) true,
   Bracket.fact (0,3,j) false,
   Bracket.fact (0,4,j) false,
   Bracket.fact (1,3,j) false,
   Bracket.fact (2,4,j) false,
   Bracket.fact (4,5,j) true,
   Bracket.fact (3,5,j) true,
   Bracket.fact (4,6,j) true,
   Bracket.fact (3,6,j) true]
  | .top =>
    [Bracket.fact (1,2,j) true,
   Bracket.fact (1,4,j) false,
   Bracket.fact (2,3,j) true,
   Bracket.fact (3,4,j) false,
   Bracket.fact (0,3,j) true,
   Bracket.fact (0,4,j) false,
   Bracket.fact (1,3,j) true,
   Bracket.fact (2,4,j) false,
   Bracket.fact (4,5,j) true,
   Bracket.fact (3,5,j) false,
   Bracket.fact (4,6,j) true,
   Bracket.fact (3,6,j) false]
  | .left =>
    [Bracket.fact (1,2,j) true,
   Bracket.fact (1,4,j) true,
   Bracket.fact (2,3,j) true,
   Bracket.fact (3,4,j) true,
   Bracket.fact (0,3,j) true,
   Bracket.fact (0,4,j) true,
   Bracket.fact (1,3,j) true,
   Bracket.fact (2,4,j) true,
   Bracket.fact (4,5,j) false,
   Bracket.fact (3,5,j) false,
   Bracket.fact (4,6,j) false,
   Bracket.fact (3,6,j) false]

def upperSigns (m : Fin 6) (i : Fin 3) : List SFact :=
  sharedUpperSigns (7+i.val) ++ regionalSigns (7+i.val) (upperCell m i)

def sideTopSign (m : Fin 6) : SFact :=
  if isRight m then Bracket.fact (3,7+(sideIndex m).val,7+(topIndex m).val) false
  else Bracket.fact (4,7+(topIndex m).val,7+(sideIndex m).val) false

def initial (m : Fin 6) : List SFact :=
  lowerSigns ++ upperSigns m 0 ++ upperSigns m 1 ++ upperSigns m 2 ++ [sideTopSign m]

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 6}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "H" => ((0,h) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.lower_signs (S : Core h c d f Y Z P Q R m) :
    AllHold (SFact.Holds V) lowerSigns := by
  have a := anchorSigns S.anchors
  have hHYZ : sarea H Y Z < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact S.fan.2.2
  obtain ⟨YHC,YHF,YCD,YDF,YHD,YCF⟩ := lower_extra_signs S.anchors S.lowerY
  obtain ⟨ZHC,ZHF,ZCD,ZDF,ZHD,ZCF⟩ := lower_extra_signs S.anchors S.lowerZ
  have legsY := S.toLowerFrame.corner_legs 0
  have legsZ := S.toLowerFrame.corner_legs 1
  intro t ht
  simp only [lowerSigns,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bracket.fact_intro _ _ a.ohc
  · exact Bracket.fact_intro _ _ a.ohd
  · exact Bracket.fact_intro _ _ a.ohf
  · exact Bracket.fact_intro _ _ a.ocd
  · exact Bracket.fact_intro _ _ a.ocf
  · exact Bracket.fact_intro _ _ a.odf
  · exact Bracket.fact_intro _ _ a.hcd
  · exact Bracket.fact_intro _ _ a.hcf
  · exact Bracket.fact_intro _ _ a.hdf
  · exact Bracket.fact_intro _ _ a.cdf
  · exact Bracket.fact_intro _ _ S.fan.2.1
  · exact Bracket.fact_intro _ _ hHYZ
  · exact Bracket.fact_intro _ _ S.rayPQ
  · exact Bracket.fact_intro _ _ S.rayPR
  · exact Bracket.fact_intro _ _ S.rayQR
  · exact Bracket.fact_intro _ _ legsY.1
  · exact Bracket.fact_intro _ _ legsY.2
  · exact Bracket.fact_intro _ _ YHC
  · exact Bracket.fact_intro _ _ YHF
  · exact Bracket.fact_intro _ _ YCD
  · exact Bracket.fact_intro _ _ YDF
  · exact Bracket.fact_intro _ _ YHD
  · exact Bracket.fact_intro _ _ YCF
  · exact Bracket.fact_intro _ _ legsZ.1
  · exact Bracket.fact_intro _ _ legsZ.2
  · exact Bracket.fact_intro _ _ ZHC
  · exact Bracket.fact_intro _ _ ZHF
  · exact Bracket.fact_intro _ _ ZCD
  · exact Bracket.fact_intro _ _ ZDF
  · exact Bracket.fact_intro _ _ ZHD
  · exact Bracket.fact_intro _ _ ZCF

theorem Core.upper_signs (S : Core h c d f Y Z P Q R m) (i : Fin 3) :
    AllHold (SFact.Holds V) (upperSigns m i) := by
  let T := (![P,Q,R] : Fin 3 → Point) i
  let j := 7+i.val
  have eT : V (7+i.val) = T := by fin_cases i <;> rfl
  have ts := S.upper_square i
  have hlegs : sarea (0,0) H T < 0 ∧ 0 < sarea (0,0) (c,0) T := by
    fin_cases i
    exacts [S.toLowerFrame.corner_legs 2,S.toLowerFrame.corner_legs 3,S.toLowerFrame.corner_legs 4]
  have shared (hhc : 0 < sarea H (c,0) T) : AllHold (SFact.Holds V) (sharedUpperSigns j) := by
    have crossY := lower_upper_signs S.anchors S.lowerY ts hhc
    have crossZ := lower_upper_signs S.anchors S.lowerZ ts hhc
    intro t ht
    simp only [sharedUpperSigns,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval,j]; rw [eT]; exact hlegs.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval,j]; rw [eT]; exact hlegs.2)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval,j]; rw [eT]; exact crossY.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval,j]; rw [eT]; exact crossY.2)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval,j]; rw [eT]; exact crossZ.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval,j]; rw [eT]; exact crossZ.2)

  have hi := S.cell i
  cases hcell : upperCell m i
  · exact (upperCell_ne_lower m i hcell).elim
  · rw [hcell] at hi
    have hHF : sarea H F T < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact hi.2.2.2
    rw [upperSigns,hcell]
    refine (shared hi.1).append ?_
    intro t ht
    simp only [regionalSigns,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact hi.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact hHF)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact hi.2.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact hi.2.2.1)
  · rw [hcell] at hi
    have e := rightSigns S.anchors ts hi
    have e' := right_edges S.anchors ts hi
    have crossY := right_through_y S.anchors S.lowerY ts e'
    have crossZ := right_through_y S.anchors S.lowerZ ts e'
    rw [upperSigns,hcell]
    refine (shared e.hc).append ?_
    intro t ht
    simp only [regionalSigns,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.hc)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.hf)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.cd)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.df)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.od)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.of_)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.hd)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.cf)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossY.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossY.2)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossZ.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossZ.2)
  · rw [hcell] at hi
    have e := top_edges S.anchors ts hi
    have hHF : sarea H F T < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact e.fh
    have crossY := top_through_y S.anchors S.lowerY ts e
    have crossZ := top_through_y S.anchors S.lowerZ ts e
    rw [upperSigns,hcell]
    refine (shared e.hc).append ?_
    intro t ht
    simp only [regionalSigns,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.hc)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact hHF)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.cd)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.df)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.od)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.of_line)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.hd)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.cf)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossY.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossY.2)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossZ.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossZ.2)
  · rw [hcell] at hi
    have e := leftSigns S.anchors ts hi
    have crossY := left_through_lower S.anchors S.lowerY ts hi
    have crossZ := left_through_lower S.anchors S.lowerZ ts hi
    rw [upperSigns,hcell]
    refine (shared e.hc).append ?_
    intro t ht
    simp only [regionalSigns,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.hc)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.hf)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.cd)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.df)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.od)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.of_)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.hd)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact e.cf)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossY.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossY.2)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossZ.1)
    · exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [eT]; exact crossZ.2)

theorem Core.side_top_sign (S : Core h c d f Y Z P Q R m) : SFact.Holds V (sideTopSign m) := by
  let X : Fin 5 → Point := ![Y,Z,P,Q,R]
  let i : Fin 5 := ⟨2+(sideIndex m).val,by omega⟩
  let j : Fin 5 := ⟨2+(topIndex m).val,by omega⟩
  have ei : V (7+(sideIndex m).val) = X i := by fin_cases m <;> rfl
  have ej : V (7+(topIndex m).val) = X j := by fin_cases m <;> rfl
  have hi : InCell h c d f (X i) (sideCell (isRight m)) := by
    have eq : X i = (![P,Q,R] : Fin 3 → Point) (sideIndex m) := by fin_cases m <;> rfl
    rw [eq]
    exact S.side_mem
  have hj : InCell h c d f (X j) .top := by
    have eq : X j = (![P,Q,R] : Fin 3 → Point) (topIndex m) := by fin_cases m <;> rfl
    rw [eq]
    exact S.top_mem
  cases hm : isRight m
  · rw [hm] at hi
    have hMin : 93/2000 ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
      rw [minTriangleArea_transpose]
      exact S.clearance
    have hp := top_side_signed (anchors_transpose S.anchors) (fun k => unitSquare_transpose (S.square k))
      hMin (inCell_transpose (k := .left) hi) (inCell_transpose hj)
    change (93/1000 : ℝ) ≤ -sarea (transpose F) (transpose (X i)) (transpose (X j)) at hp
    rw [sarea_transpose,neg_neg,show sarea F (X i) (X j) = -sarea F (X j) (X i) from sarea_swap₂₃ F _ _] at hp
    simp only [sideTopSign,hm,Bool.false_eq_true,ite_false]
    exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [ej,ei]; change sarea F (X j) (X i) < 0; linarith only [hp])
  · rw [hm] at hi
    have hp := top_side_signed S.anchors S.square S.clearance hi hj
    simp only [sideTopSign,hm,ite_true]
    exact Bracket.fact_intro _ _ (by simp only [Bracket.eval]; rw [ei,ej]; change sarea (1,d) (X i) (X j) < 0; linarith only [hp])

theorem Core.initial_signs (S : Core h c d f Y Z P Q R m) :
    AllHold (SFact.Holds V) (initial m) :=
  ((((S.lower_signs.append (S.upper_signs 0)).append (S.upper_signs 1)).append (S.upper_signs 2)).append
    (fun _ ht => (List.mem_singleton.mp ht).symm ▸ S.side_top_sign))

end

end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
