module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.FreeBounds
public import Heilbronn.Ten.SixBoundary.SidePairCases.CapBounds

/-! The actual determinant signs common to every branch of each top-hull case. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair

open Cover SignTrace
open LowerUpperPairSide (pointAt)
open Nine.SixBoundary (InHexagon)
open SidePairCases (right_signs top_signs)

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "A" => ((0,a) : Point)
local notation "B" => ((b,0) : Point)
local notation "C" => ((c,0) : Point)
local notation "E" => ((1,e) : Point)
local notation "F" => ((f,1) : Point)
local notation "H" => ((0,h) : Point)
local notation "P" => X 0
local notation "Q" => X 1
local notation "R" => X 2
local notation "T" => X 3
local notation "W" => pointAt a h b c e f X

def anchorSigns : List SFact := (lexTriples 6).map fun ijk => Bracket.fact ijk true

theorem Setting.anchorSigns_hold (S : Setting a h b c e f X) : AllHold (SFact.Holds W) anchorSigns := by
  intro sf hf
  obtain ⟨⟨i,j,k⟩,hijk,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hij,hjk,hk⟩ := mem_lexTriples hijk
  let I : Fin 6 := ⟨i,(hij.trans hjk).trans hk⟩
  let J : Fin 6 := ⟨j,hjk.trans hk⟩
  let K : Fin 6 := ⟨k,hk⟩
  have he (i : Fin 6) : W i.val = Nine.SixBoundaryHull.hexagon a h b c e f i := by
    fin_cases i <;> rfl
  apply Bracket.fact_intro
  change 0 < sarea (W I.val) (W J.val) (W K.val)
  rw [he,he,he]
  exact Nine.SixBoundaryHull.hexagon_convex S.anchors I J K hij hjk

private theorem Setting.bottom_signs (S : Setting a h b c e f X) (i : Fin 4) :
    0 < sarea A B (X i) ∧ 0 < sarea B C (X i) ∧ 0 < sarea H A (X i) := by
  obtain ⟨hx,hy⟩ := free_span_clearance S.anchors S.clearance i (S.free_open i)
  refine ⟨lowerCorner_pos S.anchors S.clearance i (S.free_open i),?_,?_⟩
  · unfold sarea
    linarith only [hy]
  · unfold sarea
    linarith only [hx]

theorem Setting.lower_in_hex (S : Setting a h b c e f X) : InHexagon a h b c e f P := by
  obtain ⟨hAB,hBC,hHA⟩ := S.bottom_signs 0
  obtain ⟨_,_,_,_,hace,_,_,haef,_,hafh,hbce,_,_,hbef,_,hbfh,hcef,hceh,hcfh,hefh⟩ :=
    Nine.SixBoundaryHull.anchor_triples S.anchors
  have hside := S.domain.nonzero (a := 0) (b := 2) (c := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change sarea A C P ≠ 0 at hside
  have nonneg (Y Z : Point) (ha : 0 ≤ sarea Y Z A) (hb : 0 ≤ sarea Y Z B)
      (hc : 0 ≤ sarea Y Z C) (hh : 0 ≤ sarea Y Z H) : 0 ≤ sarea Y Z P := by
    rcases hside.lt_or_gt with hn | hp
    · have hCA : 0 < sarea C A P := by rw [sarea_swap₁₂]; exact neg_pos.mpr hn
      exact QuadrilateralThree.chord_nonneg (show InTriangle P A B C from ⟨hAB,hBC,hCA⟩) ha hb hc
    · exact QuadrilateralThree.chord_nonneg
        (show InTriangle P H A C from ⟨hHA,hp,S.lower.2.2.2⟩) hh ha hc
  have hCE : 0 ≤ sarea C E P := nonneg C E (by rw [sarea_cycle]; exact hace.le)
    (by rw [sarea_cycle]; exact hbce.le) (by rw [sarea_self₁₃]) hceh.le
  have hEF : 0 ≤ sarea E F P := nonneg E F (by rw [sarea_cycle]; exact haef.le)
    (by rw [sarea_cycle]; exact hbef.le) (by rw [sarea_cycle]; exact hcef.le) hefh.le
  have hFH : 0 ≤ sarea F H P := nonneg F H (by rw [sarea_cycle]; exact hafh.le)
    (by rw [sarea_cycle]; exact hbfh.le) (by rw [sarea_cycle]; exact hcfh.le) (by rw [sarea_self₂₃])
  refine ⟨hAB,hBC,lt_of_le_of_ne hCE ?_,lt_of_le_of_ne hEF ?_,lt_of_le_of_ne hFH ?_,hHA⟩
  · exact (S.domain.nonzero (a := 2) (b := 3) (c := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).symm
  · exact (S.domain.nonzero (a := 3) (b := 4) (c := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).symm
  · exact (S.domain.nonzero (a := 4) (b := 5) (c := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).symm

theorem Setting.top_cross (S : Setting a h b c e f X) {Y : Point}
    (hY : InOpenSquare Y) (hTop : InCell a h b c e f Y .top) :
    sarea E Q Y < 0 ∧ sarea E P Y < 0 ∧ 0 < sarea F P Y := by
  obtain ⟨_,_,hh,_,_,hc,_,heh,_,hfc⟩ := S.anchors
  have hq := S.right_factors.2.1
  have hYe := (top_signs S.anchors hY.mem (by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hTop.1)).2.1
  have hPEF := S.lower_in_hex.2.2.2.1
  have hYEF : sarea E F Y < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hTop.1
  refine ⟨?_,?_,?_⟩
  · have h₁ := mul_pos (sub_pos.mpr (S.free_open 1).2.1) (sub_pos.mpr hYe)
    have h₂ := mul_pos (sub_pos.mpr (show Q.2 < e by linarith only [hq])) (sub_pos.mpr hY.2.1)
    unfold sarea
    nlinarith only [h₁,h₂]
  · apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hfc.trans_lt hc).le)
    have h₁ := mul_neg_of_pos_of_neg (sub_pos.mpr (S.free_open 0).2.1) hYEF
    have h₂ := mul_pos (sub_pos.mpr hY.2.1) hPEF
    unfold sarea at *
    nlinarith only [h₁,h₂]
  · apply pos_of_mul_pos_right _ (sub_nonneg.mpr (heh.trans_lt hh).le)
    have hPFE : sarea F E P < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hPEF
    have h₁ := mul_pos (sub_pos.mpr (S.free_open 0).2.2.2) hTop.1
    have h₂ := mul_neg_of_pos_of_neg (sub_pos.mpr hY.2.2.2) hPFE
    unfold sarea at *
    nlinarith only [h₁,h₂]

def edgeSigns (i : ℕ) (ce ef : Bool) : List SFact :=
  [orient 0 1 i true, orient 1 2 i true, orient 2 3 i ce,
    orient 3 4 i ef, orient 4 5 i true, orient 5 0 i true]

def acrossSigns (i : ℕ) (he : Bool) : List SFact :=
  [orient 5 2 i true, orient 5 3 i he, orient 2 4 i false,
    orient 5 6 i true, orient 2 6 i false]

def topCrossSigns (i : ℕ) : List SFact :=
  [orient 3 7 i false, orient 3 6 i false, orient 4 6 i true]

def startingSigns (positive : Bool) : List SFact :=
  anchorSigns ++ edgeSigns 6 true true ++ edgeSigns 7 false true ++ edgeSigns 8 true false ++
    edgeSigns 9 true false ++ [orient 5 2 6 false] ++ acrossSigns 7 false ++
    acrossSigns 8 true ++ acrossSigns 9 true ++ topCrossSigns 8 ++ topCrossSigns 9 ++
    [orient 3 8 9 true, orient 4 8 9 positive]

private theorem Setting.edgeSigns_hold (S : Setting a h b c e f X) (i : Fin 4) (ce ef : Bool)
    (hce : OrientHolds ce (sarea C E (X i))) (hef : OrientHolds ef (sarea E F (X i)))
    (hfh : 0 < sarea F H (X i)) : AllHold (SFact.Holds W) (edgeSigns (6+i.val) ce ef) := by
  have hi : W (6+i.val) = X i := by fin_cases i <;> rfl
  obtain ⟨hab,hbc,hha⟩ := S.bottom_signs i
  intro sf hf
  simp only [edgeSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bracket.fact_intro (0,1,6+i.val) true (by
    change OrientHolds true (sarea A B (W (6+i.val)))
    rw [hi]
    exact hab)
  · exact Bracket.fact_intro (1,2,6+i.val) true (by
    change OrientHolds true (sarea B C (W (6+i.val)))
    rw [hi]
    exact hbc)
  · exact Bracket.fact_intro (2,3,6+i.val) ce (by
    change OrientHolds ce (sarea C E (W (6+i.val)))
    rw [hi]
    exact hce)
  · exact Bracket.fact_intro (3,4,6+i.val) ef (by
    change OrientHolds ef (sarea E F (W (6+i.val)))
    rw [hi]
    exact hef)
  · exact Bracket.fact_intro (4,5,6+i.val) true (by
    change OrientHolds true (sarea F H (W (6+i.val)))
    rw [hi]
    exact hfh)
  · exact Bracket.fact_intro (5,0,6+i.val) true (by
    change OrientHolds true (sarea H A (W (6+i.val)))
    rw [hi]
    exact hha)

private theorem Setting.acrossSigns_hold (S : Setting a h b c e f X) (i : Fin 4) (he : Bool)
    (hhc : 0 < sarea H C (X i)) (hhe : OrientHolds he (sarea H E (X i)))
    (hcf : sarea C F (X i) < 0) : AllHold (SFact.Holds W) (acrossSigns (6+i.val) he) := by
  have hi : W (6+i.val) = X i := by fin_cases i <;> rfl
  obtain ⟨hhp,hcp⟩ := lower_upper_cross_signs S.anchors (S.free_open 0) (S.free_open i) S.lower hhc
  intro sf hf
  simp only [acrossSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact Bracket.fact_intro (5,2,6+i.val) true (by
    change OrientHolds true (sarea H C (W (6+i.val)))
    rw [hi]
    exact hhc)
  · exact Bracket.fact_intro (5,3,6+i.val) he (by
    change OrientHolds he (sarea H E (W (6+i.val)))
    rw [hi]
    exact hhe)
  · exact Bracket.fact_intro (2,4,6+i.val) false (by
    change OrientHolds false (sarea C F (W (6+i.val)))
    rw [hi]
    exact hcf)
  · exact Bracket.fact_intro (5,6,6+i.val) true (by
    change OrientHolds true (sarea H P (W (6+i.val)))
    rw [hi]
    exact hhp)
  · exact Bracket.fact_intro (2,6,6+i.val) false (by
    change OrientHolds false (sarea C P (W (6+i.val)))
    rw [hi]
    exact hcp)

private theorem Setting.topCrossSigns_hold (S : Setting a h b c e f X) (i : Fin 4)
    (ht : InCell a h b c e f (X i) .top) : AllHold (SFact.Holds W) (topCrossSigns (6+i.val)) := by
  have hi : W (6+i.val) = X i := by fin_cases i <;> rfl
  obtain ⟨hq,hp,hf⟩ := S.top_cross (S.free_open i) ht
  intro sf hs
  simp only [topCrossSigns,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact Bracket.fact_intro (3,7,6+i.val) false (by
    change OrientHolds false (sarea E Q (W (6+i.val)))
    rw [hi]
    exact hq)
  · exact Bracket.fact_intro (3,6,6+i.val) false (by
    change OrientHolds false (sarea E P (W (6+i.val)))
    rw [hi]
    exact hp)
  · exact Bracket.fact_intro (4,6,6+i.val) true (by
    change OrientHolds true (sarea F P (W (6+i.val)))
    rw [hi]
    exact hf)

theorem Setting.startingSigns_hold (S : Setting a h b c e f X) (positive : Bool)
    (ht : OrientHolds positive (sarea F R T)) : AllHold (SFact.Holds W) (startingSigns positive) := by
  have hqce : sarea C E Q < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr S.right.1
  have href : sarea E F R < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr S.topR.1
  have htef : sarea E F T < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr S.topS.1
  have hphc : sarea H C P < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr S.lower.2.2.2
  obtain ⟨_,_,hqef,hqfh,hqhe,hqcf,hqhc⟩ := right_signs S.anchors (S.free_open 1).mem hqce
  obtain ⟨_,_,hrce,hrfh,hrhe,hrcf,hrhc⟩ := top_signs S.anchors (S.free_open 2).mem href
  obtain ⟨_,_,htce,htfh,hthe,htcf,hthc⟩ := top_signs S.anchors (S.free_open 3).mem htef
  obtain ⟨_,_,hpce,hpef,hpfh,_⟩ := S.lower_in_hex
  intro sf hs
  simp only [startingSigns,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with ((((((((((hs | hs) | hs) | hs) | hs) | rfl) | hs) | hs) | hs) | hs) | hs) |
    (rfl | rfl)
  · exact S.anchorSigns_hold _ hs
  · exact S.edgeSigns_hold 0 true true hpce hpef hpfh _ hs
  · exact S.edgeSigns_hold 1 false true hqce hqef hqfh _ hs
  · exact S.edgeSigns_hold 2 true false hrce href hrfh _ hs
  · exact S.edgeSigns_hold 3 true false htce htef htfh _ hs
  · exact Bracket.fact_intro (5,2,6) false hphc
  · exact S.acrossSigns_hold 1 false hqhc hqhe hqcf _ hs
  · exact S.acrossSigns_hold 2 true hrhc hrhe hrcf _ hs
  · exact S.acrossSigns_hold 3 true hthc hthe htcf _ hs
  · exact S.topCrossSigns_hold 2 S.topR _ hs
  · exact S.topCrossSigns_hold 3 S.topS _ hs
  · exact Bracket.fact_intro (3,8,9) true S.top_order
  · exact Bracket.fact_intro (4,8,9) positive ht

end Heilbronn.Ten.SixBoundary.LowerRightTopPair
