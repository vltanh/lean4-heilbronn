module

public import Heilbronn.Ten.SixBoundary.SidePairCases.OppositeGeometry

/-! Initial signs of the lower/side-pair/top placement. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Cover SignTrace
open Normalization
open TwoLowerSide (vertices anchorSigns anchorLabel)
open Nine.SixBoundary (InHexagon)

def pointSigns (i : ℕ) (ce ef : Bool) : List SFact :=
  [orient 0 2 i true,orient 2 3 i true,orient 3 4 i ce,
    orient 4 5 i ef,orient 5 1 i true,orient 1 0 i true]

def topChords : List SFact :=
  [orient 1 3 6 false,orient 1 3 7 true,orient 1 3 8 true,orient 1 3 9 true,
    orient 1 4 7 false,orient 1 4 8 false,orient 1 4 9 true,
    orient 3 5 7 false,orient 3 5 8 false,orient 3 5 9 false,
    orient 0 3 6 true,orient 1 2 6 true,
    orient 1 6 7 true,orient 1 6 8 true,orient 1 6 9 true,
    orient 3 6 7 false,orient 3 6 8 false,orient 3 6 9 false,
    orient 3 7 8 true,orient 4 7 8 false]

def topStartingSigns : List SFact :=
  anchorSigns ++ pointSigns 6 true true ++ pointSigns 7 false true ++ pointSigns 8 false true ++
    pointSigns 9 true false ++ topChords

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X
local notation "V" => sixConfig a h b c e f X

private theorem anchorSigns_hold (p : Setting a h b c e f X .top) :
    AllHold (SFact.Holds W) anchorSigns := by
  intro f₀ hf
  obtain ⟨⟨i,j,k⟩,hijk,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hij,hjk,hk⟩ := mem_lexTriples hijk
  let I : Fin 6 := ⟨i,(hij.trans hjk).trans hk⟩
  let J : Fin 6 := ⟨j,hjk.trans hk⟩
  let K : Fin 6 := ⟨k,hk⟩
  have he (i : Fin 6) : W (anchorLabel i) = Nine.SixBoundaryHull.hexagon a h b c e f i := by
    fin_cases i <;> rfl
  apply Bracket.fact_intro
  change 0 < sarea (W (anchorLabel I)) (W (anchorLabel J)) (W (anchorLabel K))
  rw [he,he,he]
  exact Nine.SixBoundaryHull.hexagon_convex p.anchors I J K hij hjk

private theorem pointSigns_hold (i : ℕ) (ce ef : Bool)
    (hab : 0 < sarea (W 0) (W 2) (W i))
    (hbc : 0 < sarea (W 2) (W 3) (W i))
    (hce : OrientHolds ce (sarea (W 3) (W 4) (W i)))
    (hef : OrientHolds ef (sarea (W 4) (W 5) (W i)))
    (hfh : 0 < sarea (W 5) (W 1) (W i))
    (hha : 0 < sarea (W 1) (W 0) (W i)) : AllHold (SFact.Holds W) (pointSigns i ce ef) := by
  intro fact hf
  simp only [pointSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Bracket.fact_intro (0,2,i) true hab, Bracket.fact_intro (2,3,i) true hbc,
    Bracket.fact_intro (3,4,i) ce hce, Bracket.fact_intro (4,5,i) ef hef,
    Bracket.fact_intro (5,1,i) true hfh, Bracket.fact_intro (1,0,i) true hha]

private theorem lower_open (p : Setting a h b c e f X .top) : InOpenSquare (X 0) := by
  obtain ⟨ha,hah,hh,hb,hbc,hc,_,_,_,_⟩ := p.anchors
  obtain ⟨hx,hy⟩ := p.free_pos 0
  have hv : 0 < sarea (c,0) (0,h) (X 0) := (p.lower rfl).2.2.2
  unfold sarea at hv
  refine ⟨hx,?_,hy,?_⟩
  · by_contra! hn
    nlinarith only [hv,mul_nonneg (ha.trans hah).le (sub_nonneg.mpr hn),
      mul_pos (ha.trans hah) (sub_pos.mpr hc),mul_pos (hb.trans hbc) hy]
  · by_contra! hn
    nlinarith only [hv,mul_nonneg (hb.trans hbc).le (sub_nonneg.mpr hn),
      mul_pos (hb.trans hbc) (sub_pos.mpr hh),mul_pos (ha.trans hah) hx]

private theorem lower_hex (p : Setting a h b c e f X .top) : InHexagon a h b c e f (X 0) := by
  have hi := p.central.2
  obtain ⟨hab,hbc,hha⟩ := p.bottom_signs 0
  obtain ⟨_,_,_,_,hace,_,_,haef,_,hafh,_,_,_,_,_,_,hcef,hceh,hcfh,hefh⟩ :=
    Nine.SixBoundaryHull.anchor_triples p.anchors
  have prove (j k : Fin 10) (hjk : j ≠ k) (hj : j.val < 6) (hk : k.val < 6)
      (h₁ : 0 ≤ sarea (V j) (V k) (0,h)) (h₂ : 0 ≤ sarea (V j) (V k) (0,a))
      (h₃ : 0 ≤ sarea (V j) (V k) (c,0)) : 0 < sarea (V j) (V k) (X 0) := by
    have hn := QuadrilateralThree.chord_nonneg hi h₁ h₂ h₃
    have hs := anchor_free_area_ge p.clearance j k hjk hj hk 0
    rw [abs_of_nonneg hn] at hs
    exact (by norm_num : (0:ℝ) < 93/1000).trans_le hs
  exact ⟨hab,hbc,
    prove 3 4 (by decide) (by decide) (by decide) hceh.le
      (by change 0 ≤ sarea (c,0) (1,e) (0,a); rw [sarea_cycle]; exact hace.le)
      (by change 0 ≤ sarea (c,0) (1,e) (c,0); rw [sarea_self₁₃]),
    prove 4 5 (by decide) (by decide) (by decide) hefh.le
      (by change 0 ≤ sarea (1,e) (f,1) (0,a); rw [sarea_cycle]; exact haef.le)
      (by change 0 ≤ sarea (1,e) (f,1) (c,0); rw [sarea_cycle]; exact hcef.le),
    prove 5 1 (by decide) (by decide) (by decide)
      (by change 0 ≤ sarea (f,1) (0,h) (0,h); rw [sarea_self₂₃])
      (by change 0 ≤ sarea (f,1) (0,h) (0,a); rw [sarea_cycle]; exact hafh.le)
      (by change 0 ≤ sarea (f,1) (0,h) (c,0); rw [sarea_cycle]; exact hcfh.le),hha⟩

private theorem topChordSigns_hold (p : Setting a h b c e f X .top) :
    AllHold (SFact.Holds W) topChords := by
  obtain ⟨_,_,_,_,heq,hcfq,hcq⟩ := right_signs p.anchors (p.square 1) p.rightQ
  obtain ⟨_,_,_,_,her,hcfr,hcr⟩ := right_signs p.anchors (p.square 2) p.rightR
  obtain ⟨_,_,_,_,hes,hcfs,hcs⟩ := top_signs p.anchors (p.square 3) p.outer
  have hp := p.lower rfl
  have hcp : sarea (0,h) (c,0) (X 0) < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr hp.2.2.2
  have hq := lower_upper_cross_signs_closed p.anchors (lower_open p) (p.square 1) hp hcq
  have hr := lower_upper_cross_signs_closed p.anchors (lower_open p) (p.square 2) hp hcr
  have hs := lower_upper_cross_signs_closed p.anchors (lower_open p) (p.square 3) hp hcs
  have hqr : sarea (1,e) (X 1) (X 2) < 0 := by rw [sarea_swap₁₂]; exact neg_lt_zero.mpr p.nested.2.2
  intro fact hf
  simp only [topChords,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Bracket.fact_intro (1,3,6) false hcp,Bracket.fact_intro (1,3,7) true hcq,
    Bracket.fact_intro (1,3,8) true hcr,Bracket.fact_intro (1,3,9) true hcs,
    Bracket.fact_intro (1,4,7) false heq,Bracket.fact_intro (1,4,8) false her,
    Bracket.fact_intro (1,4,9) true hes,Bracket.fact_intro (3,5,7) false hcfq,
    Bracket.fact_intro (3,5,8) false hcfr,Bracket.fact_intro (3,5,9) false hcfs,
    Bracket.fact_intro (0,3,6) true p.central.2.2.1,Bracket.fact_intro (1,2,6) true p.central.1.1,
    Bracket.fact_intro (1,6,7) true hq.1,Bracket.fact_intro (1,6,8) true hr.1,
    Bracket.fact_intro (1,6,9) true hs.1,Bracket.fact_intro (3,6,7) false hq.2,
    Bracket.fact_intro (3,6,8) false hr.2,Bracket.fact_intro (3,6,9) false hs.2,
    Bracket.fact_intro (3,7,8) true p.nested.2.1,Bracket.fact_intro (4,7,8) false hqr]

theorem topStartingSigns_hold (p : Setting a h b c e f X .top) :
    AllHold (SFact.Holds W) topStartingSigns := by
  obtain ⟨pe0,pe1,pe2,pe3,pe4,pe5⟩ := lower_hex p
  obtain ⟨qe0,qe1,qe5⟩ := p.bottom_signs 1
  obtain ⟨re0,re1,re5⟩ := p.bottom_signs 2
  obtain ⟨se0,se1,se5⟩ := p.bottom_signs 3
  obtain ⟨_,_,qe3,qe4,_,_,_⟩ := right_signs p.anchors (p.square 1) p.rightQ
  obtain ⟨_,_,re3,re4,_,_,_⟩ := right_signs p.anchors (p.square 2) p.rightR
  obtain ⟨_,_,se2,se4,_,_,_⟩ := top_signs p.anchors (p.square 3) p.outer
  intro fact hf
  simp only [topStartingSigns,List.mem_append] at hf
  rcases hf with (((((h | h) | h) | h) | h) | h)
  · exact anchorSigns_hold p _ h
  · exact pointSigns_hold 6 true true pe0 pe1 pe2 pe3 pe4 pe5 _ h
  · exact pointSigns_hold 7 false true qe0 qe1 p.rightQ qe3 qe4 qe5 _ h
  · exact pointSigns_hold 8 false true re0 re1 p.rightR re3 re4 re5 _ h
  · exact pointSigns_hold 9 true false se0 se1 se2 p.outer se4 se5 _ h
  · exact topChordSigns_hold p _ h

end

end Heilbronn.Ten.SixBoundary.SidePairCases
