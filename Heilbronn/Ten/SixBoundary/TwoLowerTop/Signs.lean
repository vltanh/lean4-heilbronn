module

public import Heilbronn.Ten.SixBoundary.TwoLowerTop.Setting
public import Heilbronn.Ten.SixBoundary.TwoLowerCaps.Signs

/-! The initial signs of the upper/top-cap pair and the normalized lower pair. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.TwoLowerTop

open TwoLowerSide SignTrace Cover
open TwoLowerCaps (capSigns)
open Nine.SixBoundary (InHexagon)

def startingSigns (mixed : Bool) : List SFact :=
  anchorSigns ++ interiorSigns ++ capSigns .top 9 ++ diagonalSigns mixed ++ crossSigns

section
variable {a h b c e f : ℝ} {X : Fin 4 → Point} {mixed : Bool}
local notation "W" => vertices a h b c e f X

theorem Placement.noncollinear (p : Placement a h b c e f X)
    (i j k : ℕ) (hi : i < 10) (hj : j < 10) (hk : k < 10)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Bracket.eval W (i,j,k) ≠ 0 := by
  simp only [Bracket.eval,vertices,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk]
  exact p.lower.area_ne ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ (fun h => hij (congrArg Fin.val h))
    (fun h => hjk (congrArg Fin.val h)) (fun h => hik (congrArg Fin.val h))

private theorem interiorSigns_hold (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) (if mixed then .I else .II))
    (hQ : InLowerSupportCell a h b c (X 1) .II) :
    AllHold (SFact.Holds W) interiorSigns := by
  have heP : InTriangle (X 0) (0,h) (0,a) (c,0) := by
    cases mixed
    · exact hP.2
    · exact hP.2
  have inside (i : ℕ) (hi : i ∈ [6,7,8]) : InHexagon a h b c e f (W i) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact p.lower.lower_in_hex 0 heP
    · exact p.lower.lower_in_hex 1 hQ.2
    · obtain ⟨hab,hbc,hha⟩ := p.lower.bottom_signs 2
      exact ⟨hab,hbc,p.upperR.2.1,p.upperR.2.2.1,p.upperR.2.2.2,hha⟩
  intro fact hf
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hf
  obtain ⟨⟨j,k⟩,he,rfl⟩ := List.mem_map.mp hm
  have hh := inside i hi
  apply Bracket.fact_intro
  simp only [hexagonEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with he | he | he | he | he | he <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exacts [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2]

private theorem topSigns_hold (p : Placement a h b c e f X) :
    AllHold (SFact.Holds W) (capSigns .top 9) := by
  intro fact hf
  obtain ⟨hab,hbc,hha⟩ := p.lower.bottom_signs 3
  obtain ⟨_,_,hce,hfh,hhe,hcf,_⟩ :=
    SidePairCases.top_signs p.lower.anchors (p.lower.square 3) p.topS
  simp only [capSigns,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Bracket.fact_intro (0,2,9) true hab,Bracket.fact_intro (2,3,9) true hbc,
    Bracket.fact_intro (3,4,9) true hce,Bracket.fact_intro (4,5,9) false p.topS,
    Bracket.fact_intro (5,1,9) true hfh,Bracket.fact_intro (1,0,9) true hha,
    Bracket.fact_intro (1,4,9) true hhe,Bracket.fact_intro (3,5,9) false hcf]

theorem startingSigns_hold (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) (if mixed then .I else .II))
    (hQ : InLowerSupportCell a h b c (X 1) .II) :
    AllHold (SFact.Holds W) (startingSigns mixed) := by
  intro fact hf
  simp only [startingSigns,List.mem_append] at hf
  rcases hf with ((((ha | hi) | he) | hd) | hc)
  · exact anchorSigns_hold p.lower.anchors _ ha
  · exact interiorSigns_hold p hP hQ _ hi
  · exact topSigns_hold p _ he
  · exact p.lower.diagonalSigns_hold hP hQ _ hd
  · exact p.lower.crossSigns_hold _ hc

/-- The upper occupant prevents the four vertices of HCEF from sharing a
strict sign at the intersection line through R and S. -/
theorem Placement.not_upper_uniform (p : Placement a h b c e f X) (sg : Bool)
    (hh : OrientHolds sg (sarea (0,h) (X 2) (X 3)))
    (hc : OrientHolds sg (sarea (c,0) (X 2) (X 3)))
    (he : OrientHolds sg (sarea (1,e) (X 2) (X 3)))
    (hf : OrientHolds sg (sarea (f,1) (X 2) (X 3))) : False := by
  have hne : sarea (0,h) (1,e) (X 2) ≠ 0 :=
    p.lower.area_ne 1 4 8 (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne hne with hn | hp
  · have ht : InTriangle (X 2) (0,h) (c,0) (1,e) :=
      ⟨p.upperR.1,p.upperR.2.1,by rw [sarea_swap₁₂]; exact neg_pos.mpr hn⟩
    exact not_uniform ht sg hh hc he
  · exact not_uniform ⟨hp,p.upperR.2.2.1,p.upperR.2.2.2⟩ sg hh he hf

end

end Heilbronn.Ten.SixBoundary.TwoLowerTop
