module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportCuts
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleInitial

/-! Common actual signs for a nontriangular right hull. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace Nine.TypeII

local notation "σ" => ((93 : ℝ) / 1000)

variable {F : Frame} {S : RightSupport F} {N : Normal S} {cell : Cell}

def hexagon : List ℕ := [0,1,2,3,4,5]

def hexEdges : List (ℕ × ℕ) := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]

def hexTriples : List Bracket := pentagonTriples ++
  [(0,1,4),(0,2,4),(0,3,4),(0,4,5),(1,2,4),(1,3,4),(1,4,5),(2,3,4),(2,4,5),(3,4,5)]

theorem HG_D (N : Normal S) : 0 < sarea F.H F.G F.D := by
  have geo := support_xy N
  have H1 : 0 < F.H.1 := F.bottom_pos.trans (F.right_x 0)
  have h : sarea F.H F.G F.D = (F.G.1-F.H.1)*(1-F.H.2)+(F.G.2-F.H.2)*F.H.1 := by
    unfold Frame.D ptD sarea
    ring
  rw [h]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr geo.1.le) (sub_nonneg.mpr (F.right_mem 0).2.2.2))
    (mul_pos (sub_pos.mpr geo.2) H1)

theorem HG_E (H : CellPlacement N cell) : 0 < sarea F.H F.G F.E := by
  have geo := support_xy N
  have h : sarea F.H F.G F.E = sarea F.B F.H F.G +
      (F.G.1-F.H.1)*F.l+(F.G.2-F.H.2)*F.b := by
    unfold Frame.E ptE Frame.B ptB sarea
    ring
  have p := (contact_areas H).bhg
  have lo : 0 < cell.bhgCost*σ := by cases cell <;> norm_num [Cell.bhgCost]
  rw [h]
  linarith only [lo.trans_le p,mul_pos (sub_pos.mpr geo.1) F.left_pos,
    mul_pos (sub_pos.mpr geo.2) F.bottom_pos]

theorem HG_B (H : CellPlacement N cell) : 0 < sarea F.H F.G F.B := by
  rw [sarea_cycle F.B F.H F.G]
  exact (show 0 < cell.bhgCost*σ by cases cell <;> norm_num [Cell.bhgCost]).trans_le (contact_areas H).bhg

theorem HG_C (H : CellPlacement N cell) : 0 < sarea F.H F.G F.C :=
  (show 0 < cell.hgcCost*σ by cases cell <;> norm_num [Cell.hgcCost]).trans_le (contact_areas H).hgc

theorem HG_center (H : CellPlacement N cell) (i : Fin 3) : 0 < sarea F.H F.G (F.center i) :=
  line_positive (F.center_sign i) (HG_D N) (HG_B H).le (HG_C H).le

theorem support_cbr (F : Frame) : 0 < sarea F.C F.B F.R := F.right_ccw 2

theorem support_bhr (N : Normal S) : 0 < sarea F.B F.H F.R := by
  obtain ⟨-,hx,-,-,-,-,-,-,-,-,-⟩ := hsNormal_area_bounds N.normal S.threshold_pos N.floor
  apply S.unmap_neg
  rw [S.map_B,N.Hmap,sarea_AHX]
  exact neg_neg_of_pos (S.threshold_pos.trans_le hx)

theorem support_gcr (N : Normal S) : 0 < sarea F.G F.C F.R := by
  obtain ⟨-,-,hy,-,-,-,-,-,-,-,-⟩ := hsNormal_area_bounds N.normal S.threshold_pos N.floor
  apply S.unmap_pos
  rw [S.map_C,N.Gmap,sarea_EFX]
  exact S.threshold_pos.trans_le hy

theorem support_hgr (H : CellPlacement N cell) : 0 < sarea F.H F.G F.R := by
  apply S.unmap_neg
  rw [N.Hmap,N.Gmap]
  cases cell
  · exact H.normalized.2.2
  · exact H.normalized.2.2
  · exact H.normalized.2.2

def Cell.rightTris : Cell → Bracket × Bracket
  | .lower => ((2,3,4),(2,3,5))
  | .middle => ((2,3,5),(2,4,5))
  | .upper => ((3,4,5),(2,4,5))

def rightEdgeFacts (cell : Cell) : List SFact :=
  let (a,b) := cell.rightTris
  edgeFacts (triangleEdges a.1 a.2.1 a.2.2) 9 ++ edgeFacts (triangleEdges b.1 b.2.1 b.2.2) 9

theorem rightEdgeFacts_sound (H : CellPlacement N cell) :
    AllHold (SFact.Holds F.cloud) (rightEdgeFacts cell) := by
  cases cell
  · exact (triangleEdgeFacts_sound H.physical.1).append (triangleEdgeFacts_sound H.physical.2)
  · exact (triangleEdgeFacts_sound H.physical.1).append (triangleEdgeFacts_sound H.physical.2)
  · exact (triangleEdgeFacts_sound H.physical.1).append (triangleEdgeFacts_sound H.physical.2)

theorem hexTriples_sound (H : CellPlacement N cell) :
    AllHold (SFact.Holds F.cloud) (hexTriples.map (·.fact true)) := by
  unfold hexTriples
  rw [List.map_append]
  apply (anchor_triangles F).append
  have dg : 0 < sarea F.D F.E F.G := by
    rw [de_area]
    exact mul_pos (sub_pos.mpr F.left_lt) (F.bottom_pos.trans (F.right_x 1))
  have dgc : 0 < sarea F.D F.G F.C := by
    rw [sarea_cycle F.C F.D F.G, F.top_area]
    exact sub_pos.mpr (F.dc_actual 8)
  have egc : 0 < sarea F.E F.G F.C := by
    rw [sarea_swap₂₃]
    exact neg_pos.mpr (ec_right F 1)
  have bgc : 0 < sarea F.B F.G F.C := by
    rw [sarea_cycle F.C F.B F.G]
    exact F.right_ccw 1
  have dhg : 0 < sarea F.D F.H F.G := (sarea_cycle F.D F.H F.G) ▸ HG_D N
  have ehg : 0 < sarea F.E F.H F.G := (sarea_cycle F.E F.H F.G) ▸ HG_E H
  have bhg : 0 < sarea F.B F.H F.G := (sarea_cycle F.B F.H F.G) ▸ HG_B H
  intro f hf
  change f ∈ ([(0,1,4),(0,2,4),(0,3,4),(0,4,5),(1,2,4),(1,3,4),(1,4,5),(2,3,4),(2,4,5),(3,4,5)] :
    List Bracket).map _ at hf
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
  apply Bracket.fact_intro
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [dg, db_right F 1, dhg, dgc, eb_right F 1, ehg, egc, bhg, bgc, HG_C H]

def hexCenterFacts (i : Fin 3) : List SFact :=
  edgeFacts hexEdges (centerLabel i) ++ edgeFacts (triangleEdges 0 2 5) (centerLabel i) ++
    [Bracket.fact (2,centerLabel i,9) false, Bracket.fact (5,centerLabel i,9) true]

theorem hexCenterFacts_sound (H : CellPlacement N cell) (i : Fin 3) :
    AllHold (SFact.Holds F.cloud) (hexCenterFacts i) := by
  have he : AllHold (SFact.Holds F.cloud) (edgeFacts hexEdges (centerLabel i)) := by
    apply edgeFacts_sound
    intro e he
    rw [centerLabel_eq]
    simp only [hexEdges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [de_center F i,eb_center F i,br_center F i 0,HG_center H i,rc_center F i 1,(F.center_sign i).2.2]
  intro f hf
  rcases List.mem_append.mp hf with ha | hb
  · rcases List.mem_append.mp ha with hx | hy
    · exact he f hx
    · exact central_initial F i f (List.mem_append_left _ (List.mem_append_right _ hy))
  · exact central_initial F i f (List.mem_append_right _ hb)

theorem hexRightFacts_sound (H : CellPlacement N cell) :
    AllHold (SFact.Holds F.cloud) (edgeFacts hexEdges 9) := by
  apply edgeFacts_sound
  intro e he
  simp only [hexEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · change 0 < sarea F.D F.E F.R
    rw [de_area]
    exact mul_pos (sub_pos.mpr F.left_lt) (F.bottom_pos.trans (F.right_x 2))
  · exact eb_right F 2
  · exact support_bhr N
  · exact support_hgr H
  · exact support_gcr N
  · change 0 < sarea F.C F.D F.R
    rw [F.top_area]
    exact sub_pos.mpr (F.dc_actual 9)

theorem support_eh_center (H : CellPlacement N cell) {ec : ECCut} (he : ec.holds F)
    (hempty : cell.cutEmpty ec = true) (i : Fin 3) :
    0 < sarea F.E F.H (F.center i) := by
  have nz : sarea F.E F.H (F.center i) ≠ 0 := by
    fin_cases i
    exacts [F.nonzero 1 7 4,F.nonzero 1 7 5,F.nonzero 1 7 6]
  rcases nz.lt_or_gt with neg | pos
  · have col : InTriangle (F.center i) F.E F.B F.H := ⟨eb_center F i,br_center F i 0,
      by rw [sarea_swap₁₂]; exact neg_pos.mpr neg⟩
    have cost : 3 * σ ≤ sarea F.E F.B F.H := by
      fin_cases i
      exacts [F.fan_cost 1 2 7 4 col,F.fan_cost 1 2 7 5 col,F.fan_cost 1 2 7 6 col]
    exact ((support_ebh_cap H he hempty).not_ge cost).elim
  · exact pos

def supportContactFacts (cell : Cell) (ec : ECCut) : List SFact :=
  if cell.cutEmpty ec then [6,7,8,9].map (fun p => Bracket.fact (1,3,p) true) else []

theorem supportContactFacts_sound (H : CellPlacement N cell) {ec : ECCut} (he : ec.holds F) :
    AllHold (SFact.Holds F.cloud) (supportContactFacts cell ec) := by
  intro f hf
  unfold supportContactFacts at hf
  split_ifs at hf with e
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    apply Bracket.fact_intro
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [support_eh_center H he e 0,support_eh_center H he e 1,
      support_eh_center H he e 2,support_ehr H he e]
  · exact (List.not_mem_nil hf).elim

def supportInitial (cell : Cell) (ec : ECCut) : List SFact :=
  hexTriples.map (·.fact true) ++ centralIndices.flatMap hexCenterFacts ++
    edgeFacts hexEdges 9 ++ rightEdgeFacts cell ++ meshFacts 0 2 5 6 7 8 ++
    supportContactFacts cell ec

theorem supportInitial_sound (H : CellPlacement N cell) {ec : ECCut} (he : ec.holds F) :
    AllHold (SFact.Holds F.cloud) (supportInitial cell ec) := by
  have centers : AllHold (SFact.Holds F.cloud) (centralIndices.flatMap hexCenterFacts) := by
    intro f hf
    obtain ⟨i,-,hi⟩ := List.mem_flatMap.mp hf
    exact hexCenterFacts_sound H i f hi
  exact (((((hexTriples_sound H).append centers).append (hexRightFacts_sound H)).append
    (rightEdgeFacts_sound H)).append F.central_facts).append (supportContactFacts_sound H he)

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
