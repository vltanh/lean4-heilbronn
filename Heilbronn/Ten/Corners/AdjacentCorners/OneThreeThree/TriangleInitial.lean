module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.RayCatalogue

/-!
# The common sign hypotheses of the triangular-right tables
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

open Cover SignTrace

def pentagonTriples : List Bracket :=
  [(0,1,2), (0,1,3), (0,1,5), (0,2,3), (0,2,5),
    (0,3,5), (1,2,3), (1,2,5), (1,3,5), (2,3,5)]

def pentagonEdges : List (ℕ × ℕ) := [(0,1), (1,2), (2,3), (3,5), (5,0)]

def edgeFacts (edges : List (ℕ × ℕ)) (u : ℕ) : List SFact :=
  edges.map fun (a,b) => Bracket.fact (a,b,u) true

theorem edgeFacts_sound {P : ℕ → Point} (edges : List (ℕ × ℕ)) (u : ℕ)
    (h : ∀ e ∈ edges, 0 < sarea (P e.1) (P e.2) (P u)) :
    AllHold (SFact.Holds P) (edgeFacts edges u) := by
  intro f hf
  change f ∈ edges.map (fun (a,b) => Bracket.fact (a,b,u) true) at hf
  obtain ⟨⟨a,b⟩, hmem, rfl⟩ := List.mem_map.mp hf
  exact Bracket.fact_intro _ true (h (a,b) hmem)

def triangleEdges (a b c : ℕ) : List (ℕ × ℕ) := [(a,b),(b,c),(c,a)]

theorem triangleEdgeFacts_sound {P : ℕ → Point} {a b c u : ℕ} (h : InTriangle (P u) (P a) (P b) (P c)) :
    AllHold (SFact.Holds P) (edgeFacts (triangleEdges a b c) u) := by
  apply edgeFacts_sound
  intro e he
  simp only [triangleEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  exacts [h.1,h.2.1,h.2.2]

def centralIndices : List (Fin 3) := [0,1,2]

def centerLabel (i : Fin 3) : ℕ := 6 + i.val

theorem centerLabel_eq (F : Frame) (i : Fin 3) : F.cloud (centerLabel i) = F.center i := by
  fin_cases i <;> rfl

def centerFacts (i : Fin 3) : List SFact :=
  edgeFacts pentagonEdges (centerLabel i) ++ edgeFacts (triangleEdges 0 2 5) (centerLabel i) ++
    [Bracket.fact (2,centerLabel i,9) false, Bracket.fact (5,centerLabel i,9) true]

def triangleInitial : List SFact :=
  pentagonTriples.map (·.fact true) ++ centralIndices.flatMap centerFacts ++
    edgeFacts pentagonEdges 9 ++ edgeFacts (triangleEdges 2 3 5) 9 ++ meshFacts 0 2 5 6 7 8

variable {F : Frame}

theorem anchor_triangles (F : Frame) :
    AllHold (SFact.Holds F.cloud) (pentagonTriples.map (·.fact true)) := by
  have deh : 0 < sarea F.D F.E F.H := by
    rw [de_area]
    exact mul_pos (sub_pos.mpr F.left_lt) ((F.right_x 0).trans' F.bottom_pos)
  have dec : 0 < sarea F.D F.E F.C := by
    rw [d_e_c_formula]; exact sub_pos.mpr F.left_lt
  have dhc : 0 < sarea F.D F.H F.C := by
    rw [sarea_cycle F.C F.D F.H, F.top_area]
    exact sub_pos.mpr (F.dc_actual 7)
  have ebc : 0 < sarea F.E F.B F.C := by
    rw [e_b_c_formula]
    exact add_pos_of_pos_of_nonneg F.bottom_pos (mul_nonneg F.left_pos.le (sub_nonneg.mpr F.bottom_lt.le))
  have ehc : 0 < sarea F.E F.H F.C := by rw [sarea_swap₂₃]; exact neg_pos.mpr (ec_right F 0)
  have bhc : 0 < sarea F.B F.H F.C := by rw [sarea_cycle F.C F.B F.H]; exact F.right_ccw 0
  intro f hf
  change f ∈ pentagonTriples.map (·.fact true) at hf
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
  apply Bracket.fact_intro
  simp only [pentagonTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [F.d_e_b,deh,dec,db_right F 0,F.d_b_c_pos,dhc,eb_right F 0,ebc,ehc,bhc]

theorem central_initial (F : Frame) (i : Fin 3) :
    AllHold (SFact.Holds F.cloud) (centerFacts i) := by
  have tri : InTriangle (F.cloud (centerLabel i)) (F.cloud 0) (F.cloud 2) (F.cloud 5) :=
    centerLabel_eq F i ▸ F.center_sign i
  have edges : AllHold (SFact.Holds F.cloud) (edgeFacts pentagonEdges (centerLabel i)) := by
    apply edgeFacts_sound
    intro e he
    simp only [pentagonEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · rw [centerLabel_eq]; exact de_center F i
    · rw [centerLabel_eq]; exact eb_center F i
    · rw [centerLabel_eq]; exact br_center F i 0
    · rw [centerLabel_eq]; exact rc_center F i 0
    · exact tri.2.2
  have rays : AllHold (SFact.Holds F.cloud)
      [Bracket.fact (2, centerLabel i, 9) false, Bracket.fact (5, centerLabel i, 9) true] := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> apply Bracket.fact_intro
    · change sarea F.B (F.cloud (centerLabel i)) F.R < 0
      rw [centerLabel_eq, sarea_swap₂₃]
      exact neg_neg_of_pos (br_center F i 2)
    · change 0 < sarea F.C (F.cloud (centerLabel i)) F.R
      rw [centerLabel_eq, sarea_cycle F.R F.C (F.center i)]
      exact rc_center F i 2
  exact (edges.append (triangleEdgeFacts_sound tri)).append rays

theorem triangleInitial_sound (T : TriangleRight F) : AllHold (SFact.Holds F.cloud) triangleInitial := by
  have centers : AllHold (SFact.Holds F.cloud) (centralIndices.flatMap centerFacts) := by
    intro f hf
    obtain ⟨i,-,hi⟩ := List.mem_flatMap.mp hf
    exact central_initial F i f hi
  have pright : AllHold (SFact.Holds F.cloud) (edgeFacts pentagonEdges 9) := by
    apply edgeFacts_sound
    intro e he
    simp only [pentagonEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · change 0 < sarea F.D F.E F.R
      rw [de_area]
      exact mul_pos (sub_pos.mpr F.left_lt) ((F.right_x 2).trans' F.bottom_pos)
    · exact eb_right F 2
    · exact T.hull.r_inside.2.1
    · exact T.hull.r_inside.2.2
    · change 0 < sarea F.C F.D F.R
      rw [F.top_area]
      exact sub_pos.mpr (F.dc_actual 9)
  have rtri : InTriangle (F.cloud 9) (F.cloud 2) (F.cloud 3) (F.cloud 5) :=
    ⟨T.hull.r_inside.2.1,T.hull.r_inside.2.2,T.hull.r_inside.1⟩
  exact ((((anchor_triangles F).append centers).append pright).append (triangleEdgeFacts_sound rtri)).append F.central_facts

def triangleRefined (ec : ECCut) (dh : Fin 4) (upperR : Bool) : Bool :=
  decide (ec = .three) && ((dh == 1 && upperR) || dh == 2)

def triangleContactFacts (ec : ECCut) (dh : Fin 4) (upperR : Bool) : List SFact :=
  if triangleRefined ec dh upperR then [Bracket.fact (1,3,9) true] else []

theorem triangle_E3_ehr (T : TriangleRight F) (he : ECCut.holds F .three) :
    0 < sarea F.E F.H F.R := by
  have nz := F.cloud_nonzero 1 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change sarea F.E F.H F.R ≠ 0 at nz
  rcases nz.lt_or_gt with h | h
  · have tri : InTriangle F.R F.E F.B F.H := ⟨eb_right F 2, T.hull.r_inside.2.1,
      by rw [sarea_swap₁₂]; exact neg_pos.mpr h⟩
    have cost := F.fan_cost 1 2 7 9 tri
    change 3 * (93 / 1000 : ℝ) ≤ sarea F.E F.B F.H at cost
    rw [eb_area] at cost
    have H1 : F.H.1 ≤ 1 := (F.right_mem 0).2.1
    have p := mul_le_mul_of_nonneg_left (show F.H.1 - F.b ≤ (9/10 : ℝ) by
      linarith only [H1,(triangular_l_b_floor T).2]) F.left_pos.le
    have q := mul_le_mul_of_nonneg_right (triangle_E3_contact F he) (by norm_num : (0 : ℝ) ≤ 9/10)
    exfalso
    linarith only [p,q,cost,triangular_bk_cap T]
  · exact h

theorem triangleContactFacts_sound (T : TriangleRight F) {ec : ECCut} (he : ec.holds F)
    (dh : Fin 4) (sg : Bool) :
    AllHold (SFact.Holds F.cloud) (triangleContactFacts ec dh sg) := by
  intro f hf
  unfold triangleContactFacts at hf
  split_ifs at hf with b
  · obtain rfl := List.mem_singleton.mp hf
    have e : ec = .three := by
      simp only [triangleRefined, Bool.and_eq_true, decide_eq_true_eq] at b
      exact b.1
    exact Bracket.fact_intro _ true (triangle_E3_ehr T (e ▸ he))
  · exact (List.not_mem_nil hf).elim

def triangleRoot (ec : ECCut) (dh : Fin 4) (upperR : Bool) : List SFact :=
  triangleContactFacts ec dh upperR ++
    (ecFacts ec ++ drFacts 3 dh ++ [Bracket.fact (0,3,9) upperR] ++ triangleInitial)

theorem triangleRoots_complete (T : TriangleRight F) :
    ∃ ec : ECCut, ec ≠ .zero ∧ ec.holds F ∧ ∃ dh : Fin 4, ∃ sg : Bool,
      AllHold (SFact.Holds F.cloud) (triangleRoot ec dh sg) := by
  have cases : ∃ ec : ECCut, ec ≠ .zero ∧ ec.holds F := by
    rcases triangle_ec_cases T with h | h | h
    · exact ⟨.one,by decide,h⟩
    · exact ⟨.two,by decide,h⟩
    · exact ⟨.three,by decide,h⟩
  obtain ⟨ec,hec,ehold⟩ := cases
  obtain ⟨dh,dhhold⟩ := drFacts_exhaustive F (Or.inl rfl)
  have nz := F.cloud_nonzero 0 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have signs : ∃ sg : Bool, OrientHolds sg (Bracket.eval F.cloud (0,3,9)) := by
    rcases nz.lt_or_gt with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨sg,hsg⟩ := signs
  have sg' : AllHold (SFact.Holds F.cloud) [Bracket.fact (0,3,9) sg] := by
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact Bracket.fact_intro _ _ hsg
  exact ⟨ec,hec,ehold,dh,sg,(triangleContactFacts_sound T ehold dh sg).append
    ((((ecFacts_sound F ehold).append dhhold).append sg').append (triangleInitial_sound T))⟩

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
