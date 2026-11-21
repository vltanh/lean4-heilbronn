module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Bounds
public import Heilbronn.Ten.EightBoundary.LineCatalogue

/-! The seven actual exterior vertices and the three enclosed free points. -/

@[expose] public section

noncomputable section

namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace
open TwoLowerSideTop (coordinates physicalPoint)
open SidePairOppositeCentral (anchorSigns rightSigns leftSigns anchor_hull)
open Pentagon (hasSign hasSign_sound)
open EightBoundary (sarea_nonneg_of_hull)

def hullFacts : List SFact :=
  [Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,3) true,
   Bracket.fact (0,2,4) true,
   Bracket.fact (0,2,9) true,
   Bracket.fact (0,2,1) true,
   Bracket.fact (0,8,3) true,
   Bracket.fact (0,8,4) true,
   Bracket.fact (0,8,9) true,
   Bracket.fact (0,8,1) true,
   Bracket.fact (0,3,4) true,
   Bracket.fact (0,3,9) true,
   Bracket.fact (0,3,1) true,
   Bracket.fact (0,4,9) true,
   Bracket.fact (0,4,1) true,
   Bracket.fact (0,9,1) true,
   Bracket.fact (2,8,3) true,
   Bracket.fact (2,8,4) true,
   Bracket.fact (2,8,9) true,
   Bracket.fact (2,8,1) true,
   Bracket.fact (2,3,4) true,
   Bracket.fact (2,3,9) true,
   Bracket.fact (2,3,1) true,
   Bracket.fact (2,4,9) true,
   Bracket.fact (2,4,1) true,
   Bracket.fact (2,9,1) true,
   Bracket.fact (8,3,4) true,
   Bracket.fact (8,3,9) true,
   Bracket.fact (8,3,1) true,
   Bracket.fact (8,4,9) true,
   Bracket.fact (8,4,1) true,
   Bracket.fact (8,9,1) true,
   Bracket.fact (3,4,9) true,
   Bracket.fact (3,4,1) true,
   Bracket.fact (3,9,1) true,
   Bracket.fact (4,9,1) true]

def hullEdges : List (ℕ × ℕ) := [(0,2),(2,8),(8,3),(3,4),(4,9),(9,1),(1,0)]

def innerEdgeFacts (i : ℕ) : List SFact :=
  hullEdges.map (fun (a,b) => Bracket.fact (a,b,i) true)

def regionFacts : List SFact :=
  [Bracket.fact (1,2,5) false, Bracket.fact (1,2,6) true, Bracket.fact (1,4,6) false,
   Bracket.fact (2,3,6) true, Bracket.fact (1,2,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,6,7) true]

def initial : List SFact :=
  hullFacts ++ innerEdgeFacts 5 ++ innerEdgeFacts 6 ++ innerEdgeFacts 7 ++ regionFacts

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "X" => (![Y,Z,P,Q,R] : Fin 5 → Point)
local notation "O" => ((0,0) : Point)
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem Core.corner_legs (S : Core h c d f Y Z P Q R) (i : Fin 5) :
    sarea O H (X i) < 0 ∧ 0 < sarea O C (X i) := by
  have h := coord_clearance S.anchors S.square S.clearance i
  simp only [sarea]
  constructor <;> linarith only [h.1,h.2]

theorem Core.hull_signs (S : Core h c d f Y Z P Q R) : AllHold (SFact.Holds V) hullFacts := by
  have a := anchorSigns S.anchors
  have q : SidePairOppositeCentral.RightSigns h c d f Q := rightSigns S.anchors (S.square 3) S.rightQ
  have r : SidePairOppositeCentral.LeftSigns h c d f R := leftSigns S.anchors (S.square 4) S.leftR
  have legsQ : sarea O H Q < 0 ∧ 0 < sarea O C Q := S.corner_legs 3
  have legsR : sarea O H R < 0 ∧ 0 < sarea O C R := S.corner_legs 4
  have qs : Q ∈ unitSquare := S.square 3
  have rs : R ∈ unitSquare := S.square 4
  have qp := TwoLowerCentralSideTop.side_projection S.anchors S.right_witness
  have rp := TwoLowerCentralSideTop.side_projection (anchors_transpose S.anchors) S.left_witness
  have hqx : c < Q.1 := by linarith only [qp.1]
  have hqy : Q.2 < d := S.right_witness.below
  have hrx : R.1 < f := S.left_witness.below
  have hry : h < R.2 := by linarith only [(show (93/1000:ℝ) ≤ R.2-h from rp.1)]
  have hR := hrx.trans_le S.anchors.2.2.2.2.1
  have hD := hqy.trans_le S.anchors.2.1
  have qpos : 0 < Q.1 := (S.anchors.2.2.2.1.trans_le S.anchors.2.2.2.2.1).trans hqx
  have rpos : 0 < R.2 := (S.anchors.1.trans_le S.anchors.2.1).trans hry
  have hrd := S.anchors.2.1.trans_lt hry
  have hqf := S.anchors.2.2.2.2.1.trans_lt hqx
  have oQR : 0 < sarea O Q R := by
    simp only [sarea]
    nlinarith only [mul_pos (sub_pos.mpr (hR.trans hqx)) rpos,
      mul_nonneg rs.1 (sub_nonneg.mpr (hD.trans hry).le)]
  have cQR : 0 < sarea C Q R := by
    simp only [sarea]
    nlinarith only [mul_pos (sub_pos.mpr hqx) rpos,mul_nonneg qs.2.2.1 (sub_nonneg.mpr hR.le)]
  have dQR : 0 < sarea Q D R := by
    simp only [sarea]
    nlinarith only [mul_nonneg (sub_nonneg.mpr qs.2.1) (sub_nonneg.mpr hrd.le),
      mul_pos (sub_pos.mpr hqy) (sub_pos.mpr (hrx.trans (S.anchors.2.2.2.2.1.trans_lt S.anchors.2.2.2.2.2)))]
  have fQR : 0 < sarea F R Q := by
    simp only [sarea]
    nlinarith only [mul_pos (sub_pos.mpr hrx) (sub_pos.mpr (hqy.trans (S.anchors.2.1.trans_lt S.anchors.2.2.1))),
      mul_nonneg (sub_nonneg.mpr rs.2.2.2) (sub_nonneg.mpr hqf.le)]
  have hQR : 0 < sarea H Q R := by
    simp only [sarea]
    nlinarith only [mul_pos qpos (sub_pos.mpr hry),mul_nonneg rs.1 (sub_nonneg.mpr hD.le)]
  intro t ht
  simp only [hullFacts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Bracket.fact_intro (0,2,8) true
    change 0 < sarea O C Q
    exact legsQ.2
  · apply Bracket.fact_intro (0,2,3) true
    change 0 < sarea O C D
    exact a.ocd
  · apply Bracket.fact_intro (0,2,4) true
    change 0 < sarea O C F
    exact a.ocf
  · apply Bracket.fact_intro (0,2,9) true
    change 0 < sarea O C R
    exact legsR.2
  · apply Bracket.fact_intro (0,2,1) true
    change 0 < sarea O C H
    have e := a.ohc
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (0,8,3) true
    change 0 < sarea O Q D
    have e := q.od
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (0,8,4) true
    change 0 < sarea O Q F
    have e := q.of_
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (0,8,9) true
    change 0 < sarea O Q R
    exact oQR
  · apply Bracket.fact_intro (0,8,1) true
    change 0 < sarea O Q H
    have e := legsQ.1
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (0,3,4) true
    change 0 < sarea O D F
    exact a.odf
  · apply Bracket.fact_intro (0,3,9) true
    change 0 < sarea O D R
    exact r.od
  · apply Bracket.fact_intro (0,3,1) true
    change 0 < sarea O D H
    have e := a.ohd
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (0,4,9) true
    change 0 < sarea O F R
    exact r.of_
  · apply Bracket.fact_intro (0,4,1) true
    change 0 < sarea O F H
    have e := a.ohf
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (0,9,1) true
    change 0 < sarea O R H
    have e := legsR.1
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (2,8,3) true
    change 0 < sarea C Q D
    have e := q.cd
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (2,8,4) true
    change 0 < sarea C Q F
    have e := q.cf
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (2,8,9) true
    change 0 < sarea C Q R
    exact cQR
  · apply Bracket.fact_intro (2,8,1) true
    change 0 < sarea C Q H
    have e := q.hc
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (2,3,4) true
    change 0 < sarea C D F
    exact a.cdf
  · apply Bracket.fact_intro (2,3,9) true
    change 0 < sarea C D R
    exact r.cd
  · apply Bracket.fact_intro (2,3,1) true
    change 0 < sarea C D H
    have e := a.hcd
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (2,4,9) true
    change 0 < sarea C F R
    exact r.cf
  · apply Bracket.fact_intro (2,4,1) true
    change 0 < sarea C F H
    have e := a.hcf
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (2,9,1) true
    change 0 < sarea C R H
    have e := r.hc
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (8,3,4) true
    change 0 < sarea Q D F
    have e := q.df
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (8,3,9) true
    change 0 < sarea Q D R
    exact dQR
  · apply Bracket.fact_intro (8,3,1) true
    change 0 < sarea Q D H
    have e := q.hd
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (8,4,9) true
    change 0 < sarea Q F R
    have e := fQR
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (8,4,1) true
    change 0 < sarea Q F H
    have e := q.hf
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (8,9,1) true
    change 0 < sarea Q R H
    have e := hQR
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (3,4,9) true
    change 0 < sarea D F R
    exact r.df
  · apply Bracket.fact_intro (3,4,1) true
    change 0 < sarea D F H
    have e := a.hdf
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (3,9,1) true
    change 0 < sarea D R H
    have e := r.hd
    simp only [sarea] at e ⊢
    linarith only [e]
  · apply Bracket.fact_intro (4,9,1) true
    change 0 < sarea F R H
    have e := r.hf
    simp only [sarea] at e ⊢
    linarith only [e]

private theorem has_anchor_side : hullEdges.all (fun (a,b) => [0,1,2,3,4].all
    (fun i => i == a || i == b || hasSign hullFacts (a,b,i) true)) = true := by decide +kernel

private theorem edge_labels : hullEdges.all (fun (a,b) => decide (a < 10 ∧ b < 10 ∧ a ≠ b ∧
    (a < 5 ∨ 8 ≤ a) ∧ (b < 5 ∨ 8 ≤ b))) = true := by decide +kernel

theorem Core.interior_edges (S : Core h c d f Y Z P Q R) {i : ℕ} (hi : 5 ≤ i ∧ i ≤ 7)
    (hp : InCell h c d f (V i) .lower ∨ InCell h c d f (V i) .central)
    {a b : ℕ} (he : (a,b) ∈ hullEdges) : 0 < sarea (V a) (V b) (V i) := by
  have pos (j : ℕ) (hj : j ∈ [0,1,2,3,4]) : 0 ≤ sarea (V a) (V b) (V j) := by
    have hh := List.all_eq_true.mp (List.all_eq_true.mp has_anchor_side _ he) j hj
    simp only [Bool.or_eq_true,beq_iff_eq] at hh
    rcases hh with (rfl | rfl) | h
    · rw [sarea_self₁₃]
    · rw [sarea_self₂₃]
    · exact (hasSign_sound S.hull_signs h).le
  have ha : 0 ≤ sarea (V a) (V b) (V i) := sarea_nonneg_of_hull (anchor_hull S.anchors hp)
    (fun T hT => by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hT
      rcases hT with rfl | rfl | rfl | rfl | rfl
      · exact pos 0 (by decide)
      · exact pos 1 (by decide)
      · exact pos 2 (by decide)
      · exact pos 3 (by decide)
      · exact pos 4 (by decide))
  obtain ⟨fa,fb,ab,ei,ej⟩ := decide_eq_true_eq.mp (List.all_eq_true.mp edge_labels _ he)
  exact lt_of_le_of_ne ha (Ne.symm (S.domain.nonzero fa fb (by omega) ab (by omega) (by omega)))

theorem Core.interior_facts (S : Core h c d f Y Z P Q R) {i : ℕ} (hi : 5 ≤ i ∧ i ≤ 7)
    (hp : InCell h c d f (V i) .lower ∨ InCell h c d f (V i) .central) :
    AllHold (SFact.Holds V) (innerEdgeFacts i) := by
  intro t ht
  obtain ⟨⟨a,b⟩,he,rfl⟩ := List.mem_map.mp ht
  exact Bracket.fact_intro (a,b,i) true (S.interior_edges hi hp he)

theorem Core.region_facts (S : Core h c d f Y Z P Q R) : AllHold (SFact.Holds V) regionFacts := by
  have hfZ : sarea H F Z < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact S.centralZ.2.2.2
  have hfP : sarea H F P < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact S.centralP.2.2.2
  have hy : sarea H C Y < 0 := by rw [sarea_swap₁₂,neg_lt_zero]; exact S.lower.2.1
  intro t ht
  simp only [regionFacts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bracket.fact_intro _ _ hy
  · exact Bracket.fact_intro _ _ S.centralZ.1
  · exact Bracket.fact_intro _ _ hfZ
  · exact Bracket.fact_intro _ _ S.centralZ.2.1
  · exact Bracket.fact_intro _ _ S.centralP.1
  · exact Bracket.fact_intro _ _ hfP
  · exact Bracket.fact_intro _ _ S.centralP.2.1
  · exact Bracket.fact_intro _ _ S.radial

theorem Core.initial_signs (S : Core h c d f Y Z P Q R) : AllHold (SFact.Holds V) initial :=
  ((((S.hull_signs.append (S.interior_facts (i := 5) (by decide) (Or.inl S.lower))).append
    (S.interior_facts (i := 6) (by decide) (Or.inr S.centralZ))).append
    (S.interior_facts (i := 7) (by decide) (Or.inr S.centralP))).append S.region_facts)

end
end Heilbronn.Ten.OneCorner.LowerCentralBothSides
