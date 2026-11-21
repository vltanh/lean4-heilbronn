module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! The fixed sign and coordinate row `rpppmm` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpppmm

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

def assumptions : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) true, Bracket.fact (3,5,6) false, Bracket.fact (0,4,6) false]

def starting : List SFact := assumptions ++ startingSigns

def initialStep0 : List (Plucker × SFact) :=
  [(⟨0,2,4,5,6⟩, Bracket.fact (0,5,6) false),
    (⟨0,2,4,7,8⟩, Bracket.fact (0,7,8) false),
    (⟨0,2,4,7,9⟩, Bracket.fact (0,7,9) false),
    (⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false),
    (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨2,0,4,7,8⟩, Bracket.fact (2,7,8) false),
    (⟨2,0,4,7,9⟩, Bracket.fact (2,7,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false),
    (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨3,0,4,7,8⟩, Bracket.fact (3,7,8) false),
    (⟨3,0,4,7,9⟩, Bracket.fact (3,7,9) false),
    (⟨4,0,2,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,0,2,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,0,2,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,2,3,6⟩, Bracket.fact (5,2,6) true),
    (⟨5,0,4,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨5,0,4,7,8⟩, Bracket.fact (5,7,8) false),
    (⟨5,0,4,7,9⟩, Bracket.fact (5,7,9) false),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨1,0,4,7,8⟩, Bracket.fact (1,7,8) false),
    (⟨1,0,4,7,9⟩, Bracket.fact (1,7,9) false)]

def initialStep0Signs : List SFact := (applyTrace starting initialStep0).getD []

theorem initialStep0_checked : applyTrace starting initialStep0 = some initialStep0Signs := by
  decide +kernel

def derived : List SFact := initialStep0Signs

theorem signs_hold (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) derived := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := applyTrace_sound hs0 initialStep0_checked
  exact hs1

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]

def factor1 : Polynomial := [(-1,[0, 1]), (1,[1, 5]), ((-93/1000),[])]

def factor2 : Polynomial := [(1,[0]), (-1,[7]), (-1,[0, 6]), (1,[3, 6]), ((-93/1000),[])]

def factor3 : Polynomial := [(-1,[0, 4]), (1,[4, 5]), ((-93/1000),[])]

def factor4 : Polynomial := [(-1,[0, 10]), (1,[10, 13]), (1,[0, 12]), (-1,[11, 12]), ((-93/1000),[])]

def factor5 : Polynomial := [(-1,[1, 7]), (1,[2, 7]), ((-93/1000),[])]

def factor6 : Polynomial := [(-1,[1, 11]), (1,[2, 11]), ((-93/1000),[])]

def factor7 : Polynomial := [(1,[7]), (-1,[1, 7]), (1,[1, 3]), (-1,[3, 6]), ((-93/1000),[])]

def factor8 : Polynomial := [(-1,[1]), (1,[6]), (1,[1, 7]), (-1,[4, 7]), ((-93/1000),[])]

def factor9 : Polynomial := [(1,[7]), (-1,[2, 7]), (1,[2, 3]), (-1,[3, 6]), ((-93/1000),[])]

def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (-1,[2, 3]), (1,[3, 10]), ((-279/1000),[])]

def factor11 : Polynomial := [(-1,[13]), (1,[2, 13]), (-1,[2, 3]), (1,[3, 12]), ((-93/1000),[])]

def factor12 : Polynomial := [(-1,[2]), (1,[6]), (1,[2, 7]), (-1,[4, 7]), ((-93/1000),[])]

def factor13 : Polynomial := [(1,[8]), (1,[9]), (1,[3, 4]), (-1,[4, 9]), (-1,[3, 8]), ((-1093/1000),[])]

def factor14 : Polynomial := [(1,[7]), (-1,[11]), (-1,[3, 6]), (1,[6, 11]), (1,[3, 10]), (-1,[7, 10]), ((-279/1000),[])]

def factor15 : Polynomial := [(1,[9]), (-1,[11]), (-1,[3, 8]), (1,[8, 11]), (1,[3, 10]), (-1,[9, 10]), ((-93/1000),[])]

def factor16 : Polynomial := [(-1,[11]), (1,[13]), (1,[3, 10]), (-1,[10, 13]), (-1,[3, 12]), (1,[11, 12]), ((-93/1000),[])]

def factor17 : Polynomial := [(1,[8]), (-1,[4, 9]), (1,[4, 5]), (-1,[5, 8]), ((-93/1000),[])]

def factor18 : Polynomial := [(-1,[6, 13]), (-1,[7, 10]), (1,[10, 13]), (1,[7, 12]), (1,[6, 11]), (-1,[11, 12]), ((-93/1000),[])]

def factor19 : Polynomial := [(5,[0]), (-5,[11]), (3,[0, 10]), (-11,[10, 13]), (-11,[0, 12]), (11,[11, 12]), (3,[0, 2]), (-3,[2, 11]), (5,[3, 10])]

def factor20 : Polynomial := [(5,[5]), (3,[11]), (-11,[13]), (11,[3, 12]), (-11,[5, 12]), (3,[2, 5]), (-3,[2, 3]), (-3,[3, 10]), (3,[5, 10])]

def factor21 : Polynomial := [(1,[5]), (-1,[3])]

def factor22 : Polynomial := [(1,[3]), (-1,[3, 1]), ((-347/500),[])]

def factor23 : Polynomial := [(1,[5, 2]), ((-93/250),[])]

def factor24 : Polynomial := [((907/1000),[]), (-1,[3]), (-1,[4]), (1,[3, 4])]

def factor25 : Polynomial := [(11,[12]), (-5,[2]), (-3,[10]), (-3,[])]

def factor26 : Polynomial := [(-11,[13]), (5,[3]), (3,[11])]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]

theorem factor0_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor0.eval z := by
  have hb := p.signed_clearance 0 2 3 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,3)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor0,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor1_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor1.eval z := by
  have hb := p.signed_clearance 0 2 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor1,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor2_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor2.eval z := by
  have hb := p.signed_clearance 0 4 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor2,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor3_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor3.eval z := by
  have hb := p.signed_clearance 0 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,5,1)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor3,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor4_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor4.eval z := by
  have hb := p.signed_clearance 0 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor4,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor5_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor5.eval z := by
  have hb := p.signed_clearance 2 3 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor5,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor6_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor6.eval z := by
  have hb := p.signed_clearance 2 3 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor6,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor7_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor7.eval z := by
  have hb := p.signed_clearance 2 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor7,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor8_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor8.eval z := by
  have hb := p.signed_clearance 2 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,5,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor8,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor9_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor9.eval z := by
  have hb := p.signed_clearance 3 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor9,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor10_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor10.eval z := by
  have hb := p.one_cost 3 8 4 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
  norm_num [factor10,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor11_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor11.eval z := by
  have hb := p.signed_clearance 3 4 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor11,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor12_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor12.eval z := by
  have hb := p.signed_clearance 3 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,5,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor12,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor13_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor13.eval z := by
  have hb := p.signed_clearance 4 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor13,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor14_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor14.eval z := by
  have hb := p.one_cost 4 6 8 9 (by decide) (triangleTests_sound (a := 4) (b := 6) (c := 8) (x := 9) hs (by decide +kernel))
  norm_num [factor14,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor15_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor15.eval z := by
  have hb := p.signed_clearance 4 7 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor15,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor16_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor16.eval z := by
  have hb := p.signed_clearance 4 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor16,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor17_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor17.eval z := by
  have hb := p.signed_clearance 5 1 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor17,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor18_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor18.eval z := by
  have hb := p.signed_clearance 6 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor18,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor19_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor19.eval z := by
  have hb := (p.barycentric_line (V 0) (V 8)).2
  change 11*sarea (V 0) (V 8) (V 9) ≤ max (3*sarea (V 0) (V 8) (V 3)) (5*sarea (V 0) (V 8) (V 3)) + max (3*sarea (V 0) (V 8) (V 4)) (5*sarea (V 0) (V 8) (V 4)) + max (3*sarea (V 0) (V 8) (V 8)) (5*sarea (V 0) (V 8) (V 8)) at hb
  have hcC : 5*Bracket.eval W (0,8,3) ≤ 3*Bracket.eval W (0,8,3) := by
    have hd : Bracket.eval W (0,8,3) < 0 := (show OrientHolds false (Bracket.eval W (0,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 0) (V 8) (V 3) ≤ 3*sarea (V 0) (V 8) (V 3) at hcC
  have hcE : 3*Bracket.eval W (0,8,4) ≤ 5*Bracket.eval W (0,8,4) := by
    have hd : 0 < Bracket.eval W (0,8,4) := (show OrientHolds true (Bracket.eval W (0,8,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 3*sarea (V 0) (V 8) (V 4) ≤ 5*sarea (V 0) (V 8) (V 4) at hcE
  simp only [sarea_self₂₃, mul_zero, max_self, max_eq_left hcC, max_eq_right hcE] at hb
  norm_num [factor19,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor20_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor20.eval z := by
  have hb := (p.barycentric_line (V 4) (V 1)).1
  change min (3*sarea (V 4) (V 1) (V 3)) (5*sarea (V 4) (V 1) (V 3)) + min (3*sarea (V 4) (V 1) (V 4)) (5*sarea (V 4) (V 1) (V 4)) + min (3*sarea (V 4) (V 1) (V 8)) (5*sarea (V 4) (V 1) (V 8)) ≤ 11*sarea (V 4) (V 1) (V 9) at hb
  have hcC : 3*Bracket.eval W (4,1,3) ≤ 5*Bracket.eval W (4,1,3) := by
    have hd : 0 < Bracket.eval W (4,1,3) := (show OrientHolds true (Bracket.eval W (4,1,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 3*sarea (V 4) (V 1) (V 3) ≤ 5*sarea (V 4) (V 1) (V 3) at hcC
  have hcR : 3*Bracket.eval W (4,1,8) ≤ 5*Bracket.eval W (4,1,8) := by
    have hd : 0 < Bracket.eval W (4,1,8) := (show OrientHolds true (Bracket.eval W (4,1,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 3*sarea (V 4) (V 1) (V 8) ≤ 5*sarea (V 4) (V 1) (V 8) at hcR
  simp only [sarea_self₁₃, mul_zero, min_self, min_eq_left hcC, min_eq_left hcR] at hb
  norm_num [factor20,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor21_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor21.eval z := by
  have hb := p.anchors.2.2.2.2.2.2.2.1
  norm_num [factor21,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor22_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor22.eval z := by
  have hb := p.side_support
  norm_num [factor22,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor23_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor23.eval z := by
  have hb := p.lower_diagonal_area
  norm_num [factor23,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor24_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor24.eval z := by
  have hb := p.top_budget
  norm_num [factor24,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor25_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor25.eval z := by
  have hb := p.inner_coordinates.1
  norm_num [factor25,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor26_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor26.eval z := by
  have hb := p.inner_coordinates.2.2.2
  norm_num [factor26,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factors_nonneg (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) derived) :
    ∀ F ∈ factors, 0 ≤ F.eval z := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg p hs, factor1_nonneg p hs, factor2_nonneg p hs, factor3_nonneg p hs, factor4_nonneg p hs, factor5_nonneg p hs, factor6_nonneg p hs, factor7_nonneg p hs, factor8_nonneg p hs, factor9_nonneg p hs, factor10_nonneg p hs, factor11_nonneg p hs, factor12_nonneg p hs, factor13_nonneg p hs, factor14_nonneg p hs, factor15_nonneg p hs, factor16_nonneg p hs, factor17_nonneg p hs, factor18_nonneg p hs, factor19_nonneg p hs, factor20_nonneg p hs, factor21_nonneg p, factor22_nonneg p, factor23_nonneg p, factor24_nonneg p, factor25_nonneg p, factor26_nonneg p,List.forall_mem_nil _⟩

def box0 : Box := [((30/163),(119579/203000)), ((113977/1000000),(203/897)), ((93/250),(606561/1000000)), ((6940/8963),(895037/1000000)), ((113977/1000000),(1189441/2023000)), ((6940/8963),1), ((132469/500000),(605469/1000000)), ((18787/100000),(387681/500000)), ((263009/500000),(220091/250000)), ((879257/1000000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((381/550),(9827/11000)), ((277049/1000000),(458691/863500))]

def cuts0 : List Cut := [⟨1,1,true,(113977/1000000)⟩, ⟨2,7,false,(387681/500000)⟩, ⟨3,4,true,(113977/1000000)⟩, ⟨4,13,true,(277049/1000000)⟩, ⟨5,7,true,(18787/100000)⟩, ⟨6,11,true,(18787/100000)⟩, ⟨7,6,false,(881113/1000000)⟩, ⟨8,6,true,(206977/1000000)⟩, ⟨9,6,false,(880757/1000000)⟩, ⟨10,2,false,(606561/1000000)⟩, ⟨12,6,true,(132469/500000)⟩, ⟨13,3,false,(895037/1000000)⟩, ⟨13,8,true,(263009/500000)⟩, ⟨13,9,true,(879257/1000000)⟩, ⟨14,6,false,(605469/1000000)⟩, ⟨15,8,false,(220091/250000)⟩]

theorem cuts0_checked : refineBox factors initialBox cuts0 = some box0 := by
  decide +kernel

def box1 : Box := [((118/625),(127673/250000)), ((126369/1000000),(112307/500000)), ((402277/1000000),(606561/1000000)), ((31331/40000),(895037/1000000)), ((126369/1000000),(114177/200000)), ((6940/8963),(184947/200000)), ((132469/500000),(605469/1000000)), ((24209/125000),(650401/1000000)), ((263009/500000),(220091/250000)), ((879257/1000000),1), ((23/25),1), ((24209/125000),(71079/157000)), ((706489/1000000),(86849/100000)), ((314389/1000000),(132577/250000))]

def cuts1 : List Cut := [⟨16,12,false,(86849/100000)⟩, ⟨17,5,false,(184947/200000)⟩, ⟨18,13,true,(314389/1000000)⟩, ⟨22,1,false,(112307/500000)⟩, ⟨22,3,true,(31331/40000)⟩, ⟨23,2,true,(402277/1000000)⟩, ⟨24,4,false,(114177/200000)⟩, ⟨25,12,true,(706489/1000000)⟩, ⟨26,13,false,(132577/250000)⟩, ⟨0,0,true,(118/625)⟩, ⟨1,0,false,(127673/250000)⟩, ⟨1,1,true,(126369/1000000)⟩, ⟨2,7,false,(650401/1000000)⟩, ⟨3,4,true,(126369/1000000)⟩, ⟨5,7,true,(24209/125000)⟩, ⟨6,11,true,(24209/125000)⟩]

theorem cuts1_checked : refineBox factors box0 cuts1 = some box1 := by
  decide +kernel

def box2 : Box := [((118/625),(127673/250000)), ((126369/1000000),(112307/500000)), ((402277/1000000),(120441/200000)), ((31331/40000),(438329/500000)), ((126369/1000000),(451249/1000000)), ((31331/40000),(889861/1000000)), ((157913/500000),(1183/2000)), ((24209/125000),(650401/1000000)), ((138871/250000),(878281/1000000)), ((183881/200000),1), ((23/25),1), ((24209/125000),(214133/500000)), ((358069/500000),(431917/500000)), ((164801/500000),(520263/1000000))]

def cuts2 : List Cut := [⟨10,2,false,(120441/200000)⟩, ⟨10,11,false,(214133/500000)⟩, ⟨11,12,true,(358069/500000)⟩, ⟨12,6,true,(157913/500000)⟩, ⟨13,3,false,(438329/500000)⟩, ⟨13,4,false,(451249/1000000)⟩, ⟨13,8,true,(138871/250000)⟩, ⟨13,9,true,(183881/200000)⟩, ⟨14,6,false,(1183/2000)⟩, ⟨15,8,false,(878281/1000000)⟩, ⟨16,12,false,(431917/500000)⟩, ⟨17,5,false,(889861/1000000)⟩, ⟨18,13,true,(164801/500000)⟩, ⟨19,13,false,(66217/125000)⟩, ⟨20,13,false,(520263/1000000)⟩, ⟨21,5,true,(31331/40000)⟩]

theorem cuts2_checked : refineBox factors box1 cuts2 = some box2 := by
  decide +kernel

def box3 : Box := [((39089/200000),(221757/500000)), ((5357/40000),(104179/500000)), ((209021/500000),(147133/250000)), ((158877/200000),(438329/500000)), ((5357/40000),(451249/1000000)), ((31331/40000),(889861/1000000)), ((157913/500000),(1183/2000)), ((225317/1000000),(606719/1000000)), ((138871/250000),(878281/1000000)), ((183881/200000),1), ((23/25),1), ((198599/1000000),(198621/500000)), ((46433/62500),(431917/500000)), ((164801/500000),(255867/500000))]

def cuts3 : List Cut := [⟨22,1,false,(104179/500000)⟩, ⟨22,3,true,(158877/200000)⟩, ⟨23,2,true,(209021/500000)⟩, ⟨26,13,false,(515281/1000000)⟩, ⟨0,0,true,(39089/200000)⟩, ⟨1,0,false,(221757/500000)⟩, ⟨1,1,true,(5357/40000)⟩, ⟨2,7,false,(606719/1000000)⟩, ⟨3,4,true,(5357/40000)⟩, ⟨5,7,true,(198599/1000000)⟩, ⟨6,11,true,(198599/1000000)⟩, ⟨7,7,true,(225317/1000000)⟩, ⟨10,2,false,(147133/250000)⟩, ⟨10,11,false,(198621/500000)⟩, ⟨11,12,true,(46433/62500)⟩, ⟨11,13,false,(255867/500000)⟩]

theorem cuts3_checked : refineBox factors box2 cuts3 = some box3 := by
  decide +kernel

def box4 : Box := [((39089/200000),(221757/500000)), ((5357/40000),(3233/15625)), ((52401/125000),(147133/250000)), ((200329/250000),(43753/50000)), ((5357/40000),(21299/50000)), ((158877/200000),(443693/500000)), ((169331/500000),(14689/25000)), ((225317/1000000),(606719/1000000)), ((293113/500000),(54831/62500)), ((930663/1000000),1), ((23/25),1), ((198599/1000000),(198621/500000)), ((46433/62500),(21563/25000)), ((344777/1000000),(253047/500000))]

def cuts4 : List Cut := [⟨12,6,true,(169331/500000)⟩, ⟨13,3,false,(43753/50000)⟩, ⟨13,4,false,(21299/50000)⟩, ⟨13,8,true,(293113/500000)⟩, ⟨13,9,true,(930663/1000000)⟩, ⟨14,6,false,(14689/25000)⟩, ⟨15,8,false,(54831/62500)⟩, ⟨16,12,false,(21563/25000)⟩, ⟨17,5,false,(443693/500000)⟩, ⟨18,13,true,(344777/1000000)⟩, ⟨20,13,false,(102009/200000)⟩, ⟨21,5,true,(158877/200000)⟩, ⟨22,1,false,(3233/15625)⟩, ⟨22,3,true,(200329/250000)⟩, ⟨23,2,true,(52401/125000)⟩, ⟨26,13,false,(253047/500000)⟩]

theorem cuts4_checked : refineBox factors box3 cuts4 = some box4 := by
  decide +kernel

def box5 : Box := [((51143/250000),(2737/6250)), ((136201/1000000),(3233/15625)), ((52401/125000),(291623/500000)), ((200329/250000),(874511/1000000)), ((136201/1000000),(409217/1000000)), ((158877/200000),(443693/500000)), ((21369/62500),(72863/125000)), ((12519/50000),(300883/500000)), ((15107/25000),(54831/62500)), ((937203/1000000),1), ((23/25),1), ((205601/1000000),(197341/500000)), ((9429/12500),(21563/25000)), ((344777/1000000),(253047/500000))]

def cuts5 : List Cut := [⟨0,0,true,(51143/250000)⟩, ⟨1,0,false,(2737/6250)⟩, ⟨1,1,true,(136201/1000000)⟩, ⟨2,7,false,(300883/500000)⟩, ⟨3,4,true,(136201/1000000)⟩, ⟨6,11,true,(205601/1000000)⟩, ⟨7,7,true,(12519/50000)⟩, ⟨10,2,false,(291623/500000)⟩, ⟨10,11,false,(197341/500000)⟩, ⟨11,12,true,(9429/12500)⟩, ⟨12,6,true,(21369/62500)⟩, ⟨13,3,false,(874511/1000000)⟩, ⟨13,4,false,(409217/1000000)⟩, ⟨13,8,true,(15107/25000)⟩, ⟨13,9,true,(937203/1000000)⟩, ⟨14,6,false,(72863/125000)⟩]

theorem cuts5_checked : refineBox factors box4 cuts5 = some box5 := by
  decide +kernel

def box6 : Box := [((6501/31250),(217649/500000)), ((27441/200000),(103207/500000)), ((13123/31250),(291623/500000)), ((803427/1000000),(874511/1000000)), ((27441/200000),(409217/1000000)), ((200329/250000),(110731/125000)), ((21369/62500),(72863/125000)), ((254359/1000000),(299159/500000)), ((15107/25000),(875977/1000000)), ((937203/1000000),1), ((23/25),1), ((208501/1000000),(197341/500000)), ((9429/12500),(107621/125000)), ((356377/1000000),(252573/500000))]

def cuts6 : List Cut := [⟨15,8,false,(875977/1000000)⟩, ⟨16,12,false,(107621/125000)⟩, ⟨17,5,false,(110731/125000)⟩, ⟨18,13,true,(356377/1000000)⟩, ⟨21,5,true,(200329/250000)⟩, ⟨22,1,false,(103207/500000)⟩, ⟨22,3,true,(803427/1000000)⟩, ⟨23,2,true,(13123/31250)⟩, ⟨26,13,false,(252573/500000)⟩, ⟨0,0,true,(6501/31250)⟩, ⟨1,0,false,(217649/500000)⟩, ⟨1,1,true,(27441/200000)⟩, ⟨2,7,false,(299159/500000)⟩, ⟨3,4,true,(27441/200000)⟩, ⟨6,11,true,(208501/1000000)⟩, ⟨7,7,true,(254359/1000000)⟩]

theorem cuts6_checked : refineBox factors box5 cuts6 = some box6 := by
  decide +kernel

def box7 : Box := [((6501/31250),(217649/500000)), ((27441/200000),(25757/125000)), ((13123/31250),(18159/31250)), ((803427/1000000),(218529/250000)), ((27441/200000),(402871/1000000)), ((803427/1000000),(885269/1000000)), ((85943/250000),(580839/1000000)), ((254359/1000000),(299159/500000)), ((610311/1000000),(87541/100000)), ((58717/62500),1), ((23/25),1), ((208501/1000000),(39353/100000)), ((381333/500000),(21507/25000)), ((359983/1000000),(252289/500000))]

def cuts7 : List Cut := [⟨10,2,false,(18159/31250)⟩, ⟨10,11,false,(39353/100000)⟩, ⟨11,12,true,(381333/500000)⟩, ⟨11,13,false,(252289/500000)⟩, ⟨12,6,true,(85943/250000)⟩, ⟨13,3,false,(218529/250000)⟩, ⟨13,4,false,(402871/1000000)⟩, ⟨13,8,true,(610311/1000000)⟩, ⟨13,9,true,(58717/62500)⟩, ⟨14,6,false,(580839/1000000)⟩, ⟨15,8,false,(87541/100000)⟩, ⟨16,12,false,(21507/25000)⟩, ⟨17,5,false,(885269/1000000)⟩, ⟨18,13,true,(359983/1000000)⟩, ⟨21,5,true,(803427/1000000)⟩, ⟨22,1,false,(25757/125000)⟩]

theorem cuts7_checked : refineBox factors box6 cuts7 = some box7 := by
  decide +kernel

def box8 : Box := [((104757/500000),(27121/62500)), ((137623/1000000),(25757/125000)), ((420211/1000000),(23203/40000)), ((402181/500000),(218487/250000)), ((137623/1000000),(400043/1000000)), ((803427/1000000),(885269/1000000)), ((43077/125000),(580839/1000000)), ((256659/1000000),(59661/100000)), ((610311/1000000),(87541/100000)), ((58717/62500),1), ((23/25),1), ((13107/62500),(392907/1000000)), ((6123/8000),(21507/25000)), ((359983/1000000),(100613/200000))]

def cuts8 : List Cut := [⟨22,3,true,(402181/500000)⟩, ⟨23,2,true,(420211/1000000)⟩, ⟨0,0,true,(104757/500000)⟩, ⟨1,0,false,(27121/62500)⟩, ⟨1,1,true,(137623/1000000)⟩, ⟨2,7,false,(59661/100000)⟩, ⟨3,4,true,(137623/1000000)⟩, ⟨6,11,true,(13107/62500)⟩, ⟨7,7,true,(256659/1000000)⟩, ⟨10,2,false,(23203/40000)⟩, ⟨10,11,false,(392907/1000000)⟩, ⟨11,12,true,(6123/8000)⟩, ⟨11,13,false,(100613/200000)⟩, ⟨12,6,true,(43077/125000)⟩, ⟨13,3,false,(218487/250000)⟩, ⟨13,4,false,(400043/1000000)⟩]

theorem cuts8_checked : refineBox factors box7 cuts8 = some box8 := by
  decide +kernel

def box9 : Box := [((13137/62500),(108337/250000)), ((137813/1000000),(205903/1000000)), ((420331/1000000),(23203/40000)), ((50297/62500),(218487/250000)), ((137813/1000000),(400043/1000000)), ((402181/500000),(110627/125000)), ((43077/125000),(579969/1000000)), ((256659/1000000),(595883/1000000)), ((61299/100000),(218793/250000)), ((940467/1000000),1), ((23/25),1), ((13107/62500),(392907/1000000)), ((6123/8000),(85999/100000)), ((180821/500000),(100613/200000))]

def cuts9 : List Cut := [⟨13,8,true,(61299/100000)⟩, ⟨13,9,true,(940467/1000000)⟩, ⟨14,6,false,(579969/1000000)⟩, ⟨15,8,false,(218793/250000)⟩, ⟨16,12,false,(85999/100000)⟩, ⟨17,5,false,(110627/125000)⟩, ⟨18,13,true,(180821/500000)⟩, ⟨21,5,true,(402181/500000)⟩, ⟨22,1,false,(205903/1000000)⟩, ⟨22,3,true,(50297/62500)⟩, ⟨23,2,true,(420331/1000000)⟩, ⟨0,0,true,(13137/62500)⟩, ⟨1,0,false,(108337/250000)⟩, ⟨1,1,true,(137813/1000000)⟩, ⟨2,7,false,(595883/1000000)⟩, ⟨3,4,true,(137813/1000000)⟩]

theorem cuts9_checked : refineBox factors box8 cuts9 = some box9 := by
  decide +kernel

def box10 : Box := [((13137/62500),(108337/250000)), ((137813/1000000),(205903/1000000)), ((420331/1000000),(72451/125000)), ((50297/62500),(6991/8000)), ((137813/1000000),(79771/200000)), ((402181/500000),(442453/500000)), ((344983/1000000),(289781/500000)), ((32211/125000),(595883/1000000)), ((61413/100000),(875059/1000000)), ((188177/200000),1), ((23/25),1), ((105141/500000),(392639/1000000)), ((766613/1000000),(429927/500000)), ((72481/200000),(62803/125000))]

def cuts10 : List Cut := [⟨6,11,true,(105141/500000)⟩, ⟨7,7,true,(32211/125000)⟩, ⟨10,2,false,(72451/125000)⟩, ⟨10,11,false,(392639/1000000)⟩, ⟨11,12,true,(766613/1000000)⟩, ⟨11,13,false,(62803/125000)⟩, ⟨12,6,true,(344983/1000000)⟩, ⟨13,3,false,(6991/8000)⟩, ⟨13,4,false,(79771/200000)⟩, ⟨13,8,true,(61413/100000)⟩, ⟨13,9,true,(188177/200000)⟩, ⟨14,6,false,(289781/500000)⟩, ⟨15,8,false,(875059/1000000)⟩, ⟨16,12,false,(429927/500000)⟩, ⟨17,5,false,(442453/500000)⟩, ⟨18,13,true,(72481/200000)⟩]

theorem cuts10_checked : refineBox factors box9 cuts10 = some box10 := by
  decide +kernel

def box11 : Box := [((26313/125000),(433093/1000000)), ((137899/1000000),(205837/1000000)), ((420383/1000000),(144681/250000)), ((804929/1000000),(6991/8000)), ((137899/1000000),(79771/200000)), ((50297/62500),(442453/500000)), ((344983/1000000),(289781/500000)), ((32267/125000),(297777/500000)), ((61413/100000),(875059/1000000)), ((188177/200000),1), ((23/25),1), ((42109/200000),(392523/1000000)), ((383589/500000),(429927/500000)), ((72481/200000),(50213/100000))]

def cuts11 : List Cut := [⟨21,5,true,(50297/62500)⟩, ⟨22,1,false,(205837/1000000)⟩, ⟨22,3,true,(804929/1000000)⟩, ⟨23,2,true,(420383/1000000)⟩, ⟨0,0,true,(26313/125000)⟩, ⟨1,0,false,(433093/1000000)⟩, ⟨1,1,true,(137899/1000000)⟩, ⟨2,7,false,(297777/500000)⟩, ⟨3,4,true,(137899/1000000)⟩, ⟨6,11,true,(42109/200000)⟩, ⟨7,7,true,(32267/125000)⟩, ⟨10,2,false,(115879/200000)⟩, ⟨10,11,false,(392523/1000000)⟩, ⟨11,2,false,(144681/250000)⟩, ⟨11,12,true,(383589/500000)⟩, ⟨11,13,false,(50213/100000)⟩]

theorem cuts11_checked : refineBox factors box10 cuts11 = some box11 := by
  decide +kernel

def box12 : Box := [((26371/125000),(17319/40000)), ((137899/1000000),(102903/500000)), ((420407/1000000),(144681/250000)), ((80501/100000),(873841/1000000)), ((137899/1000000),(39831/100000)), ((804929/1000000),(110607/125000)), ((86287/250000),(289687/500000)), ((32267/125000),(297777/500000)), ((76831/125000),(13672/15625)), ((37643/40000),1), ((23/25),1), ((42109/200000),(392523/1000000)), ((383589/500000),(53737/62500)), ((362751/1000000),(50213/100000))]

def cuts12 : List Cut := [⟨12,6,true,(86287/250000)⟩, ⟨13,3,false,(873841/1000000)⟩, ⟨13,4,false,(39831/100000)⟩, ⟨13,8,true,(76831/125000)⟩, ⟨13,9,true,(37643/40000)⟩, ⟨14,6,false,(289687/500000)⟩, ⟨15,8,false,(13672/15625)⟩, ⟨16,12,false,(53737/62500)⟩, ⟨17,5,false,(110607/125000)⟩, ⟨18,13,true,(362751/1000000)⟩, ⟨21,5,true,(804929/1000000)⟩, ⟨22,1,false,(102903/500000)⟩, ⟨22,3,true,(80501/100000)⟩, ⟨23,2,true,(420407/1000000)⟩, ⟨0,0,true,(26371/125000)⟩, ⟨1,0,false,(17319/40000)⟩]

theorem cuts12_checked : refineBox factors box11 cuts12 = some box12 := by
  decide +kernel

def box13 : Box := [((26371/125000),(17319/40000)), ((27601/200000),(102903/500000)), ((420407/1000000),(289157/500000)), ((80501/100000),(436907/500000)), ((27601/200000),(398061/1000000)), ((804929/1000000),(110607/125000)), ((21579/62500),(36191/62500)), ((258339/1000000),(297701/500000)), ((76869/125000),(874917/1000000)), ((941173/1000000),1), ((23/25),1), ((105509/500000),(392469/1000000)), ((153487/200000),(53737/62500)), ((362751/1000000),(100399/200000))]

def cuts13 : List Cut := [⟨1,1,true,(27601/200000)⟩, ⟨2,7,false,(297701/500000)⟩, ⟨3,4,true,(27601/200000)⟩, ⟨6,11,true,(105509/500000)⟩, ⟨7,7,true,(258339/1000000)⟩, ⟨10,11,false,(392469/1000000)⟩, ⟨11,2,false,(289157/500000)⟩, ⟨11,12,true,(153487/200000)⟩, ⟨11,13,false,(100399/200000)⟩, ⟨12,6,true,(21579/62500)⟩, ⟨13,3,false,(436907/500000)⟩, ⟨13,4,false,(398061/1000000)⟩, ⟨13,8,true,(76869/125000)⟩, ⟨13,9,true,(941173/1000000)⟩, ⟨14,6,false,(36191/62500)⟩, ⟨15,8,false,(874917/1000000)⟩]

theorem cuts13_checked : refineBox factors box12 cuts13 = some box13 := by
  decide +kernel

def box14 : Box := [((42243/200000),(432879/1000000)), ((8629/62500),(205781/1000000)), ((210213/500000),(577747/1000000)), ((805109/1000000),(436907/500000)), ((8629/62500),(398061/1000000)), ((80501/100000),(176963/200000)), ((21579/62500),(36191/62500)), ((258491/1000000),(297603/500000)), ((76869/125000),(874917/1000000)), ((941173/1000000),1), ((23/25),1), ((211243/1000000),(196213/500000)), ((153487/200000),(429843/500000)), ((363201/1000000),(100399/200000))]

def cuts14 : List Cut := [⟨16,12,false,(429843/500000)⟩, ⟨17,5,false,(176963/200000)⟩, ⟨18,13,true,(363201/1000000)⟩, ⟨21,5,true,(80501/100000)⟩, ⟨22,1,false,(205781/1000000)⟩, ⟨22,3,true,(805109/1000000)⟩, ⟨23,2,true,(210213/500000)⟩, ⟨0,0,true,(42243/200000)⟩, ⟨1,0,false,(432879/1000000)⟩, ⟨1,1,true,(8629/62500)⟩, ⟨2,7,false,(297603/500000)⟩, ⟨3,4,true,(8629/62500)⟩, ⟨6,11,true,(211243/1000000)⟩, ⟨7,7,true,(258491/1000000)⟩, ⟨10,11,false,(196213/500000)⟩, ⟨11,2,false,(577747/1000000)⟩]

theorem cuts14_checked : refineBox factors box13 cuts14 = some box14 := by
  decide +kernel

def box15 : Box := [((42243/200000),(432879/1000000)), ((8629/62500),(102879/500000)), ((210221/500000),(577747/1000000)), ((201291/250000),(218447/250000)), ((8629/62500),(12429/31250)), ((805109/1000000),(442391/500000)), ((172681/500000),(578897/1000000)), ((258491/1000000),(297603/500000)), ((615253/1000000),(109359/125000)), ((941287/1000000),1), ((23/25),1), ((211243/1000000),(196213/500000)), ((191939/250000),(859633/1000000)), ((363437/1000000),(501803/1000000))]

def cuts15 : List Cut := [⟨11,12,true,(191939/250000)⟩, ⟨11,13,false,(501803/1000000)⟩, ⟨12,6,true,(172681/500000)⟩, ⟨13,3,false,(218447/250000)⟩, ⟨13,4,false,(12429/31250)⟩, ⟨13,8,true,(615253/1000000)⟩, ⟨13,9,true,(941287/1000000)⟩, ⟨14,6,false,(578897/1000000)⟩, ⟨15,8,false,(109359/125000)⟩, ⟨16,12,false,(859633/1000000)⟩, ⟨17,5,false,(442391/500000)⟩, ⟨18,13,true,(363437/1000000)⟩, ⟨21,5,true,(805109/1000000)⟩, ⟨22,1,false,(102879/500000)⟩, ⟨22,3,true,(201291/250000)⟩, ⟨23,2,true,(210221/500000)⟩]

theorem cuts15_checked : refineBox factors box14 cuts15 = some box15 := by
  decide +kernel

def box16 : Box := [((52879/250000),(86559/200000)), ((34533/250000),(102879/500000)), ((210221/500000),(288723/500000)), ((201291/250000),(873769/1000000)), ((34533/250000),(99387/250000)), ((805109/1000000),(442391/500000)), ((345443/1000000),(578897/1000000)), ((32327/125000),(119017/200000)), ((19233/31250),(109359/125000)), ((188271/200000),1), ((23/25),1), ((52887/250000),(392387/1000000)), ((191983/250000),(859633/1000000)), ((363437/1000000),(501693/1000000))]

def cuts16 : List Cut := [⟨0,0,true,(52879/250000)⟩, ⟨1,0,false,(86559/200000)⟩, ⟨1,1,true,(34533/250000)⟩, ⟨2,7,false,(119017/200000)⟩, ⟨3,4,true,(34533/250000)⟩, ⟨6,11,true,(52887/250000)⟩, ⟨7,7,true,(32327/125000)⟩, ⟨10,11,false,(392387/1000000)⟩, ⟨11,2,false,(288723/500000)⟩, ⟨11,12,true,(191983/250000)⟩, ⟨11,13,false,(501693/1000000)⟩, ⟨12,6,true,(345443/1000000)⟩, ⟨13,3,false,(873769/1000000)⟩, ⟨13,4,false,(99387/250000)⟩, ⟨13,8,true,(19233/31250)⟩, ⟨13,9,true,(188271/200000)⟩]

theorem cuts16_checked : refineBox factors box15 cuts16 = some box16 := by
  decide +kernel

def box17 : Box := [((211693/1000000),(432729/1000000)), ((69087/500000),(10287/50000)), ((84091/200000),(288723/500000)), ((805227/1000000),(873769/1000000)), ((69087/500000),(99387/250000)), ((201291/250000),(176951/200000)), ((345443/1000000),(578691/1000000)), ((129361/500000),(118991/200000)), ((19233/31250),(874813/1000000)), ((188271/200000),1), ((23/25),1), ((211713/1000000),(392387/1000000)), ((191983/250000),(214891/250000)), ((363727/1000000),(501693/1000000))]

def cuts17 : List Cut := [⟨14,6,false,(578691/1000000)⟩, ⟨15,8,false,(874813/1000000)⟩, ⟨16,12,false,(214891/250000)⟩, ⟨17,5,false,(176951/200000)⟩, ⟨18,13,true,(363727/1000000)⟩, ⟨21,5,true,(201291/250000)⟩, ⟨22,1,false,(10287/50000)⟩, ⟨22,3,true,(805227/1000000)⟩, ⟨23,2,true,(84091/200000)⟩, ⟨0,0,true,(211693/1000000)⟩, ⟨1,0,false,(432729/1000000)⟩, ⟨1,1,true,(69087/500000)⟩, ⟨2,7,false,(118991/200000)⟩, ⟨3,4,true,(69087/500000)⟩, ⟨6,11,true,(211713/1000000)⟩, ⟨7,7,true,(129361/500000)⟩]

theorem cuts17_checked : refineBox factors box16 cuts17 = some box17 := by
  decide +kernel

def box18 : Box := [((211693/1000000),(432729/1000000)), ((69087/500000),(51431/250000)), ((84091/200000),(577077/1000000)), ((805227/1000000),(873751/1000000)), ((69087/500000),(79467/200000)), ((805227/1000000),(884733/1000000)), ((34551/100000),(23143/40000)), ((129361/500000),(118991/200000)), ((153913/250000),(874781/1000000)), ((941429/1000000),1), ((23/25),1), ((211713/1000000),(392357/1000000)), ((768139/1000000),(34381/40000)), ((181949/500000),(250783/500000))]

def cuts18 : List Cut := [⟨10,11,false,(392357/1000000)⟩, ⟨11,2,false,(577077/1000000)⟩, ⟨11,12,true,(768139/1000000)⟩, ⟨11,13,false,(250783/500000)⟩, ⟨12,6,true,(34551/100000)⟩, ⟨13,3,false,(873751/1000000)⟩, ⟨13,4,false,(79467/200000)⟩, ⟨13,8,true,(153913/250000)⟩, ⟨13,9,true,(941429/1000000)⟩, ⟨14,6,false,(23143/40000)⟩, ⟨15,8,false,(874781/1000000)⟩, ⟨16,12,false,(34381/40000)⟩, ⟨17,5,false,(884733/1000000)⟩, ⟨18,13,true,(181949/500000)⟩, ⟨21,5,true,(805227/1000000)⟩, ⟨22,1,false,(51431/250000)⟩]

theorem cuts18_checked : refineBox factors box17 cuts18 = some box18 := by
  decide +kernel

def box19 : Box := [((211891/1000000),(13521/31250)), ((138219/1000000),(51431/250000)), ((84093/200000),(576859/1000000)), ((402633/500000),(436869/500000)), ((138219/1000000),(397207/1000000)), ((805227/1000000),(884733/1000000)), ((69113/200000),(23143/40000)), ((258807/1000000),(59487/100000)), ((153913/250000),(874781/1000000)), ((941429/1000000),1), ((23/25),1), ((211913/1000000),(392331/1000000)), ((384133/500000),(34381/40000)), ((181949/500000),(501487/1000000))]

def cuts19 : List Cut := [⟨22,3,true,(402633/500000)⟩, ⟨23,2,true,(84093/200000)⟩, ⟨0,0,true,(211891/1000000)⟩, ⟨1,0,false,(13521/31250)⟩, ⟨1,1,true,(138219/1000000)⟩, ⟨2,7,false,(59487/100000)⟩, ⟨3,4,true,(138219/1000000)⟩, ⟨6,11,true,(211913/1000000)⟩, ⟨7,7,true,(258807/1000000)⟩, ⟨10,11,false,(392331/1000000)⟩, ⟨11,2,false,(576859/1000000)⟩, ⟨11,12,true,(384133/500000)⟩, ⟨11,13,false,(501487/1000000)⟩, ⟨12,6,true,(69113/200000)⟩, ⟨13,3,false,(436869/500000)⟩, ⟨13,4,false,(397207/1000000)⟩]

theorem cuts19_checked : refineBox factors box18 cuts19 = some box19 := by
  decide +kernel

def box20 : Box := [((106009/500000),(216313/500000)), ((138249/1000000),(12857/62500)), ((210237/500000),(576859/1000000)), ((805309/1000000),(436869/500000)), ((138249/1000000),(397207/1000000)), ((402633/500000),(442357/500000)), ((69113/200000),(578439/1000000)), ((258807/1000000),(594783/1000000)), ((615793/1000000),(437371/500000)), ((941477/1000000),1), ((23/25),1), ((211913/1000000),(392331/1000000)), ((384133/500000),(21487/25000)), ((364089/1000000),(501487/1000000))]

def cuts20 : List Cut := [⟨13,8,true,(615793/1000000)⟩, ⟨13,9,true,(941477/1000000)⟩, ⟨14,6,false,(578439/1000000)⟩, ⟨15,8,false,(437371/500000)⟩, ⟨16,12,false,(21487/25000)⟩, ⟨17,5,false,(442357/500000)⟩, ⟨18,13,true,(364089/1000000)⟩, ⟨21,5,true,(402633/500000)⟩, ⟨22,1,false,(12857/62500)⟩, ⟨22,3,true,(805309/1000000)⟩, ⟨23,2,true,(210237/500000)⟩, ⟨0,0,true,(106009/500000)⟩, ⟨1,0,false,(216313/500000)⟩, ⟨1,1,true,(138249/1000000)⟩, ⟨2,7,false,(594783/1000000)⟩, ⟨3,4,true,(138249/1000000)⟩]

theorem cuts20_checked : refineBox factors box19 cuts20 = some box20 := by
  decide +kernel

def box21 : Box := [((106009/500000),(216313/500000)), ((138249/1000000),(12857/62500)), ((210237/500000),(72077/125000)), ((805309/1000000),(436863/500000)), ((138249/1000000),(198531/500000)), ((402633/500000),(884699/1000000)), ((345611/1000000),(115671/200000)), ((258879/1000000),(594783/1000000)), ((615929/1000000),(874719/1000000)), ((941527/1000000),1), ((23/25),1), ((212033/1000000),(392311/1000000)), ((768403/1000000),(214863/250000)), ((364211/1000000),(125351/250000))]

def cuts21 : List Cut := [⟨6,11,true,(212033/1000000)⟩, ⟨7,7,true,(258879/1000000)⟩, ⟨10,11,false,(392311/1000000)⟩, ⟨11,2,false,(72077/125000)⟩, ⟨11,12,true,(768403/1000000)⟩, ⟨11,13,false,(125351/250000)⟩, ⟨12,6,true,(345611/1000000)⟩, ⟨13,3,false,(436863/500000)⟩, ⟨13,4,false,(198531/500000)⟩, ⟨13,8,true,(615929/1000000)⟩, ⟨13,9,true,(941527/1000000)⟩, ⟨14,6,false,(115671/200000)⟩, ⟨15,8,false,(874719/1000000)⟩, ⟨16,12,false,(214863/250000)⟩, ⟨17,5,false,(884699/1000000)⟩, ⟨18,13,true,(364211/1000000)⟩]

theorem cuts21_checked : refineBox factors box20 cuts21 = some box21 := by
  decide +kernel

def box22 : Box := [((212151/1000000),(432587/1000000)), ((3457/25000),(205701/1000000)), ((420481/1000000),(28823/50000)), ((805337/1000000),(436863/500000)), ((3457/25000),(198531/500000)), ((805309/1000000),(884699/1000000)), ((345649/1000000),(115671/200000)), ((129469/500000),(297361/500000)), ((615929/1000000),(874719/1000000)), ((941527/1000000),1), ((23/25),1), ((106083/500000),(392293/1000000)), ((768493/1000000),(214863/250000)), ((364211/1000000),(125337/250000))]

def cuts22 : List Cut := [⟨21,5,true,(805309/1000000)⟩, ⟨22,1,false,(205701/1000000)⟩, ⟨22,3,true,(805337/1000000)⟩, ⟨23,2,true,(420481/1000000)⟩, ⟨0,0,true,(212151/1000000)⟩, ⟨1,0,false,(432587/1000000)⟩, ⟨1,1,true,(3457/25000)⟩, ⟨2,7,false,(297361/500000)⟩, ⟨3,4,true,(3457/25000)⟩, ⟨6,11,true,(106083/500000)⟩, ⟨7,7,true,(129469/500000)⟩, ⟨10,11,false,(392293/1000000)⟩, ⟨11,2,false,(28823/50000)⟩, ⟨11,12,true,(768493/1000000)⟩, ⟨11,13,false,(125337/250000)⟩, ⟨12,6,true,(345649/1000000)⟩]

theorem cuts22_checked : refineBox factors box21 cuts22 = some box22 := by
  decide +kernel

def box23 : Box := [((212241/1000000),(108139/250000)), ((138301/1000000),(205693/1000000)), ((52561/125000),(28823/50000)), ((402683/500000),(873717/1000000)), ((3457/25000),(396971/1000000)), ((805337/1000000),(442343/500000)), ((345649/1000000),(72283/125000)), ((129469/500000),(297361/500000)), ((154007/250000),(874693/1000000)), ((941561/1000000),1), ((23/25),1), ((106083/500000),(392293/1000000)), ((768493/1000000),(429711/500000)), ((364339/1000000),(125337/250000))]

def cuts23 : List Cut := [⟨13,3,false,(873717/1000000)⟩, ⟨13,4,false,(396971/1000000)⟩, ⟨13,8,true,(154007/250000)⟩, ⟨13,9,true,(941561/1000000)⟩, ⟨14,6,false,(72283/125000)⟩, ⟨15,8,false,(874693/1000000)⟩, ⟨16,12,false,(429711/500000)⟩, ⟨17,5,false,(442343/500000)⟩, ⟨18,13,true,(364339/1000000)⟩, ⟨21,5,true,(805337/1000000)⟩, ⟨22,1,false,(205693/1000000)⟩, ⟨22,3,true,(402683/500000)⟩, ⟨23,2,true,(52561/125000)⟩, ⟨0,0,true,(212241/1000000)⟩, ⟨1,0,false,(108139/250000)⟩, ⟨1,1,true,(138301/1000000)⟩]

theorem cuts23_checked : refineBox factors box22 cuts23 = some box23 := by
  decide +kernel

def box24 : Box := [((212241/1000000),(108139/250000)), ((138301/1000000),(205693/1000000)), ((52561/125000),(576297/1000000)), ((402683/500000),(873709/1000000)), ((138301/1000000),(198437/500000)), ((805337/1000000),(442343/500000)), ((345681/1000000),(115641/200000)), ((258987/1000000),(74333/125000)), ((15403/25000),(218669/250000)), ((188319/200000),1), ((23/25),1), ((212251/1000000),(196139/500000)), ((153717/200000),(429701/500000)), ((364339/1000000),(501291/1000000))]

def cuts24 : List Cut := [⟨2,7,false,(74333/125000)⟩, ⟨3,4,true,(138301/1000000)⟩, ⟨6,11,true,(212251/1000000)⟩, ⟨7,7,true,(258987/1000000)⟩, ⟨10,11,false,(196139/500000)⟩, ⟨11,2,false,(576297/1000000)⟩, ⟨11,12,true,(153717/200000)⟩, ⟨11,13,false,(501291/1000000)⟩, ⟨12,6,true,(345681/1000000)⟩, ⟨13,3,false,(873709/1000000)⟩, ⟨13,4,false,(198437/500000)⟩, ⟨13,8,true,(15403/25000)⟩, ⟨13,9,true,(188319/200000)⟩, ⟨14,6,false,(115641/200000)⟩, ⟨15,8,false,(218669/250000)⟩, ⟨16,12,false,(429701/500000)⟩]

theorem cuts24_checked : refineBox factors box23 cuts24 = some box24 := by
  decide +kernel

def box25 : Box := [((21233/100000),(43253/100000)), ((138321/1000000),(102843/500000)), ((420493/1000000),(288093/500000)), ((161077/200000),(873709/1000000)), ((138321/1000000),(198437/500000)), ((402683/500000),(35387/40000)), ((345681/1000000),(115641/200000)), ((64757/250000),(297311/500000)), ((15403/25000),(218669/250000)), ((188319/200000),1), ((23/25),1), ((10617/50000),(196133/500000)), ((96081/125000),(429701/500000)), ((14577/40000),(501291/1000000))]

def cuts25 : List Cut := [⟨17,5,false,(35387/40000)⟩, ⟨18,13,true,(14577/40000)⟩, ⟨21,5,true,(402683/500000)⟩, ⟨22,1,false,(102843/500000)⟩, ⟨22,3,true,(161077/200000)⟩, ⟨23,2,true,(420493/1000000)⟩, ⟨0,0,true,(21233/100000)⟩, ⟨1,0,false,(43253/100000)⟩, ⟨1,1,true,(138321/1000000)⟩, ⟨2,7,false,(297311/500000)⟩, ⟨3,4,true,(138321/1000000)⟩, ⟨6,11,true,(10617/50000)⟩, ⟨7,7,true,(64757/250000)⟩, ⟨10,11,false,(196133/500000)⟩, ⟨11,2,false,(288093/500000)⟩, ⟨11,12,true,(96081/125000)⟩]

theorem cuts25_checked : refineBox factors box24 cuts25 = some box25 := by
  decide +kernel

def box26 : Box := [((106197/500000),(43253/100000)), ((138321/1000000),(2571/12500)), ((420497/1000000),(288093/500000)), ((201351/250000),(873703/1000000)), ((138321/1000000),(39681/100000)), ((161077/200000),(884667/1000000)), ((345707/1000000),(18067/31250)), ((64757/250000),(297311/500000)), ((616187/1000000),(874659/1000000)), ((470809/500000),1), ((23/25),1), ((10617/50000),(196133/500000)), ((96081/125000),(429691/500000)), ((11391/31250),(125313/250000))]

def cuts26 : List Cut := [⟨11,13,false,(125313/250000)⟩, ⟨12,6,true,(345707/1000000)⟩, ⟨13,3,false,(873703/1000000)⟩, ⟨13,4,false,(39681/100000)⟩, ⟨13,8,true,(616187/1000000)⟩, ⟨13,9,true,(470809/500000)⟩, ⟨14,6,false,(18067/31250)⟩, ⟨15,8,false,(874659/1000000)⟩, ⟨16,12,false,(429691/500000)⟩, ⟨17,5,false,(884667/1000000)⟩, ⟨18,13,true,(11391/31250)⟩, ⟨21,5,true,(161077/200000)⟩, ⟨22,1,false,(2571/12500)⟩, ⟨22,3,true,(201351/250000)⟩, ⟨23,2,true,(420497/1000000)⟩, ⟨0,0,true,(106197/500000)⟩]

theorem cuts26_checked : refineBox factors box25 cuts26 = some box26 := by
  decide +kernel

def box27 : Box := [((106197/500000),(432509/1000000)), ((4323/31250),(2571/12500)), ((420497/1000000),(144019/250000)), ((201351/250000),(873697/1000000)), ((4323/31250),(198373/500000)), ((161077/200000),(884667/1000000)), ((5402/15625),(289051/500000)), ((129531/500000),(594583/1000000)), ((616249/1000000),(874659/1000000)), ((941641/1000000),1), ((23/25),1), ((212401/1000000),(6129/15625)), ((768711/1000000),(429691/500000)), ((11391/31250),(100243/200000))]

def cuts27 : List Cut := [⟨1,0,false,(432509/1000000)⟩, ⟨1,1,true,(4323/31250)⟩, ⟨2,7,false,(594583/1000000)⟩, ⟨3,4,true,(4323/31250)⟩, ⟨6,11,true,(212401/1000000)⟩, ⟨7,7,true,(129531/500000)⟩, ⟨10,11,false,(6129/15625)⟩, ⟨11,2,false,(144019/250000)⟩, ⟨11,12,true,(768711/1000000)⟩, ⟨11,13,false,(100243/200000)⟩, ⟨12,6,true,(5402/15625)⟩, ⟨13,3,false,(873697/1000000)⟩, ⟨13,4,false,(198373/500000)⟩, ⟨13,8,true,(616249/1000000)⟩, ⟨13,9,true,(941641/1000000)⟩, ⟨14,6,false,(289051/500000)⟩]

theorem cuts27_checked : refineBox factors box26 cuts27 = some box27 := by
  decide +kernel

def box28 : Box := [((106197/500000),(432509/1000000)), ((4323/31250),(8227/40000)), ((420501/1000000),(144019/250000)), ((402709/500000),(873697/1000000)), ((4323/31250),(198373/500000)), ((201351/250000),(884659/1000000)), ((5402/15625),(289051/500000)), ((129531/500000),(594583/1000000)), ((616249/1000000),(874647/1000000)), ((941641/1000000),1), ((23/25),1), ((212401/1000000),(6129/15625)), ((768711/1000000),(107421/125000)), ((364573/1000000),(100243/200000))]

def cuts28 : List Cut := [⟨15,8,false,(874647/1000000)⟩, ⟨16,12,false,(107421/125000)⟩, ⟨17,5,false,(884659/1000000)⟩, ⟨18,13,true,(364573/1000000)⟩, ⟨21,5,true,(201351/250000)⟩, ⟨22,1,false,(8227/40000)⟩, ⟨22,3,true,(402709/500000)⟩, ⟨23,2,true,(420501/1000000)⟩]

theorem cuts28_checked : refineBox factors box27 cuts28 = some box28 := by
  decide +kernel

def refinedBox : Box := box28

theorem refined (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) : refinedBox.Holds z := by
  have hf := factors_nonneg p hs
  have hbase := p.initialBox_holds
  have hbox0 := refineBox_sound hbase hf cuts0_checked
  have hbox1 := refineBox_sound hbox0 hf cuts1_checked
  have hbox2 := refineBox_sound hbox1 hf cuts2_checked
  have hbox3 := refineBox_sound hbox2 hf cuts3_checked
  have hbox4 := refineBox_sound hbox3 hf cuts4_checked
  have hbox5 := refineBox_sound hbox4 hf cuts5_checked
  have hbox6 := refineBox_sound hbox5 hf cuts6_checked
  have hbox7 := refineBox_sound hbox6 hf cuts7_checked
  have hbox8 := refineBox_sound hbox7 hf cuts8_checked
  have hbox9 := refineBox_sound hbox8 hf cuts9_checked
  have hbox10 := refineBox_sound hbox9 hf cuts10_checked
  have hbox11 := refineBox_sound hbox10 hf cuts11_checked
  have hbox12 := refineBox_sound hbox11 hf cuts12_checked
  have hbox13 := refineBox_sound hbox12 hf cuts13_checked
  have hbox14 := refineBox_sound hbox13 hf cuts14_checked
  have hbox15 := refineBox_sound hbox14 hf cuts15_checked
  have hbox16 := refineBox_sound hbox15 hf cuts16_checked
  have hbox17 := refineBox_sound hbox16 hf cuts17_checked
  have hbox18 := refineBox_sound hbox17 hf cuts18_checked
  have hbox19 := refineBox_sound hbox18 hf cuts19_checked
  have hbox20 := refineBox_sound hbox19 hf cuts20_checked
  have hbox21 := refineBox_sound hbox20 hf cuts21_checked
  have hbox22 := refineBox_sound hbox21 hf cuts22_checked
  have hbox23 := refineBox_sound hbox22 hf cuts23_checked
  have hbox24 := refineBox_sound hbox23 hf cuts24_checked
  have hbox25 := refineBox_sound hbox24 hf cuts25_checked
  have hbox26 := refineBox_sound hbox25 hf cuts26_checked
  have hbox27 := refineBox_sound hbox26 hf cuts27_checked
  have hbox28 := refineBox_sound hbox27 hf cuts28_checked
  exact hbox28

def refinedStep0Signs : List SFact := Bracket.fact (0,5,6) false :: starting

theorem refinedStep0_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) starting) : AllHold (SFact.Holds W) refinedStep0Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 0) (V 5) (V 6) < 0
    have hne := p.area_ne 0 5 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 6) (V 0) (V 5) (V 1) :=
      ⟨hn, (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 0 5 1 6 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 5 1 true
      [(1,[4, 5]), (-1,[0, 4])] ((26671844969/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep1Signs : List SFact := Bracket.fact (6,2,5) false :: refinedStep0Signs

theorem refinedStep1_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep0Signs) : AllHold (SFact.Holds W) refinedStep1Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 6) (V 2) (V 5) < 0
    have hne := p.area_ne 6 2 5 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 5) (V 2) (V 3) (V 6) :=
      ⟨(show OrientHolds true (Bracket.eval W (2,3,5)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,6,5)) from Bracket.read_sound hs (by decide +kernel)), hn⟩
    have hl := p.one_cost 2 3 6 5 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 2 3 6 true
      [(1,[2, 7]), (-1,[1, 7])] ((13013638121/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep2Signs : List SFact := Bracket.fact (7,8,0) false :: refinedStep1Signs

theorem refinedStep2_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep1Signs) : AllHold (SFact.Holds W) refinedStep2Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 0) < 0
    have hne := p.area_ne 7 8 0 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 0) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,0)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,0)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 0 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((16492327581/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep3Signs : List SFact := Bracket.fact (7,8,2) false :: refinedStep2Signs

theorem refinedStep3_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep2Signs) : AllHold (SFact.Holds W) refinedStep3Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 2) < 0
    have hne := p.area_ne 7 8 2 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 2) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,2)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,2)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 2 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((16492327581/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep4Signs : List SFact := Bracket.fact (7,8,3) false :: refinedStep3Signs

theorem refinedStep4_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep3Signs) : AllHold (SFact.Holds W) refinedStep4Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 3) < 0
    have hne := p.area_ne 7 8 3 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 3) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,3)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,3)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 3 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((16492327581/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep5Signs : List SFact := Bracket.fact (7,8,5) false :: refinedStep4Signs

theorem refinedStep5_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep4Signs) : AllHold (SFact.Holds W) refinedStep5Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 5) < 0
    have hne := p.area_ne 7 8 5 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 5) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,5)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,5)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 5 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((16492327581/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep6Signs : List SFact := Bracket.fact (7,8,1) false :: refinedStep5Signs

theorem refinedStep6_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep5Signs) : AllHold (SFact.Holds W) refinedStep6Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 1) < 0
    have hne := p.area_ne 7 8 1 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 1) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,1)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,1)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 1 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((16492327581/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep7Signs : List SFact := Bracket.fact (7,8,9) false :: refinedStep6Signs

theorem refinedStep7_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep6Signs) : AllHold (SFact.Holds W) refinedStep7Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 8) (V 9) < 0
    have hne := p.area_ne 7 8 9 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 9) (V 4) (V 7) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (8,4,9)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 8 9 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 8 true
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((16492327581/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep8Signs : List SFact := Bracket.fact (7,9,0) false :: refinedStep7Signs

theorem refinedStep8_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep7Signs) : AllHold (SFact.Holds W) refinedStep8Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 9) (V 0) < 0
    have hne := p.area_ne 7 9 0 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 0) (V 4) (V 7) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,0)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,0)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 9 0 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((224589338691/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep9Signs : List SFact := Bracket.fact (7,9,2) false :: refinedStep8Signs

theorem refinedStep9_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep8Signs) : AllHold (SFact.Holds W) refinedStep9Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 9) (V 2) < 0
    have hne := p.area_ne 7 9 2 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 2) (V 4) (V 7) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,2)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,2)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 9 2 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((224589338691/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep10Signs : List SFact := Bracket.fact (7,9,3) false :: refinedStep9Signs

theorem refinedStep10_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep9Signs) : AllHold (SFact.Holds W) refinedStep10Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 9) (V 3) < 0
    have hne := p.area_ne 7 9 3 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 3) (V 4) (V 7) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,3)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,3)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 9 3 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((224589338691/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep11Signs : List SFact := Bracket.fact (7,9,5) false :: refinedStep10Signs

theorem refinedStep11_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep10Signs) : AllHold (SFact.Holds W) refinedStep11Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 9) (V 5) < 0
    have hne := p.area_ne 7 9 5 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 5) (V 4) (V 7) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,5)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,5)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 9 5 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((224589338691/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep12Signs : List SFact := Bracket.fact (7,9,1) false :: refinedStep11Signs

theorem refinedStep12_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep11Signs) : AllHold (SFact.Holds W) refinedStep12Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 7) (V 9) (V 1) < 0
    have hne := p.area_ne 7 9 1 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 1) (V 4) (V 7) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (4,7,1)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (9,4,1)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 4 7 9 1 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 4 7 9 true
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((224589338691/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep13 : List (Plucker × SFact) :=
  [(⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false),
    (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false),
    (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨4,0,2,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,0,2,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,0,2,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,4,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨8,2,6,7,9⟩, Bracket.fact (8,6,7) false),
    (⟨9,2,6,7,8⟩, Bracket.fact (9,6,7) false)]

def refinedStep13Signs : List SFact := (applyTrace refinedStep12Signs refinedStep13).getD []

theorem refinedStep13_checked : applyTrace refinedStep12Signs refinedStep13 = some refinedStep13Signs := by
  decide +kernel

def refinedStep14Signs : List SFact := Bracket.fact (8,0,6) true :: refinedStep13Signs

theorem refinedStep14_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep13Signs) : AllHold (SFact.Holds W) refinedStep14Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change 0 < sarea (V 8) (V 0) (V 6)
    have hne := p.area_ne 8 0 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne
    have hinside : InTriangle (V 6) (V 0) (V 8) (V 4) :=
      ⟨(show 0 < sarea (V 0) (V 8) (V 6) from by rw [sarea_swap₁₂]; exact neg_pos.mpr hn), (show OrientHolds true (Bracket.eval W (8,4,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.two_cost 0 8 4 9 6 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 4) (x := 9) hs (by decide +kernel)) hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 4 8 false
      [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((41331/62500))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [Bool.false_eq_true,ite_false] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep15Signs : List SFact := Bracket.fact (3,7,6) true :: refinedStep14Signs

theorem refinedStep15_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep14Signs) : AllHold (SFact.Holds W) refinedStep15Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change 0 < sarea (V 3) (V 7) (V 6)
    have hne := p.area_ne 3 7 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne
    have hinside : InTriangle (V 6) (V 3) (V 8) (V 7) :=
      ⟨(show OrientHolds true (Bracket.eval W (3,8,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,7,6)) from Bracket.read_sound hs (by decide +kernel)), (show 0 < sarea (V 7) (V 3) (V 6) from by rw [sarea_swap₁₂]; exact neg_pos.mpr hn)⟩
    have hl := p.two_cost 3 8 7 9 6 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 7) (x := 9) hs (by decide +kernel)) hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 7 8 false
      [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((134480482263/250000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [Bool.false_eq_true,ite_false] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep16Signs : List SFact := Bracket.fact (9,6,0) false :: refinedStep15Signs

theorem refinedStep16_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep15Signs) : AllHold (SFact.Holds W) refinedStep16Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 9) (V 6) (V 0) < 0
    have hne := p.area_ne 9 6 0 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 0) (V 6) (V 8) (V 9) :=
      ⟨(show OrientHolds true (Bracket.eval W (6,8,0)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,9,0)) from Bracket.read_sound hs (by decide +kernel)), hn⟩
    have hl := p.one_cost 6 8 9 0 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 6 8 9 true
      [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((22800110457/125000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep17 : List (Plucker × SFact) :=
  [(⟨6,0,2,5,8⟩, Bracket.fact (6,5,8) false),
    (⟨6,0,2,5,9⟩, Bracket.fact (6,5,9) false),
    (⟨6,0,2,1,8⟩, Bracket.fact (6,1,8) false),
    (⟨6,0,2,1,9⟩, Bracket.fact (6,1,9) false)]

def refinedStep17Signs : List SFact := (applyTrace refinedStep16Signs refinedStep17).getD []

theorem refinedStep17_checked : applyTrace refinedStep16Signs refinedStep17 = some refinedStep17Signs := by
  decide +kernel

def refinedStep18Signs : List SFact := Bracket.fact (5,8,9) true :: refinedStep17Signs

theorem refinedStep18_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep17Signs) : AllHold (SFact.Holds W) refinedStep18Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change 0 < sarea (V 5) (V 8) (V 9)
    have hne := p.area_ne 5 8 9 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne
    have hinside : InTriangle (V 9) (V 3) (V 8) (V 5) :=
      ⟨(show OrientHolds true (Bracket.eval W (3,8,9)) from Bracket.read_sound hs (by decide +kernel)), (show 0 < sarea (V 8) (V 5) (V 9) from by rw [sarea_swap₁₂]; exact neg_pos.mpr hn), (show OrientHolds true (Bracket.eval W (5,3,9)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.two_cost 3 8 5 6 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 5 8 false
      [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((269601529/390625000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [Bool.false_eq_true,ite_false] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep19Signs : List SFact := Bracket.fact (1,8,9) true :: refinedStep18Signs

theorem refinedStep19_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep18Signs) : AllHold (SFact.Holds W) refinedStep19Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change 0 < sarea (V 1) (V 8) (V 9)
    have hne := p.area_ne 1 8 9 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne
    have hinside : InTriangle (V 9) (V 3) (V 8) (V 1) :=
      ⟨(show OrientHolds true (Bracket.eval W (3,8,9)) from Bracket.read_sound hs (by decide +kernel)), (show 0 < sarea (V 8) (V 1) (V 9) from by rw [sarea_swap₁₂]; exact neg_pos.mpr hn), (show OrientHolds true (Bracket.eval W (1,3,9)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.two_cost 3 8 1 6 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 3 1 8 false
      [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((677603046097/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [Bool.false_eq_true,ite_false] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedSigns : List SFact := refinedStep19Signs

theorem refinedSigns_hold (p : Placement a h b c e f X)
    (hbox : refinedBox.Holds z)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) refinedSigns := by
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := refinedStep0_sound p hbox hs0
  have hs2 := refinedStep1_sound p hbox hs1
  have hs3 := refinedStep2_sound p hbox hs2
  have hs4 := refinedStep3_sound p hbox hs3
  have hs5 := refinedStep4_sound p hbox hs4
  have hs6 := refinedStep5_sound p hbox hs5
  have hs7 := refinedStep6_sound p hbox hs6
  have hs8 := refinedStep7_sound p hbox hs7
  have hs9 := refinedStep8_sound p hbox hs8
  have hs10 := refinedStep9_sound p hbox hs9
  have hs11 := refinedStep10_sound p hbox hs10
  have hs12 := refinedStep11_sound p hbox hs11
  have hs13 := refinedStep12_sound p hbox hs12
  have hs14 := applyTrace_sound hs13 refinedStep13_checked
  have hs15 := refinedStep14_sound p hbox hs14
  have hs16 := refinedStep15_sound p hbox hs15
  have hs17 := refinedStep16_sound p hbox hs16
  have hs18 := applyTrace_sound hs17 refinedStep17_checked
  have hs19 := refinedStep18_sound p hbox hs18
  have hs20 := refinedStep19_sound p hbox hs19
  exact hs20

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpppmm
