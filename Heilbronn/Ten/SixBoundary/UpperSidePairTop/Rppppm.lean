module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! The fixed sign and coordinate row `rppppm` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rppppm

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

def assumptions : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) true, Bracket.fact (3,5,6) true, Bracket.fact (0,4,6) false]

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
    (⟨3,0,5,6,7⟩, Bracket.fact (3,6,7) false),
    (⟨4,0,2,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,0,2,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,0,2,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,3,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨5,0,3,6,8⟩, Bracket.fact (5,6,8) true),
    (⟨5,0,3,6,9⟩, Bracket.fact (5,6,9) true),
    (⟨5,0,4,7,8⟩, Bracket.fact (5,7,8) false),
    (⟨5,0,4,7,9⟩, Bracket.fact (5,7,9) false),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨1,0,4,7,8⟩, Bracket.fact (1,7,8) false),
    (⟨1,0,4,7,9⟩, Bracket.fact (1,7,9) false),
    (⟨6,3,4,7,8⟩, Bracket.fact (6,7,8) false),
    (⟨6,3,4,7,9⟩, Bracket.fact (6,7,9) false)]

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

def factor4 : Polynomial := [(-1,[0, 6]), (1,[5, 6]), ((-93/1000),[])]

def factor5 : Polynomial := [(-1,[0, 10]), (1,[10, 13]), (1,[0, 12]), (-1,[11, 12]), ((-93/1000),[])]

def factor6 : Polynomial := [(-1,[1, 7]), (1,[2, 7]), ((-93/1000),[])]

def factor7 : Polynomial := [(-1,[1, 11]), (1,[2, 11]), ((-93/1000),[])]

def factor8 : Polynomial := [(1,[7]), (-1,[1, 7]), (1,[1, 3]), (-1,[3, 6]), ((-93/1000),[])]

def factor9 : Polynomial := [(1,[1, 7]), (-1,[1, 5]), (1,[5, 6]), ((-93/1000),[])]

def factor10 : Polynomial := [(1,[7]), (-1,[2, 7]), (1,[2, 3]), (-1,[3, 6]), ((-93/1000),[])]

def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (-1,[2, 3]), (1,[3, 10]), ((-279/1000),[])]

def factor12 : Polynomial := [(-1,[13]), (1,[2, 13]), (-1,[2, 3]), (1,[3, 12]), ((-93/1000),[])]

def factor13 : Polynomial := [(1,[2]), (-1,[2, 5]), (1,[4, 5]), ((-279/1000),[])]

def factor14 : Polynomial := [(1,[2]), (-1,[6]), (-1,[2, 7]), (1,[4, 7]), ((-93/1000),[])]

def factor15 : Polynomial := [(1,[2, 7]), (-1,[2, 5]), (1,[5, 6]), ((-93/1000),[])]

def factor16 : Polynomial := [(1,[8]), (1,[9]), (1,[3, 4]), (-1,[4, 9]), (-1,[3, 8]), ((-1093/1000),[])]

def factor17 : Polynomial := [(1,[9]), (-1,[11]), (-1,[3, 8]), (1,[8, 11]), (1,[3, 10]), (-1,[9, 10]), ((-93/1000),[])]

def factor18 : Polynomial := [(-1,[11]), (1,[13]), (1,[3, 10]), (-1,[10, 13]), (-1,[3, 12]), (1,[11, 12]), ((-93/1000),[])]

def factor19 : Polynomial := [(1,[8]), (-1,[4, 9]), (1,[4, 5]), (-1,[5, 8]), ((-93/1000),[])]

def factor20 : Polynomial := [(-1,[6, 13]), (-1,[7, 10]), (1,[10, 13]), (1,[7, 12]), (1,[6, 11]), (-1,[11, 12]), ((-93/1000),[])]

def factor21 : Polynomial := [(5,[0]), (-5,[11]), (3,[0, 10]), (-11,[10, 13]), (-11,[0, 12]), (11,[11, 12]), (3,[0, 2]), (-3,[2, 11]), (5,[3, 10])]

def factor22 : Polynomial := [(5,[5]), (3,[11]), (-11,[13]), (11,[3, 12]), (-11,[5, 12]), (3,[2, 5]), (-3,[2, 3]), (-3,[3, 10]), (3,[5, 10])]

def factor23 : Polynomial := [(1,[5]), (-1,[3])]

def factor24 : Polynomial := [(1,[3]), (-1,[3, 1]), ((-347/500),[])]

def factor25 : Polynomial := [(1,[5, 2]), ((-93/250),[])]

def factor26 : Polynomial := [((907/1000),[]), (-1,[3]), (-1,[4]), (1,[3, 4])]

def factor27 : Polynomial := [(11,[12]), (-5,[2]), (-3,[10]), (-3,[])]

def factor28 : Polynomial := [(-11,[13]), (5,[3]), (3,[11])]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]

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
  have hb := p.signed_clearance 0 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor4,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor5_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor5.eval z := by
  have hb := p.signed_clearance 0 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor5,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor6_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor6.eval z := by
  have hb := p.signed_clearance 2 3 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor6,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor7_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor7.eval z := by
  have hb := p.signed_clearance 2 3 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor7,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor8_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor8.eval z := by
  have hb := p.signed_clearance 2 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,4,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor8,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor9_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor9.eval z := by
  have hb := p.signed_clearance 2 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,1,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor9,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor10_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor10.eval z := by
  have hb := p.signed_clearance 3 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,4,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor10,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor11_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor11.eval z := by
  have hb := p.one_cost 3 8 4 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
  norm_num [factor11,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor12_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor12.eval z := by
  have hb := p.signed_clearance 3 4 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor12,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor13_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor13.eval z := by
  have hb := p.one_cost 3 5 1 6 (by decide) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel))
  norm_num [factor13,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor14_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor14.eval z := by
  have hb := p.signed_clearance 3 5 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,5,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor14,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor15_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor15.eval z := by
  have hb := p.signed_clearance 3 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor15,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor16_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor16.eval z := by
  have hb := p.signed_clearance 4 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor16,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor17_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor17.eval z := by
  have hb := p.signed_clearance 4 7 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor17,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor18_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor18.eval z := by
  have hb := p.signed_clearance 4 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor18,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor19_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor19.eval z := by
  have hb := p.signed_clearance 5 1 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor19,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor20_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor20.eval z := by
  have hb := p.signed_clearance 6 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor20,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor21_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor21.eval z := by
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
  norm_num [factor21,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor22_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor22.eval z := by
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
  norm_num [factor22,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor23_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor23.eval z := by
  have hb := p.anchors.2.2.2.2.2.2.2.1
  norm_num [factor23,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor24_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor24.eval z := by
  have hb := p.side_support
  norm_num [factor24,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor25_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor25.eval z := by
  have hb := p.lower_diagonal_area
  norm_num [factor25,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor26_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor26.eval z := by
  have hb := p.top_budget
  norm_num [factor26,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor27_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor27.eval z := by
  have hb := p.inner_coordinates.1
  norm_num [factor27,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor28_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor28.eval z := by
  have hb := p.inner_coordinates.2.2.2
  norm_num [factor28,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factors_nonneg (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) derived) :
    ∀ F ∈ factors, 0 ≤ F.eval z := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg p hs, factor1_nonneg p hs, factor2_nonneg p hs, factor3_nonneg p hs, factor4_nonneg p hs, factor5_nonneg p hs, factor6_nonneg p hs, factor7_nonneg p hs, factor8_nonneg p hs, factor9_nonneg p hs, factor10_nonneg p hs, factor11_nonneg p hs, factor12_nonneg p hs, factor13_nonneg p hs, factor14_nonneg p hs, factor15_nonneg p hs, factor16_nonneg p hs, factor17_nonneg p hs, factor18_nonneg p hs, factor19_nonneg p hs, factor20_nonneg p hs, factor21_nonneg p hs, factor22_nonneg p hs, factor23_nonneg p, factor24_nonneg p, factor25_nonneg p, factor26_nonneg p, factor27_nonneg p, factor28_nonneg p,List.forall_mem_nil _⟩

def box0 : Box := [((30/163),(119579/203000)), ((113977/1000000),(203/897)), ((93/250),(606561/1000000)), ((6940/8963),(886097/1000000)), ((45879/250000),(1189441/2023000)), ((6940/8963),1), ((14909/125000),(510067/1000000)), ((18787/100000),(387681/500000)), ((595557/1000000),1), ((888197/1000000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((381/550),(9827/11000)), ((277049/1000000),(458691/863500))]

def cuts0 : List Cut := [⟨1,1,true,(113977/1000000)⟩, ⟨2,7,false,(387681/500000)⟩, ⟨3,4,true,(113977/1000000)⟩, ⟨5,13,true,(277049/1000000)⟩, ⟨6,7,true,(18787/100000)⟩, ⟨7,11,true,(18787/100000)⟩, ⟨8,6,false,(881113/1000000)⟩, ⟨9,6,true,(118603/1000000)⟩, ⟨10,6,false,(880757/1000000)⟩, ⟨11,2,false,(606561/1000000)⟩, ⟨13,4,true,(45879/250000)⟩, ⟨14,6,false,(510067/1000000)⟩, ⟨15,6,true,(14909/125000)⟩, ⟨16,3,false,(886097/1000000)⟩, ⟨16,8,true,(595557/1000000)⟩, ⟨16,9,true,(888197/1000000)⟩]

theorem cuts0_checked : refineBox factors initialBox cuts0 = some box0 := by
  decide +kernel

def box1 : Box := [((118/625),(477613/1000000)), ((129563/1000000),(216791/1000000)), ((16413/40000),(606561/1000000)), ((31331/40000),(886097/1000000)), ((45879/250000),(114177/200000)), ((6940/8963),(906597/1000000)), ((129563/1000000),(510067/1000000)), ((194969/1000000),(74121/125000)), ((595557/1000000),(879857/1000000)), ((888197/1000000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((710147/1000000),(433403/500000)), ((36683/125000),(131561/250000))]

def cuts1 : List Cut := [⟨17,8,false,(879857/1000000)⟩, ⟨18,12,false,(433403/500000)⟩, ⟨19,5,false,(906597/1000000)⟩, ⟨20,13,true,(36683/125000)⟩, ⟨24,1,false,(216791/1000000)⟩, ⟨24,3,true,(31331/40000)⟩, ⟨25,2,true,(16413/40000)⟩, ⟨26,4,false,(114177/200000)⟩, ⟨27,12,true,(710147/1000000)⟩, ⟨28,13,false,(131561/250000)⟩, ⟨0,0,true,(118/625)⟩, ⟨1,0,false,(477613/1000000)⟩, ⟨1,1,true,(129563/1000000)⟩, ⟨2,7,false,(74121/125000)⟩, ⟨4,6,true,(129563/1000000)⟩, ⟨6,7,true,(194969/1000000)⟩]

theorem cuts1_checked : refineBox factors box0 cuts1 = some box1 := by
  decide +kernel

def box2 : Box := [((118/625),(477613/1000000)), ((129563/1000000),(216791/1000000)), ((16413/40000),(596313/1000000)), ((31331/40000),(86587/100000)), ((186503/1000000),(225371/500000)), ((6940/8963),(110549/125000)), ((1081/5000),(124589/250000)), ((194969/1000000),(74121/125000)), ((307809/500000),(7019/8000)), ((929603/1000000),1), ((23/25),1), ((194969/1000000),(103239/250000)), ((177643/250000),(861381/1000000)), ((313621/1000000),(131561/250000))]

def cuts2 : List Cut := [⟨7,11,true,(194969/1000000)⟩, ⟨9,6,true,(73701/500000)⟩, ⟨11,2,false,(596313/1000000)⟩, ⟨11,11,false,(103239/250000)⟩, ⟨12,12,true,(177643/250000)⟩, ⟨13,4,true,(186503/1000000)⟩, ⟨14,6,false,(124589/250000)⟩, ⟨15,6,true,(1081/5000)⟩, ⟨16,3,false,(86587/100000)⟩, ⟨16,4,false,(225371/500000)⟩, ⟨16,8,true,(307809/500000)⟩, ⟨16,9,true,(929603/1000000)⟩, ⟨17,8,false,(7019/8000)⟩, ⟨18,12,false,(861381/1000000)⟩, ⟨19,5,false,(110549/125000)⟩, ⟨20,13,true,(313621/1000000)⟩]

theorem cuts2_checked : refineBox factors box1 cuts2 = some box2 := by
  decide +kernel

def box3 : Box := [((797/4000),(415867/1000000)), ((67869/500000),(39699/200000)), ((420627/1000000),(144947/250000)), ((7973/10000),(86587/100000)), ((186503/1000000),(225371/500000)), ((31331/40000),(110549/125000)), ((1081/5000),(124589/250000)), ((201921/1000000),(547129/1000000)), ((307809/500000),(7019/8000)), ((929603/1000000),1), ((23/25),1), ((201921/1000000),(76863/200000)), ((71483/100000),(861381/1000000)), ((313621/1000000),(253101/500000))]

def cuts3 : List Cut := [⟨21,13,false,(517797/1000000)⟩, ⟨22,13,false,(510233/1000000)⟩, ⟨23,5,true,(31331/40000)⟩, ⟨24,1,false,(39699/200000)⟩, ⟨24,3,true,(7973/10000)⟩, ⟨25,2,true,(420627/1000000)⟩, ⟨27,12,true,(71483/100000)⟩, ⟨28,13,false,(253101/500000)⟩, ⟨0,0,true,(797/4000)⟩, ⟨1,0,false,(415867/1000000)⟩, ⟨1,1,true,(67869/500000)⟩, ⟨2,7,false,(547129/1000000)⟩, ⟨6,7,true,(201921/1000000)⟩, ⟨7,11,true,(201921/1000000)⟩, ⟨11,2,false,(144947/250000)⟩, ⟨11,11,false,(76863/200000)⟩]

theorem cuts3_checked : refineBox factors box2 cuts3 = some box3 := by
  decide +kernel

def box4 : Box := [((797/4000),(415867/1000000)), ((67869/500000),(49087/250000)), ((420627/1000000),(144947/250000)), ((802997/1000000),(863557/1000000)), ((97887/500000),(418569/1000000)), ((7973/10000),(109929/125000)), ((49109/200000),(460731/1000000)), ((201921/1000000),(547129/1000000)), ((32729/50000),(875937/1000000)), ((188769/200000),1), ((23/25),1), ((201921/1000000),(76863/200000)), ((184471/250000),(10743/12500)), ((81297/250000),(498187/1000000))]

def cuts4 : List Cut := [⟨12,12,true,(184471/250000)⟩, ⟨12,13,false,(498187/1000000)⟩, ⟨13,4,true,(97887/500000)⟩, ⟨14,6,false,(460731/1000000)⟩, ⟨15,6,true,(49109/200000)⟩, ⟨16,3,false,(863557/1000000)⟩, ⟨16,4,false,(418569/1000000)⟩, ⟨16,8,true,(32729/50000)⟩, ⟨16,9,true,(188769/200000)⟩, ⟨17,8,false,(875937/1000000)⟩, ⟨18,12,false,(10743/12500)⟩, ⟨19,5,false,(109929/125000)⟩, ⟨20,13,true,(81297/250000)⟩, ⟨23,5,true,(7973/10000)⟩, ⟨24,1,false,(49087/250000)⟩, ⟨24,3,true,(802997/1000000)⟩]

theorem cuts4_checked : refineBox factors box3 cuts4 = some box4 := by
  decide +kernel

def box5 : Box := [((41887/200000),(50723/125000)), ((69403/500000),(49087/250000)), ((423/1000),(286261/500000)), ((802997/1000000),(861517/1000000)), ((204377/1000000),(418569/1000000)), ((7973/10000),(109929/125000)), ((130901/500000),(89411/200000)), ((52723/250000),(104739/200000)), ((32729/50000),(875937/1000000)), ((188769/200000),1), ((23/25),1), ((52723/250000),(190011/500000)), ((747973/1000000),(10743/12500)), ((81297/250000),(123003/250000))]

def cuts5 : List Cut := [⟨25,2,true,(423/1000)⟩, ⟨28,13,false,(24867/50000)⟩, ⟨0,0,true,(41887/200000)⟩, ⟨1,0,false,(50723/125000)⟩, ⟨1,1,true,(69403/500000)⟩, ⟨2,7,false,(104739/200000)⟩, ⟨6,7,true,(52723/250000)⟩, ⟨7,11,true,(52723/250000)⟩, ⟨11,2,false,(286261/500000)⟩, ⟨11,11,false,(190011/500000)⟩, ⟨12,12,true,(747973/1000000)⟩, ⟨12,13,false,(123003/250000)⟩, ⟨13,4,true,(204377/1000000)⟩, ⟨14,6,false,(89411/200000)⟩, ⟨15,6,true,(130901/500000)⟩, ⟨16,3,false,(861517/1000000)⟩]

theorem cuts5_checked : refineBox factors box4 cuts5 = some box5 := by
  decide +kernel

def box6 : Box := [((107213/500000),(15917/40000)), ((140529/1000000),(38889/200000)), ((106139/250000),(286261/500000)), ((805857/1000000),(861517/1000000)), ((204377/1000000),(403863/1000000)), ((802997/1000000),(876209/1000000)), ((130901/500000),(89411/200000)), ((215281/1000000),(512177/1000000)), ((676451/1000000),(874089/1000000)), ((190121/200000),1), ((23/25),1), ((52723/250000),(190011/500000)), ((747973/1000000),(857061/1000000)), ((168437/500000),(123003/250000))]

def cuts6 : List Cut := [⟨16,4,false,(403863/1000000)⟩, ⟨16,8,true,(676451/1000000)⟩, ⟨16,9,true,(190121/200000)⟩, ⟨17,8,false,(874089/1000000)⟩, ⟨18,12,false,(857061/1000000)⟩, ⟨19,5,false,(876209/1000000)⟩, ⟨20,13,true,(168437/500000)⟩, ⟨23,5,true,(802997/1000000)⟩, ⟨24,1,false,(38889/200000)⟩, ⟨24,3,true,(805857/1000000)⟩, ⟨25,2,true,(106139/250000)⟩, ⟨0,0,true,(107213/500000)⟩, ⟨1,0,false,(15917/40000)⟩, ⟨1,1,true,(140529/1000000)⟩, ⟨2,7,false,(512177/1000000)⟩, ⟨6,7,true,(215281/1000000)⟩]

theorem cuts6_checked : refineBox factors box5 cuts6 = some box6 := by
  decide +kernel

def box7 : Box := [((107213/500000),(15917/40000)), ((140529/1000000),(38889/200000)), ((106139/250000),(56827/100000)), ((805857/1000000),(860373/1000000)), ((6501/31250),(395061/1000000)), ((802997/1000000),(218629/250000)), ((33697/125000),(439877/1000000)), ((215281/1000000),(512177/1000000)), ((34353/50000),(873151/1000000)), ((954151/1000000),1), ((23/25),1), ((215281/1000000),(188337/500000)), ((757517/1000000),(171167/200000)), ((85651/250000),(30369/62500))]

def cuts7 : List Cut := [⟨7,11,true,(215281/1000000)⟩, ⟨11,2,false,(56827/100000)⟩, ⟨11,11,false,(188337/500000)⟩, ⟨12,12,true,(757517/1000000)⟩, ⟨12,13,false,(30369/62500)⟩, ⟨13,4,true,(6501/31250)⟩, ⟨14,6,false,(439877/1000000)⟩, ⟨15,6,true,(33697/125000)⟩, ⟨16,3,false,(860373/1000000)⟩, ⟨16,4,false,(395061/1000000)⟩, ⟨16,8,true,(34353/50000)⟩, ⟨16,9,true,(954151/1000000)⟩, ⟨17,8,false,(873151/1000000)⟩, ⟨18,12,false,(171167/200000)⟩, ⟨19,5,false,(218629/250000)⟩, ⟨20,13,true,(85651/250000)⟩]

theorem cuts7_checked : refineBox factors box6 cuts7 = some box7 := by
  decide +kernel

def box8 : Box := [((217421/1000000),(393583/1000000)), ((35383/250000),(96687/500000)), ((212689/500000),(565719/1000000)), ((807473/1000000),(860373/1000000)), ((8397/40000),(395061/1000000)), ((805857/1000000),(218629/250000)), ((33697/125000),(54441/125000)), ((54483/250000),(252957/500000)), ((34353/50000),(873151/1000000)), ((954151/1000000),1), ((23/25),1), ((54483/250000),(374837/1000000)), ((762287/1000000),(171167/200000)), ((85651/250000),(30167/62500))]

def cuts8 : List Cut := [⟨23,5,true,(805857/1000000)⟩, ⟨24,1,false,(96687/500000)⟩, ⟨24,3,true,(807473/1000000)⟩, ⟨25,2,true,(212689/500000)⟩, ⟨0,0,true,(217421/1000000)⟩, ⟨1,0,false,(393583/1000000)⟩, ⟨1,1,true,(35383/250000)⟩, ⟨2,7,false,(252957/500000)⟩, ⟨6,7,true,(54483/250000)⟩, ⟨7,11,true,(54483/250000)⟩, ⟨11,2,false,(565719/1000000)⟩, ⟨11,11,false,(374837/1000000)⟩, ⟨12,12,true,(762287/1000000)⟩, ⟨12,13,false,(30167/62500)⟩, ⟨13,4,true,(8397/40000)⟩, ⟨14,6,false,(54441/125000)⟩]

theorem cuts8_checked : refineBox factors box7 cuts8 = some box8 := by
  decide +kernel

def box9 : Box := [((109621/500000),(97809/250000)), ((142131/1000000),(96407/500000)), ((5323/12500),(565719/1000000)), ((25263/31250),(859777/1000000)), ((8397/40000),(195051/500000)), ((807473/1000000),(436783/500000)), ((68433/250000),(54441/125000)), ((54483/250000),(252957/500000)), ((346487/500000),(872583/1000000)), ((478047/500000),1), ((23/25),1), ((54483/250000),(374837/1000000)), ((762287/1000000),(427553/500000)), ((345983/1000000),(30167/62500))]

def cuts9 : List Cut := [⟨15,6,true,(68433/250000)⟩, ⟨16,3,false,(859777/1000000)⟩, ⟨16,4,false,(195051/500000)⟩, ⟨16,8,true,(346487/500000)⟩, ⟨16,9,true,(478047/500000)⟩, ⟨17,8,false,(872583/1000000)⟩, ⟨18,12,false,(427553/500000)⟩, ⟨19,5,false,(436783/500000)⟩, ⟨20,13,true,(345983/1000000)⟩, ⟨23,5,true,(807473/1000000)⟩, ⟨24,1,false,(96407/500000)⟩, ⟨24,3,true,(25263/31250)⟩, ⟨25,2,true,(5323/12500)⟩, ⟨0,0,true,(109621/500000)⟩, ⟨1,0,false,(97809/250000)⟩, ⟨1,1,true,(142131/1000000)⟩]

theorem cuts9_checked : refineBox factors box8 cuts9 = some box9 := by
  decide +kernel

def box10 : Box := [((109621/500000),(97809/250000)), ((142131/1000000),(96407/500000)), ((5323/12500),(70527/125000)), ((25263/31250),(85943/100000)), ((42199/200000),(387157/1000000)), ((807473/1000000),(436783/500000)), ((138057/500000),(432989/1000000)), ((6861/31250),(502299/1000000)), ((696421/1000000),(174447/200000)), ((38289/40000),1), ((23/25),1), ((6861/31250),(7477/20000)), ((153011/200000),(42733/50000)), ((345983/1000000),(48083/100000))]

def cuts10 : List Cut := [⟨2,7,false,(502299/1000000)⟩, ⟨6,7,true,(6861/31250)⟩, ⟨7,11,true,(6861/31250)⟩, ⟨11,2,false,(70527/125000)⟩, ⟨11,11,false,(7477/20000)⟩, ⟨12,12,true,(153011/200000)⟩, ⟨12,13,false,(48083/100000)⟩, ⟨13,4,true,(42199/200000)⟩, ⟨14,6,false,(432989/1000000)⟩, ⟨15,6,true,(138057/500000)⟩, ⟨16,3,false,(85943/100000)⟩, ⟨16,4,false,(387157/1000000)⟩, ⟨16,8,true,(696421/1000000)⟩, ⟨16,9,true,(38289/40000)⟩, ⟨17,8,false,(174447/200000)⟩, ⟨18,12,false,(42733/50000)⟩]

theorem cuts10_checked : refineBox factors box9 cuts10 = some box10 := by
  decide +kernel

def box11 : Box := [((110167/500000),(389861/1000000)), ((142491/1000000),(192489/1000000)), ((213057/500000),(281659/500000)), ((808981/1000000),(85943/100000)), ((42199/200000),(387157/1000000)), ((25263/31250),(174601/200000)), ((138057/500000),(432989/1000000)), ((110261/500000),(25009/50000)), ((696421/1000000),(174447/200000)), ((38289/40000),1), ((23/25),1), ((110261/500000),(373271/1000000)), ((766719/1000000),(42733/50000)), ((13921/40000),(239861/500000))]

def cuts11 : List Cut := [⟨19,5,false,(174601/200000)⟩, ⟨20,13,true,(13921/40000)⟩, ⟨23,5,true,(25263/31250)⟩, ⟨24,1,false,(192489/1000000)⟩, ⟨24,3,true,(808981/1000000)⟩, ⟨25,2,true,(213057/500000)⟩, ⟨0,0,true,(110167/500000)⟩, ⟨1,0,false,(389861/1000000)⟩, ⟨1,1,true,(142491/1000000)⟩, ⟨2,7,false,(25009/50000)⟩, ⟨6,7,true,(110261/500000)⟩, ⟨7,11,true,(110261/500000)⟩, ⟨11,2,false,(281659/500000)⟩, ⟨11,11,false,(373271/1000000)⟩, ⟨12,12,true,(766719/1000000)⟩, ⟨12,13,false,(239861/500000)⟩]

theorem cuts11_checked : refineBox factors box10 cuts11 = some box11 := by
  decide +kernel

def box12 : Box := [((220993/1000000),(389861/1000000)), ((142491/1000000),(96147/500000)), ((213139/500000),(281659/500000)), ((20233/25000),(859223/1000000)), ((10581/50000),(385373/1000000)), ((808981/1000000),(218167/250000)), ((27751/100000),(431471/1000000)), ((110261/500000),(25009/50000)), ((349241/500000),(34881/40000)), ((9579/10000),1), ((23/25),1), ((110261/500000),(373271/1000000)), ((766719/1000000),(106799/125000)), ((349243/1000000),(239861/500000))]

def cuts12 : List Cut := [⟨13,4,true,(10581/50000)⟩, ⟨14,6,false,(431471/1000000)⟩, ⟨15,6,true,(27751/100000)⟩, ⟨16,3,false,(859223/1000000)⟩, ⟨16,4,false,(385373/1000000)⟩, ⟨16,8,true,(349241/500000)⟩, ⟨16,9,true,(9579/10000)⟩, ⟨17,8,false,(34881/40000)⟩, ⟨18,12,false,(106799/125000)⟩, ⟨19,5,false,(218167/250000)⟩, ⟨20,13,true,(349243/1000000)⟩, ⟨23,5,true,(808981/1000000)⟩, ⟨24,1,false,(96147/500000)⟩, ⟨24,3,true,(20233/25000)⟩, ⟨25,2,true,(213139/500000)⟩, ⟨0,0,true,(220993/1000000)⟩]

theorem cuts12_checked : refineBox factors box11 cuts12 = some box12 := by
  decide +kernel

def box13 : Box := [((220993/1000000),(194517/500000)), ((142709/1000000),(96147/500000)), ((213139/500000),(70347/125000)), ((20233/25000),(429549/500000)), ((211993/1000000),(384297/1000000)), ((808981/1000000),(218167/250000)), ((278347/1000000),(430551/1000000)), ((221107/1000000),(498907/1000000)), ((699721/1000000),(34881/40000)), ((479153/500000),1), ((23/25),1), ((221107/1000000),(14917/40000)), ((23991/31250),(106799/125000)), ((349243/1000000),(479057/1000000))]

def cuts13 : List Cut := [⟨1,0,false,(194517/500000)⟩, ⟨1,1,true,(142709/1000000)⟩, ⟨2,7,false,(498907/1000000)⟩, ⟨6,7,true,(221107/1000000)⟩, ⟨7,11,true,(221107/1000000)⟩, ⟨11,2,false,(70347/125000)⟩, ⟨11,11,false,(14917/40000)⟩, ⟨12,12,true,(23991/31250)⟩, ⟨12,13,false,(479057/1000000)⟩, ⟨13,4,true,(211993/1000000)⟩, ⟨14,6,false,(430551/1000000)⟩, ⟨15,6,true,(278347/1000000)⟩, ⟨16,3,false,(429549/500000)⟩, ⟨16,4,false,(384297/1000000)⟩, ⟨16,8,true,(699721/1000000)⟩, ⟨16,9,true,(479153/500000)⟩]

theorem cuts13_checked : refineBox factors box12 cuts13 = some box13 := by
  decide +kernel

def box14 : Box := [((221393/1000000),(194267/500000)), ((142841/1000000),(12011/62500)), ((213189/500000),(562447/1000000)), ((404763/500000),(429549/500000)), ((211993/1000000),(384297/1000000)), ((20233/25000),(174493/200000)), ((278347/1000000),(430551/1000000)), ((110731/500000),(62267/125000)), ((699721/1000000),(871899/1000000)), ((479153/500000),1), ((23/25),1), ((110731/500000),(74543/200000)), ((23991/31250),(85423/100000)), ((349977/1000000),(479057/1000000))]

def cuts14 : List Cut := [⟨17,8,false,(871899/1000000)⟩, ⟨18,12,false,(85423/100000)⟩, ⟨19,5,false,(174493/200000)⟩, ⟨20,13,true,(349977/1000000)⟩, ⟨23,5,true,(20233/25000)⟩, ⟨24,1,false,(12011/62500)⟩, ⟨24,3,true,(404763/500000)⟩, ⟨25,2,true,(213189/500000)⟩, ⟨0,0,true,(221393/1000000)⟩, ⟨1,0,false,(194267/500000)⟩, ⟨1,1,true,(142841/1000000)⟩, ⟨2,7,false,(62267/125000)⟩, ⟨6,7,true,(110731/500000)⟩, ⟨7,11,true,(110731/500000)⟩, ⟨11,2,false,(562447/1000000)⟩, ⟨11,11,false,(74543/200000)⟩]

theorem cuts14_checked : refineBox factors box13 cuts14 = some box14 := by
  decide +kernel

def box15 : Box := [((221393/1000000),(194267/500000)), ((142841/1000000),(96053/500000)), ((213189/500000),(562447/1000000)), ((809651/1000000),(859023/1000000)), ((106109/500000),(95911/250000)), ((404763/500000),(436171/500000)), ((278853/1000000),(214997/500000)), ((110731/500000),(62267/125000)), ((700473/1000000),(435911/500000)), ((958551/1000000),1), ((23/25),1), ((110731/500000),(74543/200000)), ((768311/1000000),(213533/250000)), ((350423/1000000),(95731/200000))]

def cuts15 : List Cut := [⟨12,12,true,(768311/1000000)⟩, ⟨12,13,false,(95731/200000)⟩, ⟨13,4,true,(106109/500000)⟩, ⟨14,6,false,(214997/500000)⟩, ⟨15,6,true,(278853/1000000)⟩, ⟨16,3,false,(859023/1000000)⟩, ⟨16,4,false,(95911/250000)⟩, ⟨16,8,true,(700473/1000000)⟩, ⟨16,9,true,(958551/1000000)⟩, ⟨17,8,false,(435911/500000)⟩, ⟨18,12,false,(213533/250000)⟩, ⟨19,5,false,(436171/500000)⟩, ⟨20,13,true,(350423/1000000)⟩, ⟨23,5,true,(404763/500000)⟩, ⟨24,1,false,(96053/500000)⟩, ⟨24,3,true,(809651/1000000)⟩]

theorem cuts15_checked : refineBox factors box14 cuts15 = some box15 := by
  decide +kernel

def box16 : Box := [((55409/250000),(77647/200000)), ((142921/1000000),(96053/500000)), ((213219/500000),(562247/1000000)), ((809651/1000000),(429489/500000)), ((106177/500000),(191623/500000)), ((404763/500000),(436171/500000)), ((139579/500000),(85931/200000)), ((110839/500000),(62209/125000)), ((700473/1000000),(435911/500000)), ((958551/1000000),1), ((23/25),1), ((110839/500000),(37259/100000)), ((384337/500000),(213533/250000)), ((350423/1000000),(478413/1000000))]

def cuts16 : List Cut := [⟨25,2,true,(213219/500000)⟩, ⟨0,0,true,(55409/250000)⟩, ⟨1,0,false,(77647/200000)⟩, ⟨1,1,true,(142921/1000000)⟩, ⟨2,7,false,(62209/125000)⟩, ⟨6,7,true,(110839/500000)⟩, ⟨7,11,true,(110839/500000)⟩, ⟨11,2,false,(562247/1000000)⟩, ⟨11,11,false,(37259/100000)⟩, ⟨12,12,true,(384337/500000)⟩, ⟨12,13,false,(478413/1000000)⟩, ⟨13,4,true,(106177/500000)⟩, ⟨14,6,false,(85931/200000)⟩, ⟨15,6,true,(139579/500000)⟩, ⟨16,3,false,(429489/500000)⟩, ⟨16,4,false,(191623/500000)⟩]

theorem cuts16_checked : refineBox factors box15 cuts16 = some box16 := by
  decide +kernel

def box17 : Box := [((27723/125000),(77611/200000)), ((14297/100000),(3001/15625)), ((213237/500000),(562247/1000000)), ((404863/500000),(429489/500000)), ((106177/500000),(191623/500000)), ((809651/1000000),(218067/250000)), ((139579/500000),(85931/200000)), ((22181/100000),(49739/100000)), ((70093/100000),(34871/40000)), ((9587/10000),1), ((23/25),1), ((22181/100000),(37259/100000)), ((384337/500000),(106759/125000)), ((350693/1000000),(478413/1000000))]

def cuts17 : List Cut := [⟨16,8,true,(70093/100000)⟩, ⟨16,9,true,(9587/10000)⟩, ⟨17,8,false,(34871/40000)⟩, ⟨18,12,false,(106759/125000)⟩, ⟨19,5,false,(218067/250000)⟩, ⟨20,13,true,(350693/1000000)⟩, ⟨23,5,true,(809651/1000000)⟩, ⟨24,1,false,(3001/15625)⟩, ⟨24,3,true,(404863/500000)⟩, ⟨25,2,true,(213237/500000)⟩, ⟨0,0,true,(27723/125000)⟩, ⟨1,0,false,(77611/200000)⟩, ⟨1,1,true,(14297/100000)⟩, ⟨2,7,false,(49739/100000)⟩, ⟨6,7,true,(22181/100000)⟩, ⟨7,11,true,(22181/100000)⟩]

theorem cuts17_checked : refineBox factors box16 cuts17 = some box17 := by
  decide +kernel

def box18 : Box := [((27723/125000),(77611/200000)), ((14297/100000),(3001/15625)), ((213237/500000),(4497/8000)), ((404863/500000),(17179/20000)), ((212437/1000000),(383007/1000000)), ((404863/500000),(436111/500000)), ((17459/62500),(53681/125000)), ((22181/100000),(49739/100000)), ((140241/200000),(435873/500000)), ((95879/100000),1), ((23/25),1), ((22181/100000),(186257/500000)), ((384447/500000),(213509/250000)), ((350859/1000000),(95653/200000))]

def cuts18 : List Cut := [⟨11,2,false,(4497/8000)⟩, ⟨11,11,false,(186257/500000)⟩, ⟨12,12,true,(384447/500000)⟩, ⟨12,13,false,(95653/200000)⟩, ⟨13,4,true,(212437/1000000)⟩, ⟨14,6,false,(53681/125000)⟩, ⟨15,6,true,(17459/62500)⟩, ⟨16,3,false,(17179/20000)⟩, ⟨16,4,false,(383007/1000000)⟩, ⟨16,8,true,(140241/200000)⟩, ⟨16,9,true,(95879/100000)⟩, ⟨17,8,false,(435873/500000)⟩, ⟨18,12,false,(213509/250000)⟩, ⟨19,5,false,(436111/500000)⟩, ⟨20,13,true,(350859/1000000)⟩, ⟨23,5,true,(404863/500000)⟩]

theorem cuts18_checked : refineBox factors box17 cuts18 = some box18 := by
  decide +kernel

def box19 : Box := [((110937/500000),(387941/1000000)), ((143/1000),(192037/1000000)), ((6664/15625),(562051/1000000)), ((809773/1000000),(17179/20000)), ((212487/1000000),(383007/1000000)), ((404863/500000),(436111/500000)), ((139729/500000),(429323/1000000)), ((22189/100000),(99443/200000)), ((140241/200000),(435873/500000)), ((95879/100000),1), ((23/25),1), ((22189/100000),(372467/1000000)), ((769029/1000000),(213509/250000)), ((350859/1000000),(14943/31250))]

def cuts19 : List Cut := [⟨24,1,false,(192037/1000000)⟩, ⟨24,3,true,(809773/1000000)⟩, ⟨25,2,true,(6664/15625)⟩, ⟨0,0,true,(110937/500000)⟩, ⟨1,0,false,(387941/1000000)⟩, ⟨1,1,true,(143/1000)⟩, ⟨2,7,false,(99443/200000)⟩, ⟨6,7,true,(22189/100000)⟩, ⟨7,11,true,(22189/100000)⟩, ⟨11,2,false,(562051/1000000)⟩, ⟨11,11,false,(372467/1000000)⟩, ⟨12,12,true,(769029/1000000)⟩, ⟨12,13,false,(14943/31250)⟩, ⟨13,4,true,(212487/1000000)⟩, ⟨14,6,false,(429323/1000000)⟩, ⟨15,6,true,(139729/500000)⟩]

theorem cuts19_checked : refineBox factors box18 cuts19 = some box19 := by
  decide +kernel

def box20 : Box := [((22193/100000),(12121/31250)), ((71509/500000),(192021/1000000)), ((42651/100000),(562051/1000000)), ((809801/1000000),(858933/1000000)), ((212487/1000000),(382857/1000000)), ((809773/1000000),(436097/500000)), ((139729/500000),(429323/1000000)), ((22189/100000),(49711/100000)), ((10959/15625),(871729/1000000)), ((479423/500000),1), ((23/25),1), ((22189/100000),(372467/1000000)), ((769029/1000000),(854013/1000000)), ((350959/1000000),(14943/31250))]

def cuts20 : List Cut := [⟨16,3,false,(858933/1000000)⟩, ⟨16,4,false,(382857/1000000)⟩, ⟨16,8,true,(10959/15625)⟩, ⟨16,9,true,(479423/500000)⟩, ⟨17,8,false,(871729/1000000)⟩, ⟨18,12,false,(854013/1000000)⟩, ⟨19,5,false,(436097/500000)⟩, ⟨20,13,true,(350959/1000000)⟩, ⟨23,5,true,(809773/1000000)⟩, ⟨24,1,false,(192021/1000000)⟩, ⟨24,3,true,(809801/1000000)⟩, ⟨25,2,true,(42651/100000)⟩, ⟨0,0,true,(22193/100000)⟩, ⟨1,0,false,(12121/31250)⟩, ⟨1,1,true,(71509/500000)⟩, ⟨2,7,false,(49711/100000)⟩]

theorem cuts20_checked : refineBox factors box19 cuts20 = some box20 := by
  decide +kernel

def box21 : Box := [((22193/100000),(12121/31250)), ((71509/500000),(192021/1000000)), ((42651/100000),(281003/500000)), ((809801/1000000),(858923/1000000)), ((212517/1000000),(23923/62500)), ((809773/1000000),(872177/1000000)), ((279527/1000000),(214623/500000)), ((221939/1000000),(49711/100000)), ((350739/500000),(435859/500000)), ((958879/1000000),1), ((23/25),1), ((221939/1000000),(372439/1000000)), ((769111/1000000),(427/500)), ((350959/1000000),(478119/1000000))]

def cuts21 : List Cut := [⟨6,7,true,(221939/1000000)⟩, ⟨7,11,true,(221939/1000000)⟩, ⟨11,2,false,(281003/500000)⟩, ⟨11,11,false,(372439/1000000)⟩, ⟨12,12,true,(769111/1000000)⟩, ⟨12,13,false,(478119/1000000)⟩, ⟨13,4,true,(212517/1000000)⟩, ⟨14,6,false,(214623/500000)⟩, ⟨15,6,true,(279527/1000000)⟩, ⟨16,3,false,(858923/1000000)⟩, ⟨16,4,false,(23923/62500)⟩, ⟨16,8,true,(350739/500000)⟩, ⟨16,9,true,(958879/1000000)⟩, ⟨17,8,false,(435859/500000)⟩, ⟨18,12,false,(427/500)⟩, ⟨19,5,false,(872177/1000000)⟩]

theorem cuts21_checked : refineBox factors box20 cuts21 = some box21 := by
  decide +kernel

def box22 : Box := [((221963/1000000),(387833/1000000)), ((143029/1000000),(48003/250000)), ((213259/500000),(280989/500000)), ((404909/500000),(858923/1000000)), ((26567/125000),(23923/62500)), ((809801/1000000),(872177/1000000)), ((279527/1000000),(214623/500000)), ((221969/1000000),(497047/1000000)), ((350739/500000),(435859/500000)), ((958879/1000000),1), ((23/25),1), ((221969/1000000),(186211/500000)), ((19229/25000),(427/500)), ((17551/50000),(478087/1000000))]

def cuts22 : List Cut := [⟨20,13,true,(17551/50000)⟩, ⟨23,5,true,(809801/1000000)⟩, ⟨24,1,false,(48003/250000)⟩, ⟨24,3,true,(404909/500000)⟩, ⟨25,2,true,(213259/500000)⟩, ⟨0,0,true,(221963/1000000)⟩, ⟨1,0,false,(387833/1000000)⟩, ⟨1,1,true,(143029/1000000)⟩, ⟨2,7,false,(497047/1000000)⟩, ⟨6,7,true,(221969/1000000)⟩, ⟨7,11,true,(221969/1000000)⟩, ⟨11,2,false,(280989/500000)⟩, ⟨11,11,false,(186211/500000)⟩, ⟨12,12,true,(19229/25000)⟩, ⟨12,13,false,(478087/1000000)⟩, ⟨13,4,true,(26567/125000)⟩]

theorem cuts22_checked : refineBox factors box21 cuts22 = some box22 := by
  decide +kernel

def box23 : Box := [((6937/31250),(12119/31250)), ((143029/1000000),(96003/500000)), ((426523/1000000),(280989/500000)), ((809829/1000000),(858917/1000000)), ((26567/125000),(382713/1000000)), ((404909/500000),(872167/1000000)), ((17473/62500),(429199/1000000)), ((221969/1000000),(497047/1000000)), ((701541/1000000),(27241/31250)), ((9589/10000),1), ((23/25),1), ((221969/1000000),(186211/500000)), ((19229/25000),(106749/125000)), ((175529/500000),(478087/1000000))]

def cuts23 : List Cut := [⟨14,6,false,(429199/1000000)⟩, ⟨15,6,true,(17473/62500)⟩, ⟨16,3,false,(858917/1000000)⟩, ⟨16,4,false,(382713/1000000)⟩, ⟨16,8,true,(701541/1000000)⟩, ⟨16,9,true,(9589/10000)⟩, ⟨17,8,false,(27241/31250)⟩, ⟨18,12,false,(106749/125000)⟩, ⟨19,5,false,(872167/1000000)⟩, ⟨20,13,true,(175529/500000)⟩, ⟨23,5,true,(404909/500000)⟩, ⟨24,1,false,(96003/500000)⟩, ⟨24,3,true,(809829/1000000)⟩, ⟨25,2,true,(426523/1000000)⟩, ⟨0,0,true,(6937/31250)⟩, ⟨1,0,false,(12119/31250)⟩]

theorem cuts23_checked : refineBox factors box22 cuts23 = some box23 := by
  decide +kernel

def box24 : Box := [((6937/31250),(12119/31250)), ((35759/250000),(96003/500000)), ((426523/1000000),(280981/500000)), ((809829/1000000),(858913/1000000)), ((212547/1000000),(382679/1000000)), ((404909/500000),(872167/1000000)), ((139797/500000),(107293/250000)), ((221987/1000000),(31063/62500)), ((35079/50000),(217927/250000)), ((958913/1000000),1), ((23/25),1), ((221987/1000000),(93103/250000)), ((769191/1000000),(106749/125000)), ((175529/500000),(478067/1000000))]

def cuts24 : List Cut := [⟨1,1,true,(35759/250000)⟩, ⟨2,7,false,(31063/62500)⟩, ⟨6,7,true,(221987/1000000)⟩, ⟨7,11,true,(221987/1000000)⟩, ⟨11,2,false,(280981/500000)⟩, ⟨11,11,false,(93103/250000)⟩, ⟨12,12,true,(769191/1000000)⟩, ⟨12,13,false,(478067/1000000)⟩, ⟨13,4,true,(212547/1000000)⟩, ⟨14,6,false,(107293/250000)⟩, ⟨15,6,true,(139797/500000)⟩, ⟨16,3,false,(858913/1000000)⟩, ⟨16,4,false,(382679/1000000)⟩, ⟨16,8,true,(35079/50000)⟩, ⟨16,9,true,(958913/1000000)⟩, ⟨17,8,false,(217927/250000)⟩]

theorem cuts24_checked : refineBox factors box23 cuts24 = some box24 := by
  decide +kernel

def box25 : Box := [((55499/250000),(24237/62500)), ((447/3125),(96001/500000)), ((213263/500000),(561951/1000000)), ((161967/200000),(858913/1000000)), ((212547/1000000),(382679/1000000)), ((809829/1000000),(872161/1000000)), ((139797/500000),(107293/250000)), ((110999/500000),(62123/125000)), ((35079/50000),(217927/250000)), ((958913/1000000),1), ((23/25),1), ((110999/500000),(74481/200000)), ((769209/1000000),(853987/1000000)), ((8777/25000),(478067/1000000))]

def cuts25 : List Cut := [⟨18,12,false,(853987/1000000)⟩, ⟨19,5,false,(872161/1000000)⟩, ⟨20,13,true,(8777/25000)⟩, ⟨23,5,true,(809829/1000000)⟩, ⟨24,1,false,(96001/500000)⟩, ⟨24,3,true,(161967/200000)⟩, ⟨25,2,true,(213263/500000)⟩, ⟨0,0,true,(55499/250000)⟩, ⟨1,0,false,(24237/62500)⟩, ⟨1,1,true,(447/3125)⟩, ⟨2,7,false,(62123/125000)⟩, ⟨6,7,true,(110999/500000)⟩, ⟨7,11,true,(110999/500000)⟩, ⟨11,2,false,(561951/1000000)⟩, ⟨11,11,false,(74481/200000)⟩, ⟨12,12,true,(769209/1000000)⟩]

theorem cuts25_checked : refineBox factors box24 cuts25 = some box25 := by
  decide +kernel

def box26 : Box := [((55499/250000),(24237/62500)), ((447/3125),(24/125)), ((13329/31250),(561951/1000000)), ((809839/1000000),(85891/100000)), ((42511/200000),(19133/50000)), ((161967/200000),(872157/1000000)), ((27961/100000),(429153/1000000)), ((110999/500000),(62123/125000)), ((701603/1000000),(174341/200000)), ((23973/25000),1), ((23/25),1), ((110999/500000),(74481/200000)), ((769209/1000000),(853983/1000000)), ((175547/500000),(95611/200000))]

def cuts26 : List Cut := [⟨12,13,false,(95611/200000)⟩, ⟨13,4,true,(42511/200000)⟩, ⟨14,6,false,(429153/1000000)⟩, ⟨15,6,true,(27961/100000)⟩, ⟨16,3,false,(85891/100000)⟩, ⟨16,4,false,(19133/50000)⟩, ⟨16,8,true,(701603/1000000)⟩, ⟨16,9,true,(23973/25000)⟩, ⟨17,8,false,(174341/200000)⟩, ⟨18,12,false,(853983/1000000)⟩, ⟨19,5,false,(872157/1000000)⟩, ⟨20,13,true,(175547/500000)⟩, ⟨23,5,true,(161967/200000)⟩, ⟨24,1,false,(24/125)⟩, ⟨24,3,true,(809839/1000000)⟩, ⟨25,2,true,(13329/31250)⟩]

theorem cuts26_checked : refineBox factors box25 cuts26 = some box26 := by
  decide +kernel

def box27 : Box := [((55501/250000),(193891/500000)), ((143043/1000000),(24/125)), ((13329/31250),(112389/200000)), ((809839/1000000),(858909/1000000)), ((212559/1000000),(191323/500000)), ((161967/200000),(872157/1000000)), ((13981/50000),(429143/1000000)), ((44401/200000),(62121/125000)), ((350809/500000),(174341/200000)), ((23973/25000),1), ((23/25),1), ((44401/200000),(931/2500)), ((769221/1000000),(853983/1000000)), ((175547/500000),(95609/200000))]

def cuts27 : List Cut := [⟨0,0,true,(55501/250000)⟩, ⟨1,0,false,(193891/500000)⟩, ⟨1,1,true,(143043/1000000)⟩, ⟨2,7,false,(62121/125000)⟩, ⟨6,7,true,(44401/200000)⟩, ⟨7,11,true,(44401/200000)⟩, ⟨11,2,false,(112389/200000)⟩, ⟨11,11,false,(931/2500)⟩, ⟨12,12,true,(769221/1000000)⟩, ⟨12,13,false,(95609/200000)⟩, ⟨13,4,true,(212559/1000000)⟩, ⟨14,6,false,(429143/1000000)⟩, ⟨15,6,true,(13981/50000)⟩, ⟨16,3,false,(858909/1000000)⟩, ⟨16,4,false,(191323/500000)⟩, ⟨16,8,true,(350809/500000)⟩]

theorem cuts27_checked : refineBox factors box26 cuts27 = some box27 := by
  decide +kernel

def box28 : Box := [((55501/250000),(193891/500000)), ((143043/1000000),(191999/1000000)), ((42653/100000),(112389/200000)), ((404921/500000),(858909/1000000)), ((212559/1000000),(191323/500000)), ((809839/1000000),(436077/500000)), ((13981/50000),(429143/1000000)), ((44401/200000),(62121/125000)), ((350809/500000),(108963/125000)), ((38357/40000),1), ((23/25),1), ((44401/200000),(931/2500)), ((769221/1000000),(426991/500000)), ((351103/1000000),(95609/200000))]

def cuts28 : List Cut := [⟨16,9,true,(38357/40000)⟩, ⟨17,8,false,(108963/125000)⟩, ⟨18,12,false,(426991/500000)⟩, ⟨19,5,false,(436077/500000)⟩, ⟨20,13,true,(351103/1000000)⟩, ⟨23,5,true,(809839/1000000)⟩, ⟨24,1,false,(191999/1000000)⟩, ⟨24,3,true,(404921/500000)⟩, ⟨25,2,true,(42653/100000)⟩]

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
      [(1,[4, 5]), (-1,[0, 4])] ((2487772969/10000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep1Signs : List SFact := Bracket.fact (7,8,0) false :: refinedStep0Signs

theorem refinedStep1_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep0Signs) : AllHold (SFact.Holds W) refinedStep1Signs := by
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((12582998083/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep2Signs : List SFact := Bracket.fact (7,8,2) false :: refinedStep1Signs

theorem refinedStep2_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep1Signs) : AllHold (SFact.Holds W) refinedStep2Signs := by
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((12582998083/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep3Signs : List SFact := Bracket.fact (7,8,3) false :: refinedStep2Signs

theorem refinedStep3_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep2Signs) : AllHold (SFact.Holds W) refinedStep3Signs := by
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((12582998083/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep4Signs : List SFact := Bracket.fact (7,8,5) false :: refinedStep3Signs

theorem refinedStep4_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep3Signs) : AllHold (SFact.Holds W) refinedStep4Signs := by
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((12582998083/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep5Signs : List SFact := Bracket.fact (7,8,1) false :: refinedStep4Signs

theorem refinedStep5_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep4Signs) : AllHold (SFact.Holds W) refinedStep5Signs := by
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((12582998083/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep6Signs : List SFact := Bracket.fact (7,8,9) false :: refinedStep5Signs

theorem refinedStep6_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep5Signs) : AllHold (SFact.Holds W) refinedStep6Signs := by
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((12582998083/62500000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep7Signs : List SFact := Bracket.fact (7,9,0) false :: refinedStep6Signs

theorem refinedStep7_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep6Signs) : AllHold (SFact.Holds W) refinedStep7Signs := by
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
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((184081009781/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep8Signs : List SFact := Bracket.fact (7,9,2) false :: refinedStep7Signs

theorem refinedStep8_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep7Signs) : AllHold (SFact.Holds W) refinedStep8Signs := by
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
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((184081009781/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep9Signs : List SFact := Bracket.fact (7,9,3) false :: refinedStep8Signs

theorem refinedStep9_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep8Signs) : AllHold (SFact.Holds W) refinedStep9Signs := by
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
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((184081009781/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep10Signs : List SFact := Bracket.fact (7,9,5) false :: refinedStep9Signs

theorem refinedStep10_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep9Signs) : AllHold (SFact.Holds W) refinedStep10Signs := by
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
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((184081009781/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep11Signs : List SFact := Bracket.fact (7,9,1) false :: refinedStep10Signs

theorem refinedStep11_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep10Signs) : AllHold (SFact.Holds W) refinedStep11Signs := by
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
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((184081009781/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep12 : List (Plucker × SFact) :=
  [(⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false),
    (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false),
    (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨3,0,5,6,7⟩, Bracket.fact (3,6,7) false),
    (⟨4,0,2,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,0,2,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,0,2,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,3,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨5,0,3,6,8⟩, Bracket.fact (5,6,8) true),
    (⟨5,0,3,6,9⟩, Bracket.fact (5,6,9) true),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨6,3,4,7,8⟩, Bracket.fact (6,7,8) false),
    (⟨6,3,4,7,9⟩, Bracket.fact (6,7,9) false)]

def refinedStep12Signs : List SFact := (applyTrace refinedStep11Signs refinedStep12).getD []

theorem refinedStep12_checked : applyTrace refinedStep11Signs refinedStep12 = some refinedStep12Signs := by
  decide +kernel

def refinedStep13Signs : List SFact := Bracket.fact (2,5,6) false :: refinedStep12Signs

theorem refinedStep13_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep12Signs) : AllHold (SFact.Holds W) refinedStep13Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 2) (V 5) (V 6) < 0
    have hne := p.area_ne 2 5 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 6) (V 0) (V 2) (V 5) :=
      ⟨(show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (5,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 0 2 5 6 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 5 true
      [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((132964237477/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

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
      [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((79613/125000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [Bool.false_eq_true,ite_false] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep15Signs : List SFact := Bracket.fact (9,6,0) false :: refinedStep14Signs

theorem refinedStep15_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep14Signs) : AllHold (SFact.Holds W) refinedStep15Signs := by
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
      [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((230557619/1250000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep16 : List (Plucker × SFact) :=
  [(⟨6,0,2,1,8⟩, Bracket.fact (6,1,8) false),
    (⟨6,0,2,1,9⟩, Bracket.fact (6,1,9) false)]

def refinedStep16Signs : List SFact := (applyTrace refinedStep15Signs refinedStep16).getD []

theorem refinedStep16_checked : applyTrace refinedStep15Signs refinedStep16 = some refinedStep16Signs := by
  decide +kernel

def refinedStep17Signs : List SFact := Bracket.fact (1,8,9) true :: refinedStep16Signs

theorem refinedStep17_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep16Signs) : AllHold (SFact.Holds W) refinedStep17Signs := by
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
      [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((32949696319/50000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [Bool.false_eq_true,ite_false] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedSigns : List SFact := refinedStep17Signs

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
  have hs13 := applyTrace_sound hs12 refinedStep12_checked
  have hs14 := refinedStep13_sound p hbox hs13
  have hs15 := refinedStep14_sound p hbox hs14
  have hs16 := refinedStep15_sound p hbox hs15
  have hs17 := applyTrace_sound hs16 refinedStep16_checked
  have hs18 := refinedStep17_sound p hbox hs17
  exact hs18

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rppppm
