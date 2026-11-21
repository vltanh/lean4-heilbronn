module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! The fixed sign and coordinate row `rppppp` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rppppp

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

def assumptions : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) true, Bracket.fact (3,5,6) true, Bracket.fact (0,4,6) true]

def starting : List SFact := assumptions ++ startingSigns

def initialStep0 : List (Plucker × SFact) :=
  [(⟨0,2,4,6,8⟩, Bracket.fact (0,6,8) false),
    (⟨0,2,4,6,9⟩, Bracket.fact (0,6,9) false),
    (⟨0,2,4,7,8⟩, Bracket.fact (0,7,8) false),
    (⟨0,2,4,7,9⟩, Bracket.fact (0,7,9) false),
    (⟨0,2,5,6,7⟩, Bracket.fact (0,5,6) false),
    (⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false),
    (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨2,0,4,7,8⟩, Bracket.fact (2,7,8) false),
    (⟨2,0,4,7,9⟩, Bracket.fact (2,7,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false),
    (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨3,0,4,7,8⟩, Bracket.fact (3,7,8) false),
    (⟨3,0,4,7,9⟩, Bracket.fact (3,7,9) false),
    (⟨3,0,5,6,7⟩, Bracket.fact (3,6,7) false),
    (⟨4,0,5,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,0,5,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,0,5,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,3,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨5,0,3,6,8⟩, Bracket.fact (5,6,8) true),
    (⟨5,0,3,6,9⟩, Bracket.fact (5,6,9) true),
    (⟨5,0,4,7,8⟩, Bracket.fact (5,7,8) false),
    (⟨5,0,4,7,9⟩, Bracket.fact (5,7,9) false),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨1,0,4,7,8⟩, Bracket.fact (1,7,8) false),
    (⟨1,0,4,7,9⟩, Bracket.fact (1,7,9) false),
    (⟨6,0,3,7,8⟩, Bracket.fact (6,7,8) false),
    (⟨6,0,3,7,9⟩, Bracket.fact (6,7,9) false)]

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

def factor2 : Polynomial := [(-1,[0]), (1,[7]), (1,[0, 6]), (-1,[3, 6]), ((-93/1000),[])]

def factor3 : Polynomial := [(-1,[0]), (1,[9]), (1,[0, 8]), (-1,[3, 8]), ((-279/1000),[])]

def factor4 : Polynomial := [(-1,[0, 4]), (1,[4, 5]), ((-93/1000),[])]

def factor5 : Polynomial := [(-1,[0, 6]), (1,[5, 6]), ((-93/1000),[])]

def factor6 : Polynomial := [(-1,[0, 6]), (1,[6, 9]), (1,[0, 8]), (-1,[7, 8]), ((-93/1000),[])]

def factor7 : Polynomial := [(-1,[0, 10]), (1,[10, 13]), (1,[0, 12]), (-1,[11, 12]), ((-93/1000),[])]

def factor8 : Polynomial := [(-1,[1, 11]), (1,[2, 11]), ((-93/1000),[])]

def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (-1,[2, 3]), (1,[3, 10]), ((-279/1000),[])]

def factor10 : Polynomial := [(-1,[13]), (1,[2, 13]), (-1,[2, 3]), (1,[3, 12]), ((-93/1000),[])]

def factor11 : Polynomial := [(1,[2]), (-1,[2, 5]), (1,[4, 5]), ((-279/1000),[])]

def factor12 : Polynomial := [(1,[2]), (-1,[6]), (-1,[2, 7]), (1,[4, 7]), ((-93/1000),[])]

def factor13 : Polynomial := [(1,[2, 7]), (-1,[2, 5]), (1,[5, 6]), ((-93/1000),[])]

def factor14 : Polynomial := [(1,[8]), (1,[9]), (1,[3, 4]), (-1,[4, 9]), (-1,[3, 8]), ((-1093/1000),[])]

def factor15 : Polynomial := [(1,[5]), (-1,[7]), (1,[3, 6]), (-1,[5, 6]), ((-93/1000),[])]

def factor16 : Polynomial := [(1,[9]), (-1,[11]), (-1,[3, 8]), (1,[8, 11]), (1,[3, 10]), (-1,[9, 10]), ((-93/1000),[])]

def factor17 : Polynomial := [(-1,[11]), (1,[13]), (1,[3, 10]), (-1,[10, 13]), (-1,[3, 12]), (1,[11, 12]), ((-93/1000),[])]

def factor18 : Polynomial := [(1,[6]), (-1,[4, 7]), (1,[4, 5]), (-1,[5, 6]), ((-93/1000),[])]

def factor19 : Polynomial := [(1,[8]), (-1,[4, 9]), (1,[4, 5]), (-1,[5, 8]), ((-93/1000),[])]

def factor20 : Polynomial := [(-1,[6]), (1,[8]), (-1,[4, 9]), (1,[6, 9]), (1,[4, 7]), (-1,[7, 8]), ((-93/1000),[])]

def factor21 : Polynomial := [(-1,[5, 6]), (1,[6, 9]), (1,[5, 8]), (-1,[7, 8]), ((-93/1000),[])]

def factor22 : Polynomial := [(-1,[6, 13]), (-1,[7, 10]), (1,[10, 13]), (1,[7, 12]), (1,[6, 11]), (-1,[11, 12]), ((-93/1000),[])]

def factor23 : Polynomial := [(3,[11]), (-11,[13]), (11,[2, 13]), (-8,[2, 3]), (11,[3, 12]), (-3,[2, 11]), (-3,[3, 10])]

def factor24 : Polynomial := [(5,[5]), (3,[11]), (-11,[13]), (11,[3, 12]), (-11,[5, 12]), (3,[2, 5]), (-3,[2, 3]), (-3,[3, 10]), (3,[5, 10])]

def factor25 : Polynomial := [(1,[5]), (-1,[3])]

def factor26 : Polynomial := [(1,[3]), (-1,[3, 1]), ((-347/500),[])]

def factor27 : Polynomial := [(1,[5, 2]), ((-93/250),[])]

def factor28 : Polynomial := [(11,[12]), (-5,[2]), (-3,[10]), (-3,[])]

def factor29 : Polynomial := [(-11,[13]), (5,[3]), (3,[11])]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]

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
  have hb := p.signed_clearance 0 4 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,4,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor2,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor3_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor3.eval z := by
  have hb := p.one_cost 0 4 7 6 (by decide) (triangleTests_sound (a := 0) (b := 4) (c := 7) (x := 6) hs (by decide +kernel))
  norm_num [factor3,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor4_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor4.eval z := by
  have hb := p.signed_clearance 0 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,5,1)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor4,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor5_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor5.eval z := by
  have hb := p.signed_clearance 0 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,1,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor5,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor6_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor6.eval z := by
  have hb := p.signed_clearance 0 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor6,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor7_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor7.eval z := by
  have hb := p.signed_clearance 0 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor7,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor8_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor8.eval z := by
  have hb := p.signed_clearance 2 3 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor8,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor9_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor9.eval z := by
  have hb := p.one_cost 3 8 4 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
  norm_num [factor9,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor10_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor10.eval z := by
  have hb := p.signed_clearance 3 4 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor10,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor11_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor11.eval z := by
  have hb := p.one_cost 3 5 1 6 (by decide) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel))
  norm_num [factor11,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor12_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor12.eval z := by
  have hb := p.signed_clearance 3 5 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,5,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor12,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor13_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor13.eval z := by
  have hb := p.signed_clearance 3 1 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,1,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor13,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor14_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor14.eval z := by
  have hb := p.signed_clearance 4 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor14,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor15_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor15.eval z := by
  have hb := p.signed_clearance 4 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,1,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor15,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor16_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor16.eval z := by
  have hb := p.signed_clearance 4 7 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor16,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor17_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor17.eval z := by
  have hb := p.signed_clearance 4 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor17,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor18_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor18.eval z := by
  have hb := p.signed_clearance 5 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.signed_clearance 5 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,6,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor20,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor21_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor21.eval z := by
  have hb := p.signed_clearance 1 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor21,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor22_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor22.eval z := by
  have hb := p.signed_clearance 6 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor22,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor23_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor23.eval z := by
  have hb := (p.barycentric_line (V 3) (V 4)).2
  change 11*sarea (V 3) (V 4) (V 9) ≤ max (3*sarea (V 3) (V 4) (V 3)) (5*sarea (V 3) (V 4) (V 3)) + max (3*sarea (V 3) (V 4) (V 4)) (5*sarea (V 3) (V 4) (V 4)) + max (3*sarea (V 3) (V 4) (V 8)) (5*sarea (V 3) (V 4) (V 8)) at hb
  have hcR : 5*Bracket.eval W (3,4,8) ≤ 3*Bracket.eval W (3,4,8) := by
    have hd : Bracket.eval W (3,4,8) < 0 := (show OrientHolds false (Bracket.eval W (3,4,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 3) (V 4) (V 8) ≤ 3*sarea (V 3) (V 4) (V 8) at hcR
  simp only [sarea_self₁₃, sarea_self₂₃, mul_zero, min_self, max_self, max_eq_left hcR] at hb
  norm_num [factor23,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor24_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor24.eval z := by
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
  simp only [sarea_self₁₃, sarea_self₂₃, mul_zero, min_self, max_self, min_eq_left hcC, min_eq_left hcR] at hb
  norm_num [factor24,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor25_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor25.eval z := by
  have hb := p.anchors.2.2.2.2.2.2.2.1
  norm_num [factor25,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor26_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor26.eval z := by
  have hb := p.side_support
  norm_num [factor26,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor27_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor27.eval z := by
  have hb := p.lower_diagonal_area
  norm_num [factor27,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor28_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor28.eval z := by
  have hb := p.inner_coordinates.1
  norm_num [factor28,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor29_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor29.eval z := by
  have hb := p.inner_coordinates.2.2.2
  norm_num [factor29,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factors_nonneg (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) derived) :
    ∀ F ∈ factors, 0 ≤ F.eval z := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg p hs, factor1_nonneg p hs, factor2_nonneg p hs, factor3_nonneg p hs, factor4_nonneg p hs, factor5_nonneg p hs, factor6_nonneg p hs, factor7_nonneg p hs, factor8_nonneg p hs, factor9_nonneg p hs, factor10_nonneg p hs, factor11_nonneg p hs, factor12_nonneg p hs, factor13_nonneg p hs, factor14_nonneg p hs, factor15_nonneg p hs, factor16_nonneg p hs, factor17_nonneg p hs, factor18_nonneg p hs, factor19_nonneg p hs, factor20_nonneg p hs, factor21_nonneg p hs, factor22_nonneg p hs, factor23_nonneg p hs, factor24_nonneg p hs, factor25_nonneg p, factor26_nonneg p, factor27_nonneg p, factor28_nonneg p, factor29_nonneg p,List.forall_mem_nil _⟩

def box0 : Box := [((30/163),(119579/203000)), ((113977/1000000),(203/897)), ((93/250),(606561/1000000)), ((6940/8963),(174387/200000)), ((45879/250000),(124417/250000)), ((6940/8963),1), ((15159/133000),(126789/250000)), ((344323/1000000),(223101/250000)), ((595557/1000000),(35161/40000)), ((913157/1000000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((381/550),(864049/1000000)), ((277049/1000000),(458691/863500))]

def cuts0 : List Cut := [⟨1,1,true,(113977/1000000)⟩, ⟨2,7,true,(344323/1000000)⟩, ⟨3,8,false,(909709/1000000)⟩, ⟨4,4,true,(113977/1000000)⟩, ⟨7,13,true,(277049/1000000)⟩, ⟨8,11,true,(18787/100000)⟩, ⟨9,2,false,(606561/1000000)⟩, ⟨11,4,true,(45879/250000)⟩, ⟨12,6,false,(126789/250000)⟩, ⟨14,3,false,(174387/200000)⟩, ⟨14,4,false,(124417/250000)⟩, ⟨14,8,true,(595557/1000000)⟩, ⟨14,9,true,(913157/1000000)⟩, ⟨15,7,false,(223101/250000)⟩, ⟨16,8,false,(35161/40000)⟩, ⟨17,12,false,(864049/1000000)⟩]

theorem cuts0_checked : refineBox factors initialBox cuts0 = some box0 := by
  decide +kernel

def box1 : Box := [((118/625),(17339/40000)), ((132781/1000000),(20407/100000)), ((418353/1000000),(606561/1000000)), ((31331/40000),(174387/200000)), ((45879/250000),(124417/250000)), ((6940/8963),(2223/2500)), ((132781/1000000),(126789/250000)), ((87389/250000),(26479/31250)), ((595557/1000000),(35161/40000)), ((913157/1000000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((178449/250000),(864049/1000000)), ((314111/1000000),(519807/1000000))]

def cuts1 : List Cut := [⟨18,7,false,(222819/250000)⟩, ⟨19,5,false,(2223/2500)⟩, ⟨20,7,false,(109371/125000)⟩, ⟨21,7,false,(26479/31250)⟩, ⟨22,13,true,(314111/1000000)⟩, ⟨24,13,false,(262693/500000)⟩, ⟨26,1,false,(20407/100000)⟩, ⟨26,3,true,(31331/40000)⟩, ⟨27,2,true,(418353/1000000)⟩, ⟨28,12,true,(178449/250000)⟩, ⟨29,13,false,(519807/1000000)⟩, ⟨0,0,true,(118/625)⟩, ⟨1,0,false,(17339/40000)⟩, ⟨1,1,true,(132781/1000000)⟩, ⟨2,7,true,(87389/250000)⟩, ⟨5,6,true,(132781/1000000)⟩]

theorem cuts1_checked : refineBox factors box0 cuts1 = some box1 := by
  decide +kernel

def box2 : Box := [((118/625),(17339/40000)), ((132781/1000000),(20407/100000)), ((418353/1000000),(29353/50000)), ((31331/40000),(27037/31250)), ((473/2500),(44991/100000)), ((6940/8963),(220993/250000)), ((132781/1000000),(462813/1000000)), ((87389/250000),(759753/1000000)), ((123663/200000),(877089/1000000)), ((116289/125000),1), ((23/25),1), ((196293/1000000),(392263/1000000)), ((183637/250000),(215241/250000)), ((81481/250000),(508243/1000000))]

def cuts2 : List Cut := [⟨6,7,false,(759753/1000000)⟩, ⟨8,11,true,(196293/1000000)⟩, ⟨9,2,false,(29353/50000)⟩, ⟨9,11,false,(392263/1000000)⟩, ⟨10,12,true,(183637/250000)⟩, ⟨10,13,false,(508243/1000000)⟩, ⟨11,4,true,(473/2500)⟩, ⟨12,6,false,(462813/1000000)⟩, ⟨14,3,false,(27037/31250)⟩, ⟨14,4,false,(44991/100000)⟩, ⟨14,8,true,(123663/200000)⟩, ⟨14,9,true,(116289/125000)⟩, ⟨16,8,false,(877089/1000000)⟩, ⟨17,12,false,(215241/250000)⟩, ⟨19,5,false,(220993/250000)⟩, ⟨22,13,true,(81481/250000)⟩]

theorem cuts2_checked : refineBox factors box1 cuts2 = some box2 := by
  decide +kernel

def box3 : Box := [((2559/12500),(413941/1000000)), ((27383/200000),(197859/1000000)), ((420827/1000000),(144091/250000)), ((800259/1000000),(27037/31250)), ((473/2500),(44991/100000)), ((31331/40000),(220993/250000)), ((27383/200000),(462813/1000000)), ((94199/250000),(351101/500000)), ((123663/200000),(866913/1000000)), ((116289/125000),1), ((23/25),1), ((1033/5000),(383463/1000000)), ((183637/250000),(215241/250000)), ((81481/250000),(500247/1000000))]

def cuts3 : List Cut := [⟨24,13,false,(504011/1000000)⟩, ⟨25,5,true,(31331/40000)⟩, ⟨26,1,false,(197859/1000000)⟩, ⟨26,3,true,(800259/1000000)⟩, ⟨27,2,true,(420827/1000000)⟩, ⟨29,13,false,(500247/1000000)⟩, ⟨0,0,true,(2559/12500)⟩, ⟨1,0,false,(413941/1000000)⟩, ⟨1,1,true,(27383/200000)⟩, ⟨2,7,true,(94199/250000)⟩, ⟨3,8,false,(866913/1000000)⟩, ⟨5,6,true,(27383/200000)⟩, ⟨6,7,false,(351101/500000)⟩, ⟨8,11,true,(1033/5000)⟩, ⟨9,2,false,(144091/250000)⟩, ⟨9,11,false,(383463/1000000)⟩]

theorem cuts3_checked : refineBox factors box2 cuts3 = some box3 := by
  decide +kernel

def box4 : Box := [((2559/12500),(413941/1000000)), ((27383/200000),(9709/50000)), ((6634/15625),(144091/250000)), ((201023/250000),(430617/500000)), ((98361/500000),(401311/1000000)), ((800259/1000000),(876167/1000000)), ((16229/100000),(435717/1000000)), ((94199/250000),(351101/500000)), ((165581/250000),(866913/1000000)), ((949127/1000000),1), ((23/25),1), ((1033/5000),(383463/1000000)), ((746499/1000000),(53621/62500)), ((171639/500000),(99383/200000))]

def cuts4 : List Cut := [⟨10,12,true,(746499/1000000)⟩, ⟨10,13,false,(99383/200000)⟩, ⟨11,4,true,(98361/500000)⟩, ⟨12,6,false,(435717/1000000)⟩, ⟨13,6,true,(16229/100000)⟩, ⟨14,3,false,(430617/500000)⟩, ⟨14,4,false,(401311/1000000)⟩, ⟨14,8,true,(165581/250000)⟩, ⟨14,9,true,(949127/1000000)⟩, ⟨17,12,false,(53621/62500)⟩, ⟨19,5,false,(876167/1000000)⟩, ⟨22,13,true,(171639/500000)⟩, ⟨25,5,true,(800259/1000000)⟩, ⟨26,1,false,(9709/50000)⟩, ⟨26,3,true,(201023/250000)⟩, ⟨27,2,true,(6634/15625)⟩]

theorem cuts4_checked : refineBox factors box3 cuts4 = some box4 := by
  decide +kernel

def box5 : Box := [((52907/250000),(39723/100000)), ((69973/500000),(9709/50000)), ((6634/15625),(113907/200000)), ((201023/250000),(21441/25000)), ((206483/1000000),(401311/1000000)), ((800259/1000000),(876167/1000000)), ((24269/125000),(81823/200000)), ((200389/500000),(130671/200000)), ((165581/250000),(107469/125000)), ((949127/1000000),1), ((23/25),1), ((106549/500000),(3011/8000)), ((761917/1000000),(53621/62500)), ((171639/500000),(121747/250000))]

def cuts5 : List Cut := [⟨29,13,false,(496051/1000000)⟩, ⟨0,0,true,(52907/250000)⟩, ⟨1,0,false,(39723/100000)⟩, ⟨1,1,true,(69973/500000)⟩, ⟨2,7,true,(200389/500000)⟩, ⟨3,8,false,(107469/125000)⟩, ⟨6,7,false,(130671/200000)⟩, ⟨8,11,true,(106549/500000)⟩, ⟨9,2,false,(113907/200000)⟩, ⟨9,11,false,(3011/8000)⟩, ⟨10,12,true,(761917/1000000)⟩, ⟨10,13,false,(121747/250000)⟩, ⟨11,4,true,(206483/1000000)⟩, ⟨12,6,false,(81823/200000)⟩, ⟨13,6,true,(24269/125000)⟩, ⟨14,3,false,(21441/25000)⟩]

theorem cuts5_checked : refineBox factors box4 cuts5 = some box5 := by
  decide +kernel

def box6 : Box := [((43297/200000),(2401/6250)), ((28393/200000),(190803/1000000)), ((213407/500000),(113907/200000)), ((403463/500000),(21441/25000)), ((206483/1000000),(4813/12500)), ((201023/250000),(871573/1000000)), ((24269/125000),(81823/200000)), ((10603/25000),(130671/200000)), ((136239/200000),(106809/125000)), ((238979/250000),1), ((23/25),1), ((106549/500000),(182607/500000)), ((761917/1000000),(26741/31250)), ((178923/500000),(121747/250000))]

def cuts6 : List Cut := [⟨14,4,false,(4813/12500)⟩, ⟨14,8,true,(136239/200000)⟩, ⟨14,9,true,(238979/250000)⟩, ⟨17,12,false,(26741/31250)⟩, ⟨19,5,false,(871573/1000000)⟩, ⟨22,11,false,(182607/500000)⟩, ⟨22,13,true,(178923/500000)⟩, ⟨25,5,true,(201023/250000)⟩, ⟨26,1,false,(190803/1000000)⟩, ⟨26,3,true,(403463/500000)⟩, ⟨27,2,true,(213407/500000)⟩, ⟨0,0,true,(43297/200000)⟩, ⟨1,0,false,(2401/6250)⟩, ⟨1,1,true,(28393/200000)⟩, ⟨2,7,true,(10603/25000)⟩, ⟨3,8,false,(106809/125000)⟩]

theorem cuts6_checked : refineBox factors box5 cuts6 = some box6 := by
  decide +kernel

def box7 : Box := [((43297/200000),(2401/6250)), ((28393/200000),(190803/1000000)), ((213407/500000),(564153/1000000)), ((403463/500000),(855803/1000000)), ((8381/40000),(46599/125000)), ((201023/250000),(434379/500000)), ((214701/1000000),(98797/250000)), ((10603/25000),(247/400)), ((138241/200000),(106809/125000)), ((480061/500000),1), ((23/25),1), ((54377/250000),(346707/1000000)), ((77441/100000),(8543/10000)), ((178923/500000),(59937/125000))]

def cuts7 : List Cut := [⟨6,6,true,(195213/1000000)⟩, ⟨6,7,false,(247/400)⟩, ⟨8,11,true,(54377/250000)⟩, ⟨9,2,false,(564153/1000000)⟩, ⟨10,12,true,(77441/100000)⟩, ⟨10,13,false,(59937/125000)⟩, ⟨11,4,true,(8381/40000)⟩, ⟨12,6,false,(98797/250000)⟩, ⟨13,6,true,(214701/1000000)⟩, ⟨14,3,false,(855803/1000000)⟩, ⟨14,4,false,(46599/125000)⟩, ⟨14,8,true,(138241/200000)⟩, ⟨14,9,true,(480061/500000)⟩, ⟨17,12,false,(8543/10000)⟩, ⟨19,5,false,(434379/500000)⟩, ⟨22,11,false,(346707/1000000)⟩]

theorem cuts7_checked : refineBox factors box6 cuts7 = some box7 := by
  decide +kernel

def box8 : Box := [((220281/1000000),(376867/1000000)), ((35853/250000),(94533/500000)), ((428197/1000000),(138293/250000)), ((101103/125000),(855803/1000000)), ((8381/40000),(46599/125000)), ((403463/500000),(434379/500000)), ((218877/1000000),(98797/250000)), ((439641/1000000),(598589/1000000)), ((138241/200000),(425389/500000)), ((480061/500000),1), ((23/25),1), ((110519/500000),(346707/1000000)), ((391577/500000),(8543/10000)), ((368613/1000000),(59937/125000))]

def cuts8 : List Cut := [⟨22,13,true,(368613/1000000)⟩, ⟨25,5,true,(403463/500000)⟩, ⟨26,1,false,(94533/500000)⟩, ⟨26,3,true,(101103/125000)⟩, ⟨27,2,true,(428197/1000000)⟩, ⟨0,0,true,(220281/1000000)⟩, ⟨1,0,false,(376867/1000000)⟩, ⟨1,1,true,(35853/250000)⟩, ⟨2,7,true,(439641/1000000)⟩, ⟨3,8,false,(425389/500000)⟩, ⟨6,6,true,(218877/1000000)⟩, ⟨6,7,false,(598589/1000000)⟩, ⟨8,11,true,(110519/500000)⟩, ⟨9,2,false,(140117/250000)⟩, ⟨10,2,false,(138293/250000)⟩, ⟨10,12,true,(391577/500000)⟩]

theorem cuts8_checked : refineBox factors box7 cuts8 = some box8 := by
  decide +kernel

def box9 : Box := [((220281/1000000),(376867/1000000)), ((35853/250000),(187441/1000000)), ((429377/1000000),(138293/250000)), ((810191/1000000),(854091/1000000)), ((106699/500000),(91079/250000)), ((101103/125000),(866371/1000000)), ((112903/500000),(38087/100000)), ((439641/1000000),(598589/1000000)), ((34993/50000),(425389/500000)), ((963321/1000000),1), ((23/25),1), ((110519/500000),(335141/1000000)), ((391577/500000),(853093/1000000)), ((15043/40000),(95019/200000))]

def cuts9 : List Cut := [⟨10,13,false,(95019/200000)⟩, ⟨11,4,true,(106699/500000)⟩, ⟨12,6,false,(38087/100000)⟩, ⟨13,6,true,(112903/500000)⟩, ⟨14,3,false,(854091/1000000)⟩, ⟨14,4,false,(91079/250000)⟩, ⟨14,8,true,(34993/50000)⟩, ⟨14,9,true,(963321/1000000)⟩, ⟨17,12,false,(853093/1000000)⟩, ⟨19,5,false,(866371/1000000)⟩, ⟨22,11,false,(335141/1000000)⟩, ⟨22,13,true,(15043/40000)⟩, ⟨25,5,true,(101103/125000)⟩, ⟨26,1,false,(187441/1000000)⟩, ⟨26,3,true,(810191/1000000)⟩, ⟨27,2,true,(429377/1000000)⟩]

theorem cuts9_checked : refineBox factors box8 cuts9 = some box9 := by
  decide +kernel

def box10 : Box := [((113481/500000),(74043/200000)), ((72723/500000),(187441/1000000)), ((429377/1000000),(271481/500000)), ((810191/1000000),(85249/100000)), ((216609/1000000),(89277/250000)), ((101103/125000),(866371/1000000)), ((119087/500000),(92319/250000)), ((225829/500000),(290033/500000)), ((28263/40000),(423537/500000)), ((963321/1000000),1), ((23/25),1), ((114047/500000),(335141/1000000)), ((394761/500000),(853093/1000000)), ((15043/40000),(235613/500000))]

def cuts10 : List Cut := [⟨0,0,true,(113481/500000)⟩, ⟨1,0,false,(74043/200000)⟩, ⟨1,1,true,(72723/500000)⟩, ⟨2,7,true,(225829/500000)⟩, ⟨3,8,false,(423537/500000)⟩, ⟨6,6,true,(119087/500000)⟩, ⟨6,7,false,(290033/500000)⟩, ⟨8,11,true,(114047/500000)⟩, ⟨10,2,false,(271481/500000)⟩, ⟨10,12,true,(394761/500000)⟩, ⟨10,13,false,(235613/500000)⟩, ⟨11,4,true,(216609/1000000)⟩, ⟨12,6,false,(92319/250000)⟩, ⟨14,3,false,(85249/100000)⟩, ⟨14,4,false,(89277/250000)⟩, ⟨14,8,true,(28263/40000)⟩]

theorem cuts10_checked : refineBox factors box9 cuts10 = some box10 := by
  decide +kernel

def box11 : Box := [((7311/31250),(181979/500000)), ((36891/250000),(37183/200000)), ((215231/500000),(271481/500000)), ((812119/1000000),(85249/100000)), ((216609/1000000),(89277/250000)), ((810191/1000000),(432093/500000)), ((258081/1000000),(92319/250000)), ((29041/62500),(564751/1000000)), ((28263/40000),(842401/1000000)), ((482979/500000),1), ((23/25),1), ((114047/500000),(4053/12500)), ((394761/500000),(851057/1000000)), ((193549/500000),(235613/500000))]

def cuts11 : List Cut := [⟨14,9,true,(482979/500000)⟩, ⟨17,12,false,(851057/1000000)⟩, ⟨19,5,false,(432093/500000)⟩, ⟨22,11,false,(4053/12500)⟩, ⟨22,13,true,(193549/500000)⟩, ⟨25,5,true,(810191/1000000)⟩, ⟨26,1,false,(37183/200000)⟩, ⟨26,3,true,(812119/1000000)⟩, ⟨27,2,true,(215231/500000)⟩, ⟨0,0,true,(7311/31250)⟩, ⟨1,0,false,(181979/500000)⟩, ⟨1,1,true,(36891/250000)⟩, ⟨2,7,true,(29041/62500)⟩, ⟨3,8,false,(842401/1000000)⟩, ⟨6,6,true,(258081/1000000)⟩, ⟨6,7,false,(564751/1000000)⟩]

theorem cuts11_checked : refineBox factors box10 cuts11 = some box11 := by
  decide +kernel

def box12 : Box := [((7311/31250),(181979/500000)), ((36891/250000),(37183/200000)), ((108597/250000),(26367/50000)), ((812119/1000000),(425191/500000)), ((220819/1000000),(347407/1000000)), ((810191/1000000),(430613/500000)), ((258081/1000000),(355241/1000000)), ((29041/62500),(564751/1000000)), ((715813/1000000),(842401/1000000)), ((242369/250000),1), ((461423/500000),1), ((117603/500000),(306017/1000000)), ((100039/125000),(106103/125000)), ((200327/500000),(23179/50000))]

def cuts12 : List Cut := [⟨8,2,true,(108597/250000)⟩, ⟨8,11,true,(117603/500000)⟩, ⟨10,2,false,(26367/50000)⟩, ⟨10,12,true,(100039/125000)⟩, ⟨10,13,false,(23179/50000)⟩, ⟨11,4,true,(220819/1000000)⟩, ⟨12,6,false,(355241/1000000)⟩, ⟨14,3,false,(425191/500000)⟩, ⟨14,4,false,(347407/1000000)⟩, ⟨14,8,true,(715813/1000000)⟩, ⟨14,9,true,(242369/250000)⟩, ⟨17,10,true,(461423/500000)⟩, ⟨17,12,false,(106103/125000)⟩, ⟨19,5,false,(430613/500000)⟩, ⟨22,11,false,(306017/1000000)⟩, ⟨22,13,true,(200327/500000)⟩]

theorem cuts12_checked : refineBox factors box11 cuts12 = some box12 := by
  decide +kernel

def box13 : Box := [((244881/1000000),(7053/20000)), ((150889/1000000),(183897/1000000)), ((454793/1000000),(507353/1000000)), ((814137/1000000),(425191/500000)), ((220819/1000000),(347407/1000000)), ((812119/1000000),(430613/500000)), ((289783/1000000),(355241/1000000)), ((96959/200000),(543993/1000000)), ((715813/1000000),(836389/1000000)), ((242369/250000),1), ((235317/250000),1), ((61761/250000),(306017/1000000)), ((821027/1000000),(106103/125000)), ((200327/500000),(23179/50000))]

def cuts13 : List Cut := [⟨25,5,true,(812119/1000000)⟩, ⟨26,1,false,(183897/1000000)⟩, ⟨26,3,true,(814137/1000000)⟩, ⟨0,0,true,(244881/1000000)⟩, ⟨1,0,false,(355509/1000000)⟩, ⟨1,1,true,(150889/1000000)⟩, ⟨2,0,false,(7053/20000)⟩, ⟨2,7,true,(96959/200000)⟩, ⟨3,8,false,(836389/1000000)⟩, ⟨6,6,true,(289783/1000000)⟩, ⟨6,7,false,(543993/1000000)⟩, ⟨8,2,true,(454793/1000000)⟩, ⟨8,11,true,(61761/250000)⟩, ⟨9,10,true,(235317/250000)⟩, ⟨10,2,false,(507353/1000000)⟩, ⟨10,12,true,(821027/1000000)⟩]

theorem cuts13_checked : refineBox factors box12 cuts13 = some box13 := by
  decide +kernel

def box14 : Box := [((244881/1000000),(7053/20000)), ((150889/1000000),(87541/500000)), ((454793/1000000),(507353/1000000)), ((814137/1000000),(168259/200000)), ((250399/1000000),(336021/1000000)), ((814137/1000000),(425183/500000)), ((289783/1000000),(84203/250000)), ((96959/200000),(543993/1000000)), ((750767/1000000),(836389/1000000)), ((97877/100000),1), ((60399/62500),1), ((61761/250000),(66751/250000)), ((206071/250000),(843501/1000000)), ((17107/40000),(44401/100000))]

def cuts14 : List Cut := [⟨10,13,false,(44401/100000)⟩, ⟨11,4,true,(226171/1000000)⟩, ⟨12,4,true,(250399/1000000)⟩, ⟨12,6,false,(84203/250000)⟩, ⟨14,3,false,(168259/200000)⟩, ⟨14,4,false,(336021/1000000)⟩, ⟨14,8,true,(750767/1000000)⟩, ⟨14,9,true,(97877/100000)⟩, ⟨17,10,true,(60399/62500)⟩, ⟨17,12,false,(843501/1000000)⟩, ⟨19,5,false,(425183/500000)⟩, ⟨22,11,false,(66751/250000)⟩, ⟨22,13,true,(17107/40000)⟩, ⟨23,12,true,(206071/250000)⟩, ⟨25,5,true,(814137/1000000)⟩, ⟨26,1,false,(87541/500000)⟩]

theorem cuts14_checked : refineBox factors box13 cuts14 = some box14 := by
  decide +kernel

def box15 : Box := [((52179/200000),(301523/1000000)), ((19721/125000),(87541/500000)), ((454793/1000000),(507353/1000000)), ((32693/40000),(168259/200000)), ((250399/1000000),(336021/1000000)), ((814137/1000000),(425183/500000)), ((289783/1000000),(84203/250000)), ((257569/500000),(543993/1000000)), ((750767/1000000),(103361/125000)), ((97877/100000),1), ((60399/62500),1), ((61761/250000),(66751/250000)), ((206071/250000),(843501/1000000)), ((17107/40000),(44401/100000))]

def cuts15 : List Cut := [⟨26,3,true,(32693/40000)⟩, ⟨0,0,true,(52179/200000)⟩, ⟨1,0,false,(319187/1000000)⟩, ⟨1,1,true,(19721/125000)⟩, ⟨2,0,false,(301523/1000000)⟩, ⟨2,7,true,(257569/500000)⟩, ⟨3,8,false,(103361/125000)⟩]

theorem cuts15_checked : refineBox factors box14 cuts15 = some box15 := by
  decide +kernel

theorem refined (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) : box15.Holds z := by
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
  exact hbox15

/-- The last printed coordinate constraint is negative at all endpoints. -/
theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hbox := refined p hs
  exact factor6.false_of_corners (by decide +kernel) box15.lower box15.upper z
    (fun i _ => hbox i) (factor6_nonneg p hs)
    (by decide +kernel)

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rppppp
