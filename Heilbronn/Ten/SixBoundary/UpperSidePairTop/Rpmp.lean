module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! The fixed sign and coordinate row `rpmp` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpmp

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

def assumptions : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (0,6,7) false, Bracket.fact (3,5,6) true]

def starting : List SFact := assumptions ++ startingSigns

def initialStep0 : List (Plucker × SFact) :=
  [(⟨0,2,4,6,7⟩, Bracket.fact (0,4,6) true),
    (⟨0,2,4,6,8⟩, Bracket.fact (0,6,8) false),
    (⟨0,2,4,6,9⟩, Bracket.fact (0,6,9) false),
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
    (⟨4,0,5,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,0,5,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,0,5,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,4,7,8⟩, Bracket.fact (5,7,8) false),
    (⟨5,0,4,7,9⟩, Bracket.fact (5,7,9) false),
    (⟨5,3,4,6,8⟩, Bracket.fact (5,6,8) true),
    (⟨5,3,4,6,9⟩, Bracket.fact (5,6,9) true),
    (⟨5,3,1,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨1,0,4,7,8⟩, Bracket.fact (1,7,8) false),
    (⟨1,0,4,7,9⟩, Bracket.fact (1,7,9) false),
    (⟨6,0,2,3,7⟩, Bracket.fact (6,2,7) true),
    (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) false),
    (⟨6,0,4,7,9⟩, Bracket.fact (6,7,9) false),
    (⟨8,0,2,6,9⟩, Bracket.fact (8,0,9) false)]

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

def factor3 : Polynomial := [(-1,[0, 4]), (1,[4, 5]), ((-93/1000),[])]

def factor4 : Polynomial := [(-1,[0, 6]), (1,[5, 6]), ((-93/1000),[])]

def factor5 : Polynomial := [(1,[0, 6]), (-1,[6, 9]), (-1,[0, 8]), (1,[7, 8]), ((-93/1000),[])]

def factor6 : Polynomial := [(-1,[0, 10]), (1,[10, 13]), (1,[0, 12]), (-1,[11, 12]), ((-93/1000),[])]

def factor7 : Polynomial := [(-1,[1, 11]), (1,[2, 11]), ((-93/1000),[])]

def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (-1,[2, 3]), (1,[3, 10]), ((-279/1000),[])]

def factor9 : Polynomial := [(-1,[13]), (1,[2, 13]), (-1,[2, 3]), (1,[3, 12]), ((-93/1000),[])]

def factor10 : Polynomial := [(1,[2]), (-1,[2, 5]), (1,[4, 5]), ((-279/1000),[])]

def factor11 : Polynomial := [(1,[2]), (-1,[6]), (-1,[2, 7]), (1,[4, 7]), ((-93/1000),[])]

def factor12 : Polynomial := [(1,[8]), (1,[9]), (1,[3, 4]), (-1,[4, 9]), (-1,[3, 8]), ((-1093/1000),[])]

def factor13 : Polynomial := [(1,[5]), (-1,[7]), (1,[3, 6]), (-1,[5, 6]), ((-93/1000),[])]

def factor14 : Polynomial := [(1,[9]), (-1,[11]), (-1,[3, 8]), (1,[8, 11]), (1,[3, 10]), (-1,[9, 10]), ((-93/1000),[])]

def factor15 : Polynomial := [(-1,[11]), (1,[13]), (1,[3, 10]), (-1,[10, 13]), (-1,[3, 12]), (1,[11, 12]), ((-93/1000),[])]

def factor16 : Polynomial := [(1,[6]), (-1,[4, 7]), (1,[4, 5]), (-1,[5, 6]), ((-93/1000),[])]

def factor17 : Polynomial := [(1,[8]), (-1,[4, 9]), (1,[4, 5]), (-1,[5, 8]), ((-93/1000),[])]

def factor18 : Polynomial := [(-1,[6]), (1,[8]), (-1,[4, 9]), (1,[6, 9]), (1,[4, 7]), (-1,[7, 8]), ((-93/1000),[])]

def factor19 : Polynomial := [(-1,[5, 6]), (1,[6, 9]), (1,[5, 8]), (-1,[7, 8]), ((-93/1000),[])]

def factor20 : Polynomial := [(-1,[6, 13]), (-1,[7, 10]), (1,[10, 13]), (1,[7, 12]), (1,[6, 11]), (-1,[11, 12]), ((-93/1000),[])]

def factor21 : Polynomial := [(1,[8]), ((-449/1000),[]), (1,[4, 5]), (-1,[4, 9]), (-1,[0, 8])]

def factor22 : Polynomial := [(5,[0]), (-5,[11]), (3,[0, 10]), (-11,[10, 13]), (-11,[0, 12]), (11,[11, 12]), (3,[0, 2]), (-3,[2, 11]), (5,[3, 10])]

def factor23 : Polynomial := [(5,[5]), (3,[11]), (-11,[13]), (11,[3, 12]), (-11,[5, 12]), (3,[2, 5]), (-3,[2, 3]), (-3,[3, 10]), (3,[5, 10])]

def factor24 : Polynomial := [(1,[5]), (-1,[3])]

def factor25 : Polynomial := [(1,[3]), (-1,[3, 1]), ((-347/500),[])]

def factor26 : Polynomial := [(1,[5, 2]), ((-93/250),[])]

def factor27 : Polynomial := [((907/1000),[]), (-1,[3]), (-1,[4]), (1,[3, 4])]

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
  have hb := p.signed_clearance 0 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor5,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor6_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor6.eval z := by
  have hb := p.signed_clearance 0 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.one_cost 3 8 4 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 4) (x := 9) hs (by decide +kernel))
  norm_num [factor8,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor9_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor9.eval z := by
  have hb := p.signed_clearance 3 4 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,4,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor9,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor10_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor10.eval z := by
  have hb := p.one_cost 3 5 1 6 (by decide) (triangleTests_sound (a := 3) (b := 5) (c := 1) (x := 6) hs (by decide +kernel))
  norm_num [factor10,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor11_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor11.eval z := by
  have hb := p.signed_clearance 3 5 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,5,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor11,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor12_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor12.eval z := by
  have hb := p.signed_clearance 4 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor12,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor13_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor13.eval z := by
  have hb := p.signed_clearance 4 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,1,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor13,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor14_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor14.eval z := by
  have hb := p.signed_clearance 4 7 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor14,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor15_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor15.eval z := by
  have hb := p.signed_clearance 4 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor15,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor16_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor16.eval z := by
  have hb := p.signed_clearance 5 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.signed_clearance 5 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,6,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor18,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor19_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor19.eval z := by
  have hb := p.signed_clearance 1 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.one_quad_cost 0 7 5 1 6 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,7,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,5,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
  norm_num [factor21,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor22_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor22.eval z := by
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
  norm_num [factor22,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor23_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor23.eval z := by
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
  norm_num [factor23,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor24_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor24.eval z := by
  have hb := p.anchors.2.2.2.2.2.2.2.1
  norm_num [factor24,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor25_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor25.eval z := by
  have hb := p.side_support
  norm_num [factor25,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor26_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor26.eval z := by
  have hb := p.lower_diagonal_area
  norm_num [factor26,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor27_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor27.eval z := by
  have hb := p.top_budget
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
  exact ⟨factor0_nonneg p hs, factor1_nonneg p hs, factor2_nonneg p hs, factor3_nonneg p hs, factor4_nonneg p hs, factor5_nonneg p hs, factor6_nonneg p hs, factor7_nonneg p hs, factor8_nonneg p hs, factor9_nonneg p hs, factor10_nonneg p hs, factor11_nonneg p hs, factor12_nonneg p hs, factor13_nonneg p hs, factor14_nonneg p hs, factor15_nonneg p hs, factor16_nonneg p hs, factor17_nonneg p hs, factor18_nonneg p hs, factor19_nonneg p hs, factor20_nonneg p hs, factor21_nonneg p hs, factor22_nonneg p hs, factor23_nonneg p hs, factor24_nonneg p, factor25_nonneg p, factor26_nonneg p, factor27_nonneg p, factor28_nonneg p, factor29_nonneg p,List.forall_mem_nil _⟩

def box0 : Box := [((30/163),(119579/203000)), ((113977/1000000),(203/897)), ((93/250),(606561/1000000)), ((6940/8963),(886097/1000000)), ((45879/250000),(1189441/2023000)), ((6940/8963),1), ((15159/133000),(63367/125000)), ((7123/20000),(445503/500000)), ((595557/1000000),(879857/1000000)), ((888197/1000000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((381/550),(433403/500000)), ((277049/1000000),(458691/863500))]

def cuts0 : List Cut := [⟨1,1,true,(113977/1000000)⟩, ⟨2,7,true,(344323/1000000)⟩, ⟨3,4,true,(113977/1000000)⟩, ⟨5,7,true,(7123/20000)⟩, ⟨6,13,true,(277049/1000000)⟩, ⟨7,11,true,(18787/100000)⟩, ⟨8,2,false,(606561/1000000)⟩, ⟨10,4,true,(45879/250000)⟩, ⟨11,6,false,(63367/125000)⟩, ⟨12,3,false,(886097/1000000)⟩, ⟨12,8,true,(595557/1000000)⟩, ⟨12,9,true,(888197/1000000)⟩, ⟨13,7,false,(447009/500000)⟩, ⟨14,8,false,(879857/1000000)⟩, ⟨15,12,false,(433403/500000)⟩, ⟨16,7,false,(445503/500000)⟩]

theorem cuts0_checked : refineBox factors initialBox cuts0 = some box0 := by
  decide +kernel

def box1 : Box := [((118/625),(477613/1000000)), ((129563/1000000),(216791/1000000)), ((16413/40000),(606561/1000000)), ((31331/40000),(886097/1000000)), ((45879/250000),(114177/200000)), ((6940/8963),(906597/1000000)), ((129563/1000000),(63367/125000)), ((24843/62500),(854713/1000000)), ((595557/1000000),(879857/1000000)), ((888197/1000000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((710147/1000000),(433403/500000)), ((314357/1000000),(131561/250000))]

def cuts1 : List Cut := [⟨17,5,false,(906597/1000000)⟩, ⟨18,7,false,(87761/100000)⟩, ⟨19,7,false,(854713/1000000)⟩, ⟨20,13,true,(314357/1000000)⟩, ⟨21,0,false,(250993/500000)⟩, ⟨25,1,false,(216791/1000000)⟩, ⟨25,3,true,(31331/40000)⟩, ⟨26,2,true,(16413/40000)⟩, ⟨27,4,false,(114177/200000)⟩, ⟨28,12,true,(710147/1000000)⟩, ⟨29,13,false,(131561/250000)⟩, ⟨0,0,true,(118/625)⟩, ⟨1,0,false,(477613/1000000)⟩, ⟨1,1,true,(129563/1000000)⟩, ⟨4,6,true,(129563/1000000)⟩, ⟨5,7,true,(24843/62500)⟩]

theorem cuts1_checked : refineBox factors box0 cuts1 = some box1 := by
  decide +kernel

def box2 : Box := [((118/625),(477613/1000000)), ((129563/1000000),(216791/1000000)), ((16413/40000),(596313/1000000)), ((31331/40000),(86587/100000)), ((186503/1000000),(225371/500000)), ((6940/8963),(110549/125000)), ((129563/1000000),(246603/500000)), ((24843/62500),(808321/1000000)), ((307809/500000),(7019/8000)), ((929603/1000000),1), ((23/25),1), ((194969/1000000),(103239/250000)), ((181119/250000),(861381/1000000)), ((81911/250000),(516927/1000000))]

def cuts2 : List Cut := [⟨7,11,true,(194969/1000000)⟩, ⟨8,2,false,(596313/1000000)⟩, ⟨8,11,false,(103239/250000)⟩, ⟨9,12,true,(181119/250000)⟩, ⟨10,4,true,(186503/1000000)⟩, ⟨11,6,false,(246603/500000)⟩, ⟨12,3,false,(86587/100000)⟩, ⟨12,4,false,(225371/500000)⟩, ⟨12,8,true,(307809/500000)⟩, ⟨12,9,true,(929603/1000000)⟩, ⟨13,7,false,(808321/1000000)⟩, ⟨14,8,false,(7019/8000)⟩, ⟨15,12,false,(861381/1000000)⟩, ⟨17,5,false,(110549/125000)⟩, ⟨20,13,true,(81911/250000)⟩, ⟨22,13,false,(516927/1000000)⟩]

theorem cuts2_checked : refineBox factors box1 cuts2 = some box2 := by
  decide +kernel

def box3 : Box := [((797/4000),(415867/1000000)), ((67869/500000),(39699/200000)), ((420627/1000000),(144947/250000)), ((7973/10000),(86587/100000)), ((186503/1000000),(225371/500000)), ((31331/40000),(110549/125000)), ((67869/500000),(246603/500000)), ((1307/3125),(808321/1000000)), ((307809/500000),(7019/8000)), ((929603/1000000),1), ((23/25),1), ((201921/1000000),(76863/200000)), ((747267/1000000),(861381/1000000)), ((81911/250000),(498187/1000000))]

def cuts3 : List Cut := [⟨23,13,false,(510233/1000000)⟩, ⟨24,5,true,(31331/40000)⟩, ⟨25,1,false,(39699/200000)⟩, ⟨25,3,true,(7973/10000)⟩, ⟨26,2,true,(420627/1000000)⟩, ⟨29,13,false,(253101/500000)⟩, ⟨0,0,true,(797/4000)⟩, ⟨1,0,false,(415867/1000000)⟩, ⟨1,1,true,(67869/500000)⟩, ⟨4,6,true,(67869/500000)⟩, ⟨5,7,true,(1307/3125)⟩, ⟨7,11,true,(201921/1000000)⟩, ⟨8,2,false,(144947/250000)⟩, ⟨8,11,false,(76863/200000)⟩, ⟨9,12,true,(747267/1000000)⟩, ⟨9,13,false,(498187/1000000)⟩]

theorem cuts3_checked : refineBox factors box2 cuts3 = some box3 := by
  decide +kernel

def box4 : Box := [((797/4000),(415867/1000000)), ((67869/500000),(49087/250000)), ((423/1000),(144947/250000)), ((802997/1000000),(863557/1000000)), ((97887/500000),(418569/1000000)), ((7973/10000),(109929/125000)), ((67869/500000),(27051/62500)), ((1307/3125),(196843/250000)), ((32729/50000),(875937/1000000)), ((188769/200000),1), ((23/25),1), ((201921/1000000),(76863/200000)), ((747267/1000000),(10743/12500)), ((337207/1000000),(498187/1000000))]

def cuts4 : List Cut := [⟨10,4,true,(97887/500000)⟩, ⟨11,6,false,(27051/62500)⟩, ⟨12,3,false,(863557/1000000)⟩, ⟨12,4,false,(418569/1000000)⟩, ⟨12,8,true,(32729/50000)⟩, ⟨12,9,true,(188769/200000)⟩, ⟨13,7,false,(197141/250000)⟩, ⟨14,8,false,(875937/1000000)⟩, ⟨15,12,false,(10743/12500)⟩, ⟨16,7,false,(196843/250000)⟩, ⟨17,5,false,(109929/125000)⟩, ⟨20,13,true,(337207/1000000)⟩, ⟨24,5,true,(7973/10000)⟩, ⟨25,1,false,(49087/250000)⟩, ⟨25,3,true,(802997/1000000)⟩, ⟨26,2,true,(423/1000)⟩]

theorem cuts4_checked : refineBox factors box3 cuts4 = some box4 := by
  decide +kernel

def box5 : Box := [((41887/200000),(50723/125000)), ((69403/500000),(49087/250000)), ((423/1000),(286261/500000)), ((802997/1000000),(861517/1000000)), ((204377/1000000),(403863/1000000)), ((7973/10000),(109929/125000)), ((69403/500000),(413017/1000000)), ((86397/200000),(196843/250000)), ((676451/1000000),(875937/1000000)), ((188769/200000),1), ((23/25),1), ((52723/250000),(190011/500000)), ((189001/250000),(10743/12500)), ((337207/1000000),(123003/250000))]

def cuts5 : List Cut := [⟨29,13,false,(24867/50000)⟩, ⟨0,0,true,(41887/200000)⟩, ⟨1,0,false,(50723/125000)⟩, ⟨1,1,true,(69403/500000)⟩, ⟨4,6,true,(69403/500000)⟩, ⟨5,7,true,(86397/200000)⟩, ⟨7,11,true,(52723/250000)⟩, ⟨8,2,false,(286261/500000)⟩, ⟨8,11,false,(190011/500000)⟩, ⟨9,12,true,(189001/250000)⟩, ⟨9,13,false,(123003/250000)⟩, ⟨10,4,true,(204377/1000000)⟩, ⟨11,6,false,(413017/1000000)⟩, ⟨12,3,false,(861517/1000000)⟩, ⟨12,4,false,(403863/1000000)⟩, ⟨12,8,true,(676451/1000000)⟩]

theorem cuts5_checked : refineBox factors box4 cuts5 = some box5 := by
  decide +kernel

def box6 : Box := [((107213/500000),(15917/40000)), ((140529/1000000),(38889/200000)), ((106139/250000),(286261/500000)), ((805857/1000000),(861517/1000000)), ((204377/1000000),(403863/1000000)), ((802997/1000000),(876209/1000000)), ((140529/1000000),(413017/1000000)), ((86397/200000),(774319/1000000)), ((676451/1000000),(874089/1000000)), ((190121/200000),1), ((23/25),1), ((52723/250000),(187239/500000)), ((189001/250000),(857061/1000000)), ((347753/1000000),(123003/250000))]

def cuts6 : List Cut := [⟨12,9,true,(190121/200000)⟩, ⟨13,7,false,(391973/500000)⟩, ⟨14,8,false,(874089/1000000)⟩, ⟨15,12,false,(857061/1000000)⟩, ⟨16,7,false,(774319/1000000)⟩, ⟨17,5,false,(876209/1000000)⟩, ⟨20,11,false,(187239/500000)⟩, ⟨20,13,true,(347753/1000000)⟩, ⟨24,5,true,(802997/1000000)⟩, ⟨25,1,false,(38889/200000)⟩, ⟨25,3,true,(805857/1000000)⟩, ⟨26,2,true,(106139/250000)⟩, ⟨0,0,true,(107213/500000)⟩, ⟨1,0,false,(15917/40000)⟩, ⟨1,1,true,(140529/1000000)⟩, ⟨4,6,true,(140529/1000000)⟩]

theorem cuts6_checked : refineBox factors box5 cuts6 = some box6 := by
  decide +kernel

def box7 : Box := [((107213/500000),(15917/40000)), ((140529/1000000),(38889/200000)), ((106139/250000),(56827/100000)), ((805857/1000000),(860373/1000000)), ((6501/31250),(395061/1000000)), ((802997/1000000),(218629/250000)), ((140529/1000000),(201533/500000)), ((439179/1000000),(384293/500000)), ((34353/50000),(873151/1000000)), ((954151/1000000),1), ((23/25),1), ((215281/1000000),(365307/1000000)), ((47799/62500),(171167/200000)), ((347753/1000000),(30369/62500))]

def cuts7 : List Cut := [⟨5,7,true,(439179/1000000)⟩, ⟨7,11,true,(215281/1000000)⟩, ⟨8,2,false,(56827/100000)⟩, ⟨9,12,true,(47799/62500)⟩, ⟨9,13,false,(30369/62500)⟩, ⟨10,4,true,(6501/31250)⟩, ⟨11,6,false,(201533/500000)⟩, ⟨12,3,false,(860373/1000000)⟩, ⟨12,4,false,(395061/1000000)⟩, ⟨12,8,true,(34353/50000)⟩, ⟨12,9,true,(954151/1000000)⟩, ⟨14,8,false,(873151/1000000)⟩, ⟨15,12,false,(171167/200000)⟩, ⟨16,7,false,(384293/500000)⟩, ⟨17,5,false,(218629/250000)⟩, ⟨20,11,false,(365307/1000000)⟩]

theorem cuts7_checked : refineBox factors box6 cuts7 = some box7 := by
  decide +kernel

def box8 : Box := [((217421/1000000),(393583/1000000)), ((35383/250000),(96687/500000)), ((212689/500000),(565719/1000000)), ((807473/1000000),(860373/1000000)), ((8397/40000),(395061/1000000)), ((805857/1000000),(218629/250000)), ((35383/250000),(198529/500000)), ((8867/20000),(384293/500000)), ((34353/50000),(873151/1000000)), ((954151/1000000),1), ((23/25),1), ((54483/250000),(365307/1000000)), ((384623/500000),(171167/200000)), ((353023/1000000),(30167/62500))]

def cuts8 : List Cut := [⟨20,13,true,(353023/1000000)⟩, ⟨24,5,true,(805857/1000000)⟩, ⟨25,1,false,(96687/500000)⟩, ⟨25,3,true,(807473/1000000)⟩, ⟨26,2,true,(212689/500000)⟩, ⟨0,0,true,(217421/1000000)⟩, ⟨1,0,false,(393583/1000000)⟩, ⟨1,1,true,(35383/250000)⟩, ⟨4,6,true,(35383/250000)⟩, ⟨5,7,true,(8867/20000)⟩, ⟨7,11,true,(54483/250000)⟩, ⟨8,2,false,(565719/1000000)⟩, ⟨9,12,true,(384623/500000)⟩, ⟨9,13,false,(30167/62500)⟩, ⟨10,4,true,(8397/40000)⟩, ⟨11,6,false,(198529/500000)⟩]

theorem cuts8_checked : refineBox factors box7 cuts8 = some box8 := by
  decide +kernel

def box9 : Box := [((109621/500000),(97809/250000)), ((35383/250000),(96407/500000)), ((5323/12500),(565719/1000000)), ((25263/31250),(859777/1000000)), ((8397/40000),(195051/500000)), ((807473/1000000),(436783/500000)), ((35383/250000),(198529/500000)), ((8867/20000),(765063/1000000)), ((346487/500000),(872583/1000000)), ((478047/500000),1), ((23/25),1), ((54483/250000),(360327/1000000)), ((384623/500000),(427553/500000)), ((89047/250000),(30167/62500))]

def cuts9 : List Cut := [⟨12,3,false,(859777/1000000)⟩, ⟨12,4,false,(195051/500000)⟩, ⟨12,8,true,(346487/500000)⟩, ⟨12,9,true,(478047/500000)⟩, ⟨14,8,false,(872583/1000000)⟩, ⟨15,12,false,(427553/500000)⟩, ⟨16,7,false,(765063/1000000)⟩, ⟨17,5,false,(436783/500000)⟩, ⟨20,11,false,(360327/1000000)⟩, ⟨20,13,true,(89047/250000)⟩, ⟨24,5,true,(807473/1000000)⟩, ⟨25,1,false,(96407/500000)⟩, ⟨25,3,true,(25263/31250)⟩, ⟨26,2,true,(5323/12500)⟩, ⟨0,0,true,(109621/500000)⟩, ⟨1,0,false,(97809/250000)⟩]

theorem cuts9_checked : refineBox factors box8 cuts9 = some box9 := by
  decide +kernel

def box10 : Box := [((109621/500000),(97809/250000)), ((142131/1000000),(96407/500000)), ((5323/12500),(70527/125000)), ((25263/31250),(85943/100000)), ((42199/200000),(387157/1000000)), ((807473/1000000),(436783/500000)), ((142131/1000000),(393589/1000000)), ((111461/250000),(381493/500000)), ((696421/1000000),(174447/200000)), ((38289/40000),1), ((23/25),1), ((6861/31250),(360327/1000000)), ((77187/100000),(42733/50000)), ((89047/250000),(48083/100000))]

def cuts10 : List Cut := [⟨1,1,true,(142131/1000000)⟩, ⟨4,6,true,(142131/1000000)⟩, ⟨5,7,true,(111461/250000)⟩, ⟨7,11,true,(6861/31250)⟩, ⟨8,2,false,(70527/125000)⟩, ⟨9,12,true,(77187/100000)⟩, ⟨9,13,false,(48083/100000)⟩, ⟨10,4,true,(42199/200000)⟩, ⟨11,6,false,(393589/1000000)⟩, ⟨12,3,false,(85943/100000)⟩, ⟨12,4,false,(387157/1000000)⟩, ⟨12,8,true,(696421/1000000)⟩, ⟨12,9,true,(38289/40000)⟩, ⟨14,8,false,(174447/200000)⟩, ⟨15,12,false,(42733/50000)⟩, ⟨16,7,false,(381493/500000)⟩]

theorem cuts10_checked : refineBox factors box9 cuts10 = some box10 := by
  decide +kernel

def box11 : Box := [((110167/500000),(389861/1000000)), ((142491/1000000),(192489/1000000)), ((213057/500000),(281659/500000)), ((808981/1000000),(85943/100000)), ((42199/200000),(387157/1000000)), ((25263/31250),(174601/200000)), ((142491/1000000),(393589/1000000)), ((447337/1000000),(381493/500000)), ((696421/1000000),(174447/200000)), ((38289/40000),1), ((23/25),1), ((110261/500000),(178723/500000)), ((386729/500000),(42733/50000)), ((358117/1000000),(239861/500000))]

def cuts11 : List Cut := [⟨17,5,false,(174601/200000)⟩, ⟨20,11,false,(178723/500000)⟩, ⟨20,13,true,(358117/1000000)⟩, ⟨24,5,true,(25263/31250)⟩, ⟨25,1,false,(192489/1000000)⟩, ⟨25,3,true,(808981/1000000)⟩, ⟨26,2,true,(213057/500000)⟩, ⟨0,0,true,(110167/500000)⟩, ⟨1,0,false,(389861/1000000)⟩, ⟨1,1,true,(142491/1000000)⟩, ⟨4,6,true,(142491/1000000)⟩, ⟨5,7,true,(447337/1000000)⟩, ⟨7,11,true,(110261/500000)⟩, ⟨8,2,false,(281659/500000)⟩, ⟨9,12,true,(386729/500000)⟩, ⟨9,13,false,(239861/500000)⟩]

theorem cuts11_checked : refineBox factors box10 cuts11 = some box11 := by
  decide +kernel

def box12 : Box := [((110167/500000),(389861/1000000)), ((142491/1000000),(96147/500000)), ((213139/500000),(281659/500000)), ((20233/25000),(859223/1000000)), ((10581/50000),(385373/1000000)), ((808981/1000000),(218167/250000)), ((142491/1000000),(78303/200000)), ((447337/1000000),(761729/1000000)), ((349241/500000),(34881/40000)), ((9579/10000),1), ((23/25),1), ((110261/500000),(35571/100000)), ((386729/500000),(106799/125000)), ((359273/1000000),(239861/500000))]

def cuts12 : List Cut := [⟨10,4,true,(10581/50000)⟩, ⟨11,6,false,(78303/200000)⟩, ⟨12,3,false,(859223/1000000)⟩, ⟨12,4,false,(385373/1000000)⟩, ⟨12,8,true,(349241/500000)⟩, ⟨12,9,true,(9579/10000)⟩, ⟨14,8,false,(34881/40000)⟩, ⟨15,12,false,(106799/125000)⟩, ⟨16,7,false,(761729/1000000)⟩, ⟨17,5,false,(218167/250000)⟩, ⟨20,11,false,(35571/100000)⟩, ⟨20,13,true,(359273/1000000)⟩, ⟨24,5,true,(808981/1000000)⟩, ⟨25,1,false,(96147/500000)⟩, ⟨25,3,true,(20233/25000)⟩, ⟨26,2,true,(213139/500000)⟩]

theorem cuts12_checked : refineBox factors box11 cuts12 = some box12 := by
  decide +kernel

def box13 : Box := [((220993/1000000),(194517/500000)), ((142709/1000000),(96147/500000)), ((213139/500000),(70347/125000)), ((20233/25000),(429549/500000)), ((211993/1000000),(384297/1000000)), ((808981/1000000),(218167/250000)), ((142709/1000000),(195129/500000)), ((448237/1000000),(761729/1000000)), ((699721/1000000),(871899/1000000)), ((479153/500000),1), ((23/25),1), ((221107/1000000),(35571/100000)), ((774409/1000000),(106799/125000)), ((359273/1000000),(479057/1000000))]

def cuts13 : List Cut := [⟨0,0,true,(220993/1000000)⟩, ⟨1,0,false,(194517/500000)⟩, ⟨1,1,true,(142709/1000000)⟩, ⟨4,6,true,(142709/1000000)⟩, ⟨5,7,true,(448237/1000000)⟩, ⟨7,11,true,(221107/1000000)⟩, ⟨8,2,false,(70347/125000)⟩, ⟨9,12,true,(774409/1000000)⟩, ⟨9,13,false,(479057/1000000)⟩, ⟨10,4,true,(211993/1000000)⟩, ⟨11,6,false,(195129/500000)⟩, ⟨12,3,false,(429549/500000)⟩, ⟨12,4,false,(384297/1000000)⟩, ⟨12,8,true,(699721/1000000)⟩, ⟨12,9,true,(479153/500000)⟩, ⟨14,8,false,(871899/1000000)⟩]

theorem cuts13_checked : refineBox factors box12 cuts13 = some box13 := by
  decide +kernel

def box14 : Box := [((221393/1000000),(194267/500000)), ((142841/1000000),(12011/62500)), ((213189/500000),(562447/1000000)), ((404763/500000),(429549/500000)), ((211993/1000000),(384297/1000000)), ((20233/25000),(174493/200000)), ((142841/1000000),(195129/500000)), ((448783/1000000),(760963/1000000)), ((699721/1000000),(871899/1000000)), ((479153/500000),1), ((23/25),1), ((110731/500000),(177333/500000)), ((774409/1000000),(85423/100000)), ((359971/1000000),(479057/1000000))]

def cuts14 : List Cut := [⟨15,12,false,(85423/100000)⟩, ⟨16,7,false,(760963/1000000)⟩, ⟨17,5,false,(174493/200000)⟩, ⟨20,11,false,(177333/500000)⟩, ⟨20,13,true,(359971/1000000)⟩, ⟨24,5,true,(20233/25000)⟩, ⟨25,1,false,(12011/62500)⟩, ⟨25,3,true,(404763/500000)⟩, ⟨26,2,true,(213189/500000)⟩, ⟨0,0,true,(221393/1000000)⟩, ⟨1,0,false,(194267/500000)⟩, ⟨1,1,true,(142841/1000000)⟩, ⟨4,6,true,(142841/1000000)⟩, ⟨5,7,true,(448783/1000000)⟩, ⟨7,11,true,(110731/500000)⟩, ⟨8,2,false,(562447/1000000)⟩]

theorem cuts14_checked : refineBox factors box13 cuts14 = some box14 := by
  decide +kernel

def box15 : Box := [((221393/1000000),(194267/500000)), ((142841/1000000),(96053/500000)), ((213189/500000),(562447/1000000)), ((404763/500000),(859023/1000000)), ((106109/500000),(95911/250000)), ((404763/500000),(436171/500000)), ((142841/1000000),(389497/1000000)), ((448783/1000000),(760497/1000000)), ((700473/1000000),(435911/500000)), ((958551/1000000),1), ((23/25),1), ((110731/500000),(354033/1000000)), ((96873/125000),(213533/250000)), ((72079/200000),(95731/200000))]

def cuts15 : List Cut := [⟨9,12,true,(96873/125000)⟩, ⟨9,13,false,(95731/200000)⟩, ⟨10,4,true,(106109/500000)⟩, ⟨11,6,false,(389497/1000000)⟩, ⟨12,3,false,(859023/1000000)⟩, ⟨12,4,false,(95911/250000)⟩, ⟨12,8,true,(700473/1000000)⟩, ⟨12,9,true,(958551/1000000)⟩, ⟨14,8,false,(435911/500000)⟩, ⟨15,12,false,(213533/250000)⟩, ⟨16,7,false,(760497/1000000)⟩, ⟨17,5,false,(436171/500000)⟩, ⟨20,11,false,(354033/1000000)⟩, ⟨20,13,true,(72079/200000)⟩, ⟨24,5,true,(404763/500000)⟩, ⟨25,1,false,(96053/500000)⟩]

theorem cuts15_checked : refineBox factors box14 cuts15 = some box15 := by
  decide +kernel

def box16 : Box := [((55409/250000),(77647/200000)), ((142921/1000000),(96053/500000)), ((213219/500000),(562191/1000000)), ((809651/1000000),(34359/40000)), ((212367/1000000),(191623/500000)), ((404763/500000),(436171/500000)), ((142921/1000000),(97251/250000)), ((224557/500000),(760497/1000000)), ((700473/1000000),(435911/500000)), ((958551/1000000),1), ((23/25),1), ((110839/500000),(354033/1000000)), ((775333/1000000),(213533/250000)), ((72079/200000),(478413/1000000))]

def cuts16 : List Cut := [⟨25,3,true,(809651/1000000)⟩, ⟨26,2,true,(213219/500000)⟩, ⟨0,0,true,(55409/250000)⟩, ⟨1,0,false,(77647/200000)⟩, ⟨1,1,true,(142921/1000000)⟩, ⟨4,6,true,(142921/1000000)⟩, ⟨5,7,true,(224557/500000)⟩, ⟨7,11,true,(110839/500000)⟩, ⟨8,2,false,(562247/1000000)⟩, ⟨9,2,false,(562191/1000000)⟩, ⟨9,12,true,(775333/1000000)⟩, ⟨9,13,false,(478413/1000000)⟩, ⟨10,4,true,(212367/1000000)⟩, ⟨11,6,false,(97251/250000)⟩, ⟨12,3,false,(34359/40000)⟩, ⟨12,4,false,(191623/500000)⟩]

theorem cuts16_checked : refineBox factors box15 cuts16 = some box16 := by
  decide +kernel

def box17 : Box := [((110907/500000),(97011/250000)), ((142977/1000000),(192061/1000000)), ((17059/40000),(562191/1000000)), ((404863/500000),(34359/40000)), ((212367/1000000),(191623/500000)), ((809651/1000000),(174453/200000)), ((142977/1000000),(97251/250000)), ((224557/500000),(380099/500000)), ((700943/1000000),(34871/40000)), ((958703/1000000),1), ((23/25),1), ((110839/500000),(88413/250000)), ((775333/1000000),(106759/125000)), ((90163/250000),(478413/1000000))]

def cuts17 : List Cut := [⟨12,8,true,(700943/1000000)⟩, ⟨12,9,true,(958703/1000000)⟩, ⟨14,8,false,(34871/40000)⟩, ⟨15,12,false,(106759/125000)⟩, ⟨16,7,false,(380099/500000)⟩, ⟨17,5,false,(174453/200000)⟩, ⟨20,11,false,(88413/250000)⟩, ⟨20,13,true,(90163/250000)⟩, ⟨24,5,true,(809651/1000000)⟩, ⟨25,1,false,(192061/1000000)⟩, ⟨25,3,true,(404863/500000)⟩, ⟨26,2,true,(17059/40000)⟩, ⟨0,0,true,(110907/500000)⟩, ⟨1,0,false,(97011/250000)⟩, ⟨1,1,true,(142977/1000000)⟩, ⟨4,6,true,(142977/1000000)⟩]

theorem cuts17_checked : refineBox factors box16 cuts17 = some box17 := by
  decide +kernel

def box18 : Box := [((110907/500000),(97011/250000)), ((142977/1000000),(192061/1000000)), ((17059/40000),(280917/500000)), ((404863/500000),(171787/200000)), ((42501/200000),(383007/1000000)), ((809651/1000000),(872207/1000000)), ((142977/1000000),(388587/1000000)), ((449347/1000000),(379979/500000)), ((701273/1000000),(435869/500000)), ((958803/1000000),1), ((23/25),1), ((221843/1000000),(88413/250000)), ((155109/200000),(34161/40000)), ((90163/250000),(239131/500000))]

def cuts18 : List Cut := [⟨5,7,true,(449347/1000000)⟩, ⟨7,11,true,(221843/1000000)⟩, ⟨8,2,false,(562101/1000000)⟩, ⟨9,2,false,(280917/500000)⟩, ⟨9,12,true,(155109/200000)⟩, ⟨9,13,false,(239131/500000)⟩, ⟨10,4,true,(42501/200000)⟩, ⟨11,6,false,(388587/1000000)⟩, ⟨12,3,false,(171787/200000)⟩, ⟨12,4,false,(383007/1000000)⟩, ⟨12,8,true,(701273/1000000)⟩, ⟨12,9,true,(958803/1000000)⟩, ⟨14,8,false,(435869/500000)⟩, ⟨15,12,false,(34161/40000)⟩, ⟨16,7,false,(379979/500000)⟩, ⟨17,5,false,(872207/1000000)⟩]

theorem cuts18_checked : refineBox factors box17 cuts18 = some box18 := by
  decide +kernel

def box19 : Box := [((13877/62500),(387891/1000000)), ((71519/500000),(192023/1000000)), ((53313/125000),(280779/500000)), ((809779/1000000),(171787/200000)), ((106301/500000),(383007/1000000)), ((404863/500000),(872207/1000000)), ((71519/500000),(388587/1000000)), ((449607/1000000),(379979/500000)), ((701273/1000000),(435869/500000)), ((958803/1000000),1), ((23/25),1), ((44413/200000),(176703/500000)), ((193927/250000),(34161/40000)), ((360847/1000000),(478143/1000000))]

def cuts19 : List Cut := [⟨20,11,false,(176703/500000)⟩, ⟨20,13,true,(360847/1000000)⟩, ⟨24,5,true,(404863/500000)⟩, ⟨25,1,false,(192023/1000000)⟩, ⟨25,3,true,(809779/1000000)⟩, ⟨26,2,true,(53313/125000)⟩, ⟨0,0,true,(13877/62500)⟩, ⟨1,0,false,(387891/1000000)⟩, ⟨1,1,true,(71519/500000)⟩, ⟨4,6,true,(71519/500000)⟩, ⟨5,7,true,(449607/1000000)⟩, ⟨7,11,true,(44413/200000)⟩, ⟨9,2,false,(280779/500000)⟩, ⟨9,12,true,(193927/250000)⟩, ⟨9,13,false,(478143/1000000)⟩, ⟨10,4,true,(106301/500000)⟩]

theorem cuts19_checked : refineBox factors box18 cuts19 = some box19 := by
  decide +kernel

def box20 : Box := [((222211/1000000),(387891/1000000)), ((71519/500000),(191997/1000000)), ((17061/40000),(280779/500000)), ((809837/1000000),(858907/1000000)), ((106301/500000),(382833/1000000)), ((809779/1000000),(872163/1000000)), ((71519/500000),(388281/1000000)), ((449607/1000000),(379891/500000)), ((701507/1000000),(217923/250000)), ((7671/8000),1), ((23/25),1), ((44413/200000),(35319/100000)), ((193927/250000),(853967/1000000)), ((3611/10000),(478143/1000000))]

def cuts20 : List Cut := [⟨11,6,false,(388281/1000000)⟩, ⟨12,3,false,(858907/1000000)⟩, ⟨12,4,false,(382833/1000000)⟩, ⟨12,8,true,(701507/1000000)⟩, ⟨12,9,true,(7671/8000)⟩, ⟨14,8,false,(217923/250000)⟩, ⟨15,12,false,(853967/1000000)⟩, ⟨16,7,false,(379891/500000)⟩, ⟨17,5,false,(872163/1000000)⟩, ⟨20,11,false,(35319/100000)⟩, ⟨20,13,true,(3611/10000)⟩, ⟨24,5,true,(809779/1000000)⟩, ⟨25,1,false,(191997/1000000)⟩, ⟨25,3,true,(809837/1000000)⟩, ⟨26,2,true,(17061/40000)⟩, ⟨0,0,true,(222211/1000000)⟩]

theorem cuts20_checked : refineBox factors box19 cuts20 = some box20 := by
  decide +kernel

def box21 : Box := [((222211/1000000),(387781/1000000)), ((143087/1000000),(191997/1000000)), ((17061/40000),(280609/500000)), ((809837/1000000),(6871/8000)), ((42541/200000),(191319/500000)), ((809779/1000000),(872163/1000000)), ((143087/1000000),(387977/1000000)), ((224911/500000),(379891/500000)), ((701759/1000000),(435827/500000)), ((479477/500000),1), ((23/25),1), ((222237/1000000),(35319/100000)), ((775901/1000000),(853921/1000000)), ((3611/10000),(478021/1000000))]

def cuts21 : List Cut := [⟨1,0,false,(387781/1000000)⟩, ⟨1,1,true,(143087/1000000)⟩, ⟨4,6,true,(143087/1000000)⟩, ⟨5,7,true,(224911/500000)⟩, ⟨7,11,true,(222237/1000000)⟩, ⟨9,2,false,(280609/500000)⟩, ⟨9,12,true,(775901/1000000)⟩, ⟨9,13,false,(478021/1000000)⟩, ⟨10,4,true,(42541/200000)⟩, ⟨11,6,false,(387977/1000000)⟩, ⟨12,3,false,(6871/8000)⟩, ⟨12,4,false,(191319/500000)⟩, ⟨12,8,true,(701759/1000000)⟩, ⟨12,9,true,(479477/500000)⟩, ⟨14,8,false,(435827/500000)⟩, ⟨15,12,false,(853921/1000000)⟩]

theorem cuts21_checked : refineBox factors box20 cuts21 = some box21 := by
  decide +kernel

def box22 : Box := [((111209/500000),(193829/500000)), ((143143/1000000),(191967/1000000)), ((106637/250000),(280473/500000)), ((809883/1000000),(6871/8000)), ((42541/200000),(191319/500000)), ((809837/1000000),(218029/250000)), ((143143/1000000),(387977/1000000)), ((90013/200000),(151921/200000)), ((701759/1000000),(435827/500000)), ((479477/500000),1), ((23/25),1), ((13903/62500),(44123/125000)), ((776059/1000000),(853921/1000000)), ((180649/500000),(478021/1000000))]

def cuts22 : List Cut := [⟨16,7,false,(151921/200000)⟩, ⟨17,5,false,(218029/250000)⟩, ⟨20,11,false,(44123/125000)⟩, ⟨20,13,true,(180649/500000)⟩, ⟨24,5,true,(809837/1000000)⟩, ⟨25,1,false,(191967/1000000)⟩, ⟨25,3,true,(809883/1000000)⟩, ⟨26,2,true,(106637/250000)⟩, ⟨0,0,true,(111209/500000)⟩, ⟨1,0,false,(193829/500000)⟩, ⟨1,1,true,(143143/1000000)⟩, ⟨4,6,true,(143143/1000000)⟩, ⟨5,7,true,(90013/200000)⟩, ⟨7,11,true,(13903/62500)⟩, ⟨9,2,false,(280473/500000)⟩, ⟨9,12,true,(776059/1000000)⟩]

theorem cuts22_checked : refineBox factors box21 cuts22 = some box22 := by
  decide +kernel

def box23 : Box := [((111209/500000),(193829/500000)), ((143143/1000000),(191941/1000000)), ((106637/250000),(280473/500000)), ((50621/62500),(26839/31250)), ((106397/500000),(191241/500000)), ((809883/1000000),(34883/40000)), ((143143/1000000),(24231/62500)), ((90013/200000),(189861/250000)), ((350983/500000),(87161/100000)), ((959019/1000000),1), ((23/25),1), ((13903/62500),(352787/1000000)), ((776059/1000000),(426933/500000)), ((180769/500000),(477913/1000000))]

def cuts23 : List Cut := [⟨9,13,false,(477913/1000000)⟩, ⟨10,4,true,(106397/500000)⟩, ⟨11,6,false,(24231/62500)⟩, ⟨12,3,false,(26839/31250)⟩, ⟨12,4,false,(191241/500000)⟩, ⟨12,8,true,(350983/500000)⟩, ⟨12,9,true,(959019/1000000)⟩, ⟨14,8,false,(87161/100000)⟩, ⟨15,12,false,(426933/500000)⟩, ⟨16,7,false,(189861/250000)⟩, ⟨17,5,false,(34883/40000)⟩, ⟨20,11,false,(352787/1000000)⟩, ⟨20,13,true,(180769/500000)⟩, ⟨24,5,true,(809883/1000000)⟩, ⟨25,1,false,(191941/1000000)⟩, ⟨25,3,true,(50621/62500)⟩]

theorem cuts23_checked : refineBox factors box22 cuts23 = some box23 := by
  decide +kernel

def box24 : Box := [((3478/15625),(12111/31250)), ((14319/100000),(191941/1000000)), ((53321/125000),(560623/1000000)), ((50621/62500),(429409/500000)), ((21289/100000),(191151/500000)), ((809883/1000000),(34883/40000)), ((14319/100000),(96853/250000)), ((14071/31250),(189861/250000)), ((351099/500000),(87161/100000)), ((239773/250000),1), ((23/25),1), ((222617/1000000),(352787/1000000)), ((388121/500000),(426933/500000)), ((180769/500000),(477797/1000000))]

def cuts24 : List Cut := [⟨26,2,true,(53321/125000)⟩, ⟨0,0,true,(3478/15625)⟩, ⟨1,0,false,(12111/31250)⟩, ⟨1,1,true,(14319/100000)⟩, ⟨4,6,true,(14319/100000)⟩, ⟨5,7,true,(14071/31250)⟩, ⟨7,11,true,(222617/1000000)⟩, ⟨9,2,false,(560623/1000000)⟩, ⟨9,12,true,(388121/500000)⟩, ⟨9,13,false,(477797/1000000)⟩, ⟨10,4,true,(21289/100000)⟩, ⟨11,6,false,(96853/250000)⟩, ⟨12,3,false,(429409/500000)⟩, ⟨12,4,false,(191151/500000)⟩, ⟨12,8,true,(351099/500000)⟩, ⟨12,9,true,(239773/250000)⟩]

theorem cuts24_checked : refineBox factors box23 cuts24 = some box24 := by
  decide +kernel

def box25 : Box := [((22279/100000),(387437/1000000)), ((35811/250000),(191913/1000000)), ((42659/100000),(560623/1000000)), ((809981/1000000),(429409/500000)), ((21289/100000),(191151/500000)), ((50621/62500),(872031/1000000)), ((35811/250000),(96853/250000)), ((90101/200000),(379639/500000)), ((351099/500000),(871573/1000000)), ((239773/250000),1), ((23/25),1), ((222819/1000000),(35259/100000)), ((388121/500000),(42691/50000)), ((90433/250000),(477797/1000000))]

def cuts25 : List Cut := [⟨14,8,false,(871573/1000000)⟩, ⟨15,12,false,(42691/50000)⟩, ⟨16,7,false,(379639/500000)⟩, ⟨17,5,false,(872031/1000000)⟩, ⟨20,11,false,(35259/100000)⟩, ⟨20,13,true,(90433/250000)⟩, ⟨24,5,true,(50621/62500)⟩, ⟨25,1,false,(191913/1000000)⟩, ⟨25,3,true,(809981/1000000)⟩, ⟨26,2,true,(42659/100000)⟩, ⟨0,0,true,(22279/100000)⟩, ⟨1,0,false,(387437/1000000)⟩, ⟨1,1,true,(35811/250000)⟩, ⟨4,6,true,(35811/250000)⟩, ⟨5,7,true,(90101/200000)⟩, ⟨7,11,true,(222819/1000000)⟩]

theorem cuts25_checked : refineBox factors box24 cuts25 = some box25 := by
  decide +kernel

def box26 : Box := [((22279/100000),(387437/1000000)), ((35811/250000),(191913/1000000)), ((42659/100000),(280177/500000)), ((809981/1000000),(858791/1000000)), ((8519/40000),(382149/1000000)), ((809981/1000000),(108999/125000)), ((35811/250000),(387141/1000000)), ((90101/200000),(759123/1000000)), ((702399/1000000),(871531/1000000)), ((479577/500000),1), ((23/25),1), ((222819/1000000),(352399/1000000)), ((776397/1000000),(106721/125000)), ((361961/1000000),(119423/250000))]

def cuts26 : List Cut := [⟨9,2,false,(280177/500000)⟩, ⟨9,12,true,(776397/1000000)⟩, ⟨9,13,false,(119423/250000)⟩, ⟨10,4,true,(8519/40000)⟩, ⟨11,6,false,(387141/1000000)⟩, ⟨12,3,false,(858791/1000000)⟩, ⟨12,4,false,(382149/1000000)⟩, ⟨12,8,true,(702399/1000000)⟩, ⟨12,9,true,(479577/500000)⟩, ⟨14,8,false,(871531/1000000)⟩, ⟨15,12,false,(106721/125000)⟩, ⟨16,7,false,(759123/1000000)⟩, ⟨17,5,false,(108999/125000)⟩, ⟨20,11,false,(352399/1000000)⟩, ⟨20,13,true,(361961/1000000)⟩, ⟨24,5,true,(809981/1000000)⟩]

theorem cuts26_checked : refineBox factors box25 cuts26 = some box26 := by
  decide +kernel

def box27 : Box := [((111481/500000),(77467/200000)), ((14329/100000),(11993/62500)), ((426609/1000000),(280023/500000)), ((50627/62500),(858763/1000000)), ((213067/1000000),(15279/40000)), ((809981/1000000),(108999/125000)), ((14329/100000),(386867/1000000)), ((450709/1000000),(759123/1000000)), ((702399/1000000),(871531/1000000)), ((479577/500000),1), ((23/25),1), ((222987/1000000),(352399/1000000)), ((194143/250000),(106721/125000)), ((361961/1000000),(477581/1000000))]

def cuts27 : List Cut := [⟨25,1,false,(11993/62500)⟩, ⟨25,3,true,(50627/62500)⟩, ⟨26,2,true,(426609/1000000)⟩, ⟨0,0,true,(111481/500000)⟩, ⟨1,0,false,(77467/200000)⟩, ⟨1,1,true,(14329/100000)⟩, ⟨4,6,true,(14329/100000)⟩, ⟨5,7,true,(450709/1000000)⟩, ⟨7,11,true,(222987/1000000)⟩, ⟨9,2,false,(280023/500000)⟩, ⟨9,12,true,(194143/250000)⟩, ⟨9,13,false,(477581/1000000)⟩, ⟨10,4,true,(213067/1000000)⟩, ⟨11,6,false,(386867/1000000)⟩, ⟨12,3,false,(858763/1000000)⟩, ⟨12,4,false,(15279/40000)⟩]

theorem cuts27_checked : refineBox factors box26 cuts27 = some box27 := by
  decide +kernel

def box28 : Box := [((111481/500000),(77467/200000)), ((14329/100000),(191861/1000000)), ((426629/1000000),(280023/500000)), ((32403/40000),(858763/1000000)), ((213067/1000000),(15279/40000)), ((50627/62500),(17439/20000)), ((14329/100000),(386867/1000000)), ((450709/1000000),(758963/1000000)), ((702623/1000000),(435747/500000)), ((38369/40000),1), ((23/25),1), ((222987/1000000),(22013/62500)), ((194143/250000),(853723/1000000)), ((181077/500000),(477581/1000000))]

def cuts28 : List Cut := [⟨12,8,true,(702623/1000000)⟩, ⟨12,9,true,(38369/40000)⟩, ⟨14,8,false,(435747/500000)⟩, ⟨15,12,false,(853723/1000000)⟩, ⟨16,7,false,(758963/1000000)⟩, ⟨17,5,false,(17439/20000)⟩, ⟨20,11,false,(22013/62500)⟩, ⟨20,13,true,(181077/500000)⟩, ⟨24,5,true,(50627/62500)⟩, ⟨25,1,false,(191861/1000000)⟩, ⟨25,3,true,(32403/40000)⟩, ⟨26,2,true,(426629/1000000)⟩]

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

def refinedStep0Signs : List SFact := Bracket.fact (2,6,7) false :: starting

theorem refinedStep0_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) starting) : AllHold (SFact.Holds W) refinedStep0Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 2) (V 6) (V 7) < 0
    have hne := p.area_ne 2 6 7 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 7) (V 0) (V 2) (V 6) :=
      ⟨(show OrientHolds true (Bracket.eval W (0,2,7)) from Bracket.read_sound hs (by decide +kernel)), hn, (show OrientHolds true (Bracket.eval W (6,0,7)) from Bracket.read_sound hs (by decide +kernel))⟩
    have hl := p.one_cost 0 2 6 7 (by decide)  hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) refinedBox 0 2 6 true
      [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((221148049153/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep1Signs : List SFact := Bracket.fact (0,5,6) false :: refinedStep0Signs

theorem refinedStep1_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep0Signs) : AllHold (SFact.Holds W) refinedStep1Signs := by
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
      [(1,[4, 5]), (-1,[0, 4])] ((2478971913/10000000000))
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((391336171/1953125000))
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((391336171/1953125000))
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((391336171/1953125000))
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((391336171/1953125000))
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((391336171/1953125000))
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
      [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((391336171/1953125000))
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
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((179236395029/1000000000000))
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
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((179236395029/1000000000000))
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
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((179236395029/1000000000000))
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
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((179236395029/1000000000000))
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
      [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((179236395029/1000000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedStep13 : List (Plucker × SFact) :=
  [(⟨0,2,4,6,7⟩, Bracket.fact (0,4,6) true),
    (⟨0,2,4,6,8⟩, Bracket.fact (0,6,8) false),
    (⟨0,2,4,6,9⟩, Bracket.fact (0,6,9) false),
    (⟨2,0,4,6,8⟩, Bracket.fact (2,6,8) false),
    (⟨2,0,4,6,9⟩, Bracket.fact (2,6,9) false),
    (⟨3,0,4,6,8⟩, Bracket.fact (3,6,8) false),
    (⟨3,0,4,6,9⟩, Bracket.fact (3,6,9) false),
    (⟨3,0,5,6,7⟩, Bracket.fact (3,6,7) false),
    (⟨4,0,5,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,0,5,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,0,5,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,3,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨5,0,3,6,8⟩, Bracket.fact (5,6,8) true),
    (⟨5,0,3,6,9⟩, Bracket.fact (5,6,9) true),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨6,0,4,7,8⟩, Bracket.fact (6,7,8) false),
    (⟨6,0,4,7,9⟩, Bracket.fact (6,7,9) false),
    (⟨8,0,2,6,9⟩, Bracket.fact (8,0,9) false)]

def refinedStep13Signs : List SFact := (applyTrace refinedStep12Signs refinedStep13).getD []

theorem refinedStep13_checked : applyTrace refinedStep12Signs refinedStep13 = some refinedStep13Signs := by
  decide +kernel

def refinedStep14Signs : List SFact := Bracket.fact (2,5,6) false :: refinedStep13Signs

theorem refinedStep14_sound (p : Placement a h b c e f X) (hbox : refinedBox.Holds z)
    (hs : AllHold (SFact.Holds W) refinedStep13Signs) : AllHold (SFact.Holds W) refinedStep14Signs := by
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
      [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((26549880619/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def refinedSigns : List SFact := refinedStep14Signs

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
  exact hs15

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpmp
