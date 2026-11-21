module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! The fixed sign and coordinate row `rpppmp` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpppmp

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

def assumptions : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) true, Bracket.fact (3,5,6) false, Bracket.fact (0,4,6) true]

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
    (⟨4,0,5,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,0,5,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,0,5,6,9⟩, Bracket.fact (4,6,9) true),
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

def factor2 : Polynomial := [(-1,[0]), (1,[7]), (1,[0, 6]), (-1,[3, 6]), ((-93/1000),[])]

def factor3 : Polynomial := [(-1,[0]), (1,[9]), (1,[0, 8]), (-1,[3, 8]), ((-279/1000),[])]

def factor4 : Polynomial := [(-1,[0, 4]), (1,[4, 5]), ((-93/1000),[])]

def factor5 : Polynomial := [(-1,[0, 6]), (1,[6, 9]), (1,[0, 8]), (-1,[7, 8]), ((-93/1000),[])]

def factor6 : Polynomial := [(-1,[0, 10]), (1,[10, 13]), (1,[0, 12]), (-1,[11, 12]), ((-93/1000),[])]

def factor7 : Polynomial := [(-1,[1, 11]), (1,[2, 11]), ((-93/1000),[])]

def factor8 : Polynomial := [(-1,[1]), (1,[6]), (1,[1, 7]), (-1,[4, 7]), ((-93/1000),[])]

def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (-1,[2, 3]), (1,[3, 10]), ((-279/1000),[])]

def factor10 : Polynomial := [(-1,[13]), (1,[2, 13]), (-1,[2, 3]), (1,[3, 12]), ((-93/1000),[])]

def factor11 : Polynomial := [(-1,[2]), (1,[6]), (1,[2, 7]), (-1,[4, 7]), ((-93/1000),[])]

def factor12 : Polynomial := [(1,[8]), (1,[9]), (1,[3, 4]), (-1,[4, 9]), (-1,[3, 8]), ((-1093/1000),[])]

def factor13 : Polynomial := [(1,[5]), (-1,[7]), (1,[3, 6]), (-1,[5, 6]), ((-93/1000),[])]

def factor14 : Polynomial := [(1,[7]), (-1,[11]), (-1,[3, 6]), (1,[6, 11]), (1,[3, 10]), (-1,[7, 10]), ((-279/1000),[])]

def factor15 : Polynomial := [(1,[9]), (-1,[11]), (-1,[3, 8]), (1,[8, 11]), (1,[3, 10]), (-1,[9, 10]), ((-93/1000),[])]

def factor16 : Polynomial := [(-1,[11]), (1,[13]), (1,[3, 10]), (-1,[10, 13]), (-1,[3, 12]), (1,[11, 12]), ((-93/1000),[])]

def factor17 : Polynomial := [(1,[8]), (-1,[4, 9]), (1,[4, 5]), (-1,[5, 8]), ((-93/1000),[])]

def factor18 : Polynomial := [(-1,[6]), (1,[8]), (-1,[4, 9]), (1,[6, 9]), (1,[4, 7]), (-1,[7, 8]), ((-93/1000),[])]

def factor19 : Polynomial := [(-1,[5, 6]), (1,[6, 9]), (1,[5, 8]), (-1,[7, 8]), ((-93/1000),[])]

def factor20 : Polynomial := [(-1,[6, 13]), (-1,[7, 10]), (1,[10, 13]), (1,[7, 12]), (1,[6, 11]), (-1,[11, 12]), ((-93/1000),[])]

def factor21 : Polynomial := [(5,[0]), (-5,[11]), (3,[0, 10]), (-11,[10, 13]), (-11,[0, 12]), (11,[11, 12]), (3,[0, 2]), (-3,[2, 11]), (5,[3, 10])]

def factor22 : Polynomial := [(5,[0]), (-5,[13]), (3,[0, 2]), (-3,[2, 13]), (-11,[0, 12]), (5,[3, 12]), (3,[0, 10]), (-3,[10, 13]), (3,[11, 12])]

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
  have hb := p.signed_clearance 0 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.signed_clearance 2 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,5,6)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.signed_clearance 3 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,5,6)) from Bracket.read_sound hs (by decide +kernel))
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
  simp only [sarea_self₁₃, sarea_self₂₃, mul_zero, min_self, max_self, max_eq_left hcC, max_eq_right hcE] at hb
  norm_num [factor21,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor22_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor22.eval z := by
  have hb := (p.barycentric_line (V 0) (V 9)).2
  change 11*sarea (V 0) (V 9) (V 9) ≤ max (3*sarea (V 0) (V 9) (V 3)) (5*sarea (V 0) (V 9) (V 3)) + max (3*sarea (V 0) (V 9) (V 4)) (5*sarea (V 0) (V 9) (V 4)) + max (3*sarea (V 0) (V 9) (V 8)) (5*sarea (V 0) (V 9) (V 8)) at hb
  have hcC : 5*Bracket.eval W (0,9,3) ≤ 3*Bracket.eval W (0,9,3) := by
    have hd : Bracket.eval W (0,9,3) < 0 := (show OrientHolds false (Bracket.eval W (0,9,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 0) (V 9) (V 3) ≤ 3*sarea (V 0) (V 9) (V 3) at hcC
  have hcE : 3*Bracket.eval W (0,9,4) ≤ 5*Bracket.eval W (0,9,4) := by
    have hd : 0 < Bracket.eval W (0,9,4) := (show OrientHolds true (Bracket.eval W (0,9,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 3*sarea (V 0) (V 9) (V 4) ≤ 5*sarea (V 0) (V 9) (V 4) at hcE
  have hcR : 5*Bracket.eval W (0,9,8) ≤ 3*Bracket.eval W (0,9,8) := by
    have hd : Bracket.eval W (0,9,8) < 0 := (show OrientHolds false (Bracket.eval W (0,9,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 0) (V 9) (V 8) ≤ 3*sarea (V 0) (V 9) (V 8) at hcR
  simp only [sarea_self₁₃, sarea_self₂₃, mul_zero, min_self, max_self, max_eq_left hcC, max_eq_right hcE, max_eq_left hcR] at hb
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

def box0 : Box := [((30/163),(119579/203000)), ((113977/1000000),(203/897)), ((93/250),(606561/1000000)), ((6940/8963),(883127/1000000)), ((113977/1000000),(124417/250000)), ((6940/8963),1), ((230973/1000000),(59871/100000)), ((344323/1000000),(440003/500000)), ((263009/500000),(175937/200000)), ((451129/500000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((381/550),(9827/11000)), ((277049/1000000),(458691/863500))]

def cuts0 : List Cut := [⟨1,1,true,(113977/1000000)⟩, ⟨2,7,true,(344323/1000000)⟩, ⟨3,8,false,(909709/1000000)⟩, ⟨4,4,true,(113977/1000000)⟩, ⟨6,13,true,(277049/1000000)⟩, ⟨7,11,true,(18787/100000)⟩, ⟨8,6,true,(206977/1000000)⟩, ⟨9,2,false,(606561/1000000)⟩, ⟨11,6,true,(230973/1000000)⟩, ⟨12,3,false,(883127/1000000)⟩, ⟨12,4,false,(124417/250000)⟩, ⟨12,8,true,(263009/500000)⟩, ⟨12,9,true,(451129/500000)⟩, ⟨13,7,false,(440003/500000)⟩, ⟨14,6,false,(59871/100000)⟩, ⟨15,8,false,(175937/200000)⟩]

theorem cuts0_checked : refineBox factors initialBox cuts0 = some box0 := by
  decide +kernel

def box1 : Box := [((118/625),(458833/1000000)), ((132047/1000000),(214157/1000000)), ((416529/1000000),(606561/1000000)), ((31331/40000),(883127/1000000)), ((132047/1000000),(124417/250000)), ((6940/8963),(893093/1000000)), ((230973/1000000),(59871/100000)), ((419107/1000000),(430067/500000)), ((263009/500000),(175937/200000)), ((451129/500000),1), ((23/25),1), ((19599/100000),(71079/157000)), ((712967/1000000),(866237/1000000)), ((6701/20000),(262447/500000))]

def cuts1 : List Cut := [⟨16,12,false,(866237/1000000)⟩, ⟨17,5,false,(893093/1000000)⟩, ⟨18,7,false,(54909/62500)⟩, ⟨19,7,false,(430067/500000)⟩, ⟨20,13,true,(6701/20000)⟩, ⟨26,1,false,(214157/1000000)⟩, ⟨26,3,true,(31331/40000)⟩, ⟨27,2,true,(416529/1000000)⟩, ⟨28,12,true,(712967/1000000)⟩, ⟨29,13,false,(262447/500000)⟩, ⟨0,0,true,(118/625)⟩, ⟨1,0,false,(458833/1000000)⟩, ⟨1,1,true,(132047/1000000)⟩, ⟨2,7,true,(419107/1000000)⟩, ⟨4,4,true,(132047/1000000)⟩, ⟨7,11,true,(19599/100000)⟩]

theorem cuts1_checked : refineBox factors box0 cuts1 = some box1 := by
  decide +kernel

def box2 : Box := [((118/625),(458833/1000000)), ((132047/1000000),(214157/1000000)), ((416529/1000000),(37123/62500)), ((31331/40000),(875609/1000000)), ((132047/1000000),(45057/100000)), ((6940/8963),(444689/500000)), ((66209/250000),(147369/250000)), ((419107/1000000),(795463/1000000)), ((280581/500000),(438901/500000)), ((184093/200000),1), ((23/25),1), ((19599/100000),(389209/1000000)), ((743199/1000000),(863159/1000000)), ((22331/62500),(130319/250000))]

def cuts2 : List Cut := [⟨9,2,false,(37123/62500)⟩, ⟨9,11,false,(80991/200000)⟩, ⟨10,12,true,(743199/1000000)⟩, ⟨10,13,false,(130319/250000)⟩, ⟨11,6,true,(66209/250000)⟩, ⟨12,3,false,(875609/1000000)⟩, ⟨12,4,false,(45057/100000)⟩, ⟨12,8,true,(280581/500000)⟩, ⟨12,9,true,(184093/200000)⟩, ⟨13,7,false,(795463/1000000)⟩, ⟨14,6,false,(147369/250000)⟩, ⟨15,8,false,(438901/500000)⟩, ⟨16,12,false,(863159/1000000)⟩, ⟨17,5,false,(444689/500000)⟩, ⟨20,11,false,(389209/1000000)⟩, ⟨20,13,true,(22331/62500)⟩]

theorem cuts2_checked : refineBox factors box1 cuts2 = some box2 := by
  decide +kernel

def box3 : Box := [((201333/1000000),(440989/1000000)), ((27033/200000),(207409/1000000)), ((418269/1000000),(292691/500000)), ((399791/500000),(875609/1000000)), ((27033/200000),(45057/100000)), ((31331/40000),(444689/500000)), ((66209/250000),(147369/250000)), ((45277/100000),(795463/1000000)), ((280581/500000),(868647/1000000)), ((184093/200000),1), ((23/25),1), ((202701/1000000),(389209/1000000)), ((380929/500000),(863159/1000000)), ((22331/62500),(63019/125000))]

def cuts3 : List Cut := [⟨21,13,false,(257161/500000)⟩, ⟨24,13,false,(508621/1000000)⟩, ⟨25,5,true,(31331/40000)⟩, ⟨26,1,false,(207409/1000000)⟩, ⟨26,3,true,(399791/500000)⟩, ⟨27,2,true,(418269/1000000)⟩, ⟨29,13,false,(63019/125000)⟩, ⟨0,0,true,(201333/1000000)⟩, ⟨1,0,false,(440989/1000000)⟩, ⟨1,1,true,(27033/200000)⟩, ⟨2,7,true,(45277/100000)⟩, ⟨3,8,false,(868647/1000000)⟩, ⟨4,4,true,(27033/200000)⟩, ⟨7,11,true,(202701/1000000)⟩, ⟨9,2,false,(292691/500000)⟩, ⟨10,12,true,(380929/500000)⟩]

theorem cuts3_checked : refineBox factors box2 cuts3 = some box3 := by
  decide +kernel

def box4 : Box := [((201333/1000000),(440989/1000000)), ((27033/200000),(20523/100000)), ((418269/1000000),(292691/500000)), ((160493/200000),(109151/125000)), ((27033/200000),(404617/1000000)), ((399791/500000),(176943/200000)), ((28607/100000),(576433/1000000)), ((45277/100000),(791753/1000000)), ((119839/200000),(868647/1000000)), ((234389/250000),1), ((23/25),1), ((202701/1000000),(354867/1000000)), ((380929/500000),(861299/1000000)), ((4657/12500),(124363/250000))]

def cuts4 : List Cut := [⟨11,6,true,(28607/100000)⟩, ⟨12,3,false,(109151/125000)⟩, ⟨12,4,false,(404617/1000000)⟩, ⟨12,8,true,(119839/200000)⟩, ⟨12,9,true,(234389/250000)⟩, ⟨13,7,false,(791753/1000000)⟩, ⟨14,6,false,(583897/1000000)⟩, ⟨16,12,false,(861299/1000000)⟩, ⟨17,5,false,(176943/200000)⟩, ⟨20,6,false,(576433/1000000)⟩, ⟨20,11,false,(354867/1000000)⟩, ⟨20,13,true,(4657/12500)⟩, ⟨24,13,false,(124363/250000)⟩, ⟨25,5,true,(399791/500000)⟩, ⟨26,1,false,(20523/100000)⟩, ⟨26,3,true,(160493/200000)⟩]

theorem cuts4_checked : refineBox factors box3 cuts4 = some box4 := by
  decide +kernel

def box5 : Box := [((206567/1000000),(86313/200000)), ((68569/500000),(20523/100000)), ((210237/500000),(22893/40000)), ((160493/200000),(108991/125000)), ((68569/500000),(392489/1000000)), ((399791/500000),(176943/200000)), ((289141/1000000),(576433/1000000)), ((94007/200000),(791753/1000000)), ((30397/50000),(863291/1000000)), ((234389/250000),1), ((23/25),1), ((51869/250000),(354867/1000000)), ((193559/250000),(861299/1000000)), ((4657/12500),(98739/200000))]

def cuts5 : List Cut := [⟨27,2,true,(210237/500000)⟩, ⟨29,13,false,(98739/200000)⟩, ⟨0,0,true,(206567/1000000)⟩, ⟨1,0,false,(86313/200000)⟩, ⟨1,1,true,(68569/500000)⟩, ⟨2,7,true,(94007/200000)⟩, ⟨3,8,false,(863291/1000000)⟩, ⟨4,4,true,(68569/500000)⟩, ⟨7,11,true,(51869/250000)⟩, ⟨9,2,false,(580913/1000000)⟩, ⟨10,2,false,(22893/40000)⟩, ⟨10,12,true,(193559/250000)⟩, ⟨11,6,true,(289141/1000000)⟩, ⟨12,3,false,(108991/125000)⟩, ⟨12,4,false,(392489/1000000)⟩, ⟨12,8,true,(30397/50000)⟩]

theorem cuts5_checked : refineBox factors box4 cuts5 = some box5 := by
  decide +kernel

def box6 : Box := [((213701/1000000),(427227/1000000)), ((138957/1000000),(204063/1000000)), ((210653/500000),(22893/40000)), ((8043/10000),(108991/125000)), ((68569/500000),(392489/1000000)), ((160493/200000),(110371/125000)), ((289141/1000000),(13667/25000)), ((94007/200000),(394009/500000)), ((30397/50000),(863291/1000000)), ((470771/500000),1), ((23/25),1), ((51869/250000),(168297/500000)), ((193559/250000),(215009/250000)), ((7597/20000),(48813/100000))]

def cuts6 : List Cut := [⟨12,9,true,(470771/500000)⟩, ⟨13,7,false,(394009/500000)⟩, ⟨16,12,false,(215009/250000)⟩, ⟨17,5,false,(110371/125000)⟩, ⟨20,6,false,(13667/25000)⟩, ⟨20,11,false,(168297/500000)⟩, ⟨20,13,true,(7597/20000)⟩, ⟨24,13,false,(491017/1000000)⟩, ⟨25,5,true,(160493/200000)⟩, ⟨26,1,false,(204063/1000000)⟩, ⟨26,3,true,(8043/10000)⟩, ⟨27,2,true,(210653/500000)⟩, ⟨29,13,false,(48813/100000)⟩, ⟨0,0,true,(213701/1000000)⟩, ⟨1,0,false,(427227/1000000)⟩, ⟨1,1,true,(138957/1000000)⟩]

theorem cuts6_checked : refineBox factors box5 cuts6 = some box6 := by
  decide +kernel

def box7 : Box := [((213701/1000000),(427227/1000000)), ((138957/1000000),(204063/1000000)), ((210653/500000),(563/1000)), ((8043/10000),(435417/500000)), ((138957/1000000),(19187/50000)), ((160493/200000),(881571/1000000)), ((291809/1000000),(523811/1000000)), ((477467/1000000),(196607/250000)), ((307087/500000),(858957/1000000)), ((188873/200000),1), ((23/25),1), ((107299/500000),(2613/8000)), ((78007/100000),(858283/1000000)), ((7597/20000),(48813/100000))]

def cuts7 : List Cut := [⟨2,7,true,(477467/1000000)⟩, ⟨3,8,false,(858957/1000000)⟩, ⟨4,4,true,(138957/1000000)⟩, ⟨7,11,true,(107299/500000)⟩, ⟨10,2,false,(563/1000)⟩, ⟨10,12,true,(78007/100000)⟩, ⟨11,6,true,(291809/1000000)⟩, ⟨12,3,false,(435417/500000)⟩, ⟨12,4,false,(19187/50000)⟩, ⟨12,8,true,(307087/500000)⟩, ⟨12,9,true,(188873/200000)⟩, ⟨13,7,false,(196607/250000)⟩, ⟨16,12,false,(858283/1000000)⟩, ⟨17,5,false,(881571/1000000)⟩, ⟨20,6,false,(523811/1000000)⟩, ⟨20,11,false,(2613/8000)⟩]

theorem cuts7_checked : refineBox factors box6 cuts7 = some box7 := by
  decide +kernel

def box8 : Box := [((219317/1000000),(211793/500000)), ((140429/1000000),(203063/1000000)), ((425159/1000000),(563/1000)), ((805999/1000000),(435417/500000)), ((140429/1000000),(19187/50000)), ((8043/10000),(881571/1000000)), ((291809/1000000),(523811/1000000)), ((120879/250000),(76377/100000)), ((307087/500000),(10689/12500)), ((188873/200000),1), ((23/25),1), ((220081/1000000),(2613/8000)), ((78007/100000),(858283/1000000)), ((388467/1000000),(242457/500000))]

def cuts8 : List Cut := [⟨20,13,true,(388467/1000000)⟩, ⟨24,13,false,(487507/1000000)⟩, ⟨25,5,true,(8043/10000)⟩, ⟨26,1,false,(203063/1000000)⟩, ⟨26,3,true,(805999/1000000)⟩, ⟨27,2,true,(421973/1000000)⟩, ⟨29,13,false,(242457/500000)⟩, ⟨0,0,true,(219317/1000000)⟩, ⟨1,0,false,(211793/500000)⟩, ⟨1,1,true,(140429/1000000)⟩, ⟨2,7,true,(120879/250000)⟩, ⟨3,8,false,(10689/12500)⟩, ⟨4,4,true,(140429/1000000)⟩, ⟨5,7,false,(76377/100000)⟩, ⟨7,2,true,(425159/1000000)⟩, ⟨7,11,true,(220081/1000000)⟩]

theorem cuts8_checked : refineBox factors box7 cuts8 = some box8 := by
  decide +kernel

def box9 : Box := [((219317/1000000),(211793/500000)), ((140429/1000000),(25273/125000)), ((425159/1000000),(110271/200000)), ((807379/1000000),(434937/500000)), ((140429/1000000),(187871/500000)), ((805999/1000000),(88031/100000)), ((30069/100000),(506469/1000000)), ((120879/250000),(76377/100000)), ((619807/1000000),(10689/12500)), ((946891/1000000),1), ((23/25),1), ((220081/1000000),(63613/200000)), ((788381/1000000),(428439/500000)), ((198549/500000),(484469/1000000))]

def cuts9 : List Cut := [⟨10,2,false,(110271/200000)⟩, ⟨10,12,true,(788381/1000000)⟩, ⟨11,6,true,(30069/100000)⟩, ⟨12,3,false,(434937/500000)⟩, ⟨12,4,false,(187871/500000)⟩, ⟨12,8,true,(619807/1000000)⟩, ⟨12,9,true,(946891/1000000)⟩, ⟨16,12,false,(428439/500000)⟩, ⟨17,5,false,(88031/100000)⟩, ⟨20,6,false,(506469/1000000)⟩, ⟨20,11,false,(63613/200000)⟩, ⟨20,13,true,(198549/500000)⟩, ⟨24,13,false,(484469/1000000)⟩, ⟨25,5,true,(805999/1000000)⟩, ⟨26,1,false,(25273/125000)⟩, ⟨26,3,true,(807379/1000000)⟩]

theorem cuts9_checked : refineBox factors box8 cuts9 = some box9 := by
  decide +kernel

def box10 : Box := [((113159/500000),(420333/1000000)), ((142203/1000000),(25273/125000)), ((108649/250000),(134989/250000)), ((807379/1000000),(108607/125000)), ((142203/1000000),(36853/100000)), ((805999/1000000),(88031/100000)), ((77517/250000),(506469/1000000)), ((494037/1000000),(185989/250000)), ((78127/125000),(851343/1000000)), ((946891/1000000),1), ((23/25),1), ((227299/1000000),(63613/200000)), ((159923/200000),(428439/500000)), ((198549/500000),(482143/1000000))]

def cuts10 : List Cut := [⟨29,13,false,(482143/1000000)⟩, ⟨0,0,true,(113159/500000)⟩, ⟨1,0,false,(420333/1000000)⟩, ⟨1,1,true,(142203/1000000)⟩, ⟨2,7,true,(494037/1000000)⟩, ⟨3,8,false,(851343/1000000)⟩, ⟨4,4,true,(142203/1000000)⟩, ⟨5,7,false,(185989/250000)⟩, ⟨7,2,true,(108649/250000)⟩, ⟨7,11,true,(227299/1000000)⟩, ⟨10,2,false,(134989/250000)⟩, ⟨10,12,true,(159923/200000)⟩, ⟨11,6,true,(77517/250000)⟩, ⟨12,3,false,(108607/125000)⟩, ⟨12,4,false,(36853/100000)⟩, ⟨12,8,true,(78127/125000)⟩]

theorem cuts10_checked : refineBox factors box9 cuts10 = some box10 := by
  decide +kernel

def box11 : Box := [((233813/1000000),(416933/1000000)), ((144133/1000000),(201249/1000000)), ((108649/250000),(134989/250000)), ((809049/1000000),(108607/125000)), ((142203/1000000),(36853/100000)), ((807379/1000000),(879047/1000000)), ((77517/250000),(487081/1000000)), ((20207/40000),(185989/250000)), ((78127/125000),(169387/200000)), ((949177/1000000),1), ((23/25),1), ((227299/1000000),(12403/40000)), ((159923/200000),(855041/1000000)), ((408183/1000000),(479501/1000000))]

def cuts11 : List Cut := [⟨12,9,true,(949177/1000000)⟩, ⟨16,12,false,(855041/1000000)⟩, ⟨17,5,false,(879047/1000000)⟩, ⟨20,6,false,(487081/1000000)⟩, ⟨20,11,false,(12403/40000)⟩, ⟨20,13,true,(408183/1000000)⟩, ⟨24,13,false,(481453/1000000)⟩, ⟨25,5,true,(807379/1000000)⟩, ⟨26,1,false,(201249/1000000)⟩, ⟨26,3,true,(809049/1000000)⟩, ⟨29,13,false,(479501/1000000)⟩, ⟨0,0,true,(233813/1000000)⟩, ⟨1,0,false,(416933/1000000)⟩, ⟨1,1,true,(144133/1000000)⟩, ⟨2,7,true,(20207/40000)⟩, ⟨3,8,false,(169387/200000)⟩]

theorem cuts11_checked : refineBox factors box10 cuts11 = some box11 := by
  decide +kernel

def box12 : Box := [((233813/1000000),(416933/1000000)), ((144133/1000000),(201249/1000000)), ((22203/50000),(524721/1000000)), ((809049/1000000),(867673/1000000)), ((144133/1000000),(3599/10000)), ((807379/1000000),(438773/500000)), ((160177/500000),(113853/250000)), ((20207/40000),(722527/1000000)), ((9862/15625),(169387/200000)), ((47593/50000),1), ((233587/250000),1), ((234953/1000000),(12403/40000)), ((406137/500000),(106627/125000)), ((408183/1000000),(237511/500000))]

def cuts12 : List Cut := [⟨4,4,true,(144133/1000000)⟩, ⟨5,7,false,(722527/1000000)⟩, ⟨7,2,true,(22203/50000)⟩, ⟨7,11,true,(234953/1000000)⟩, ⟨10,2,false,(524721/1000000)⟩, ⟨10,12,true,(406137/500000)⟩, ⟨10,13,false,(237511/500000)⟩, ⟨11,6,true,(160177/500000)⟩, ⟨12,3,false,(867673/1000000)⟩, ⟨12,4,false,(3599/10000)⟩, ⟨12,8,true,(9862/15625)⟩, ⟨12,9,true,(47593/50000)⟩, ⟨16,10,true,(233587/250000)⟩, ⟨16,12,false,(106627/125000)⟩, ⟨17,5,false,(438773/500000)⟩, ⟨20,6,false,(113853/250000)⟩]

theorem cuts12_checked : refineBox factors box11 cuts12 = some box12 := by
  decide +kernel

def box13 : Box := [((122179/500000),(206459/500000)), ((47/320),(1251/6250)), ((461251/1000000),(504929/1000000)), ((810873/1000000),(867673/1000000)), ((47/320),(3599/10000)), ((809049/1000000),(438773/500000)), ((160177/500000),(113853/250000)), ((518843/1000000),(27567/40000)), ((9862/15625),(841359/1000000)), ((47593/50000),1), ((935627/1000000),1), ((61533/250000),(18489/62500)), ((406137/500000),(106627/125000)), ((211107/500000),(237511/500000))]

def cuts13 : List Cut := [⟨20,11,false,(18489/62500)⟩, ⟨20,13,true,(211107/500000)⟩, ⟨25,5,true,(809049/1000000)⟩, ⟨26,1,false,(1251/6250)⟩, ⟨26,3,true,(810873/1000000)⟩, ⟨0,0,true,(122179/500000)⟩, ⟨1,0,false,(206459/500000)⟩, ⟨1,1,true,(47/320)⟩, ⟨2,7,true,(518843/1000000)⟩, ⟨3,8,false,(841359/1000000)⟩, ⟨4,4,true,(47/320)⟩, ⟨5,7,false,(27567/40000)⟩, ⟨7,2,true,(461251/1000000)⟩, ⟨7,11,true,(61533/250000)⟩, ⟨9,10,true,(935627/1000000)⟩, ⟨10,2,false,(504929/1000000)⟩]

theorem cuts13_checked : refineBox factors box12 cuts13 = some box13 := by
  decide +kernel

def box14 : Box := [((122179/500000),(206459/500000)), ((47/320),(1251/6250)), ((461251/1000000),(504929/1000000)), ((40943/50000),(108261/125000)), ((47/320),(63567/200000)), ((809049/1000000),(437183/500000)), ((33759/100000),(377349/1000000)), ((518843/1000000),(588847/1000000)), ((657889/1000000),(841359/1000000)), ((960861/1000000),1), ((242627/250000),1), ((61533/250000),(131299/500000)), ((12978/15625),(84999/100000)), ((444999/1000000),(458329/1000000))]

def cuts14 : List Cut := [⟨10,3,true,(818009/1000000)⟩, ⟨10,12,true,(12978/15625)⟩, ⟨10,13,false,(458329/1000000)⟩, ⟨11,4,false,(63567/200000)⟩, ⟨11,6,true,(33759/100000)⟩, ⟨12,3,false,(108261/125000)⟩, ⟨12,8,true,(657889/1000000)⟩, ⟨12,9,true,(960861/1000000)⟩, ⟨16,10,true,(242627/250000)⟩, ⟨16,12,false,(84999/100000)⟩, ⟨17,5,false,(437183/500000)⟩, ⟨20,6,false,(377349/1000000)⟩, ⟨20,7,false,(588847/1000000)⟩, ⟨20,11,false,(131299/500000)⟩, ⟨20,13,true,(444999/1000000)⟩, ⟨22,3,true,(40943/50000)⟩]

theorem cuts14_checked : refineBox factors box13 cuts14 = some box14 := by
  decide +kernel

def box15 : Box := [((259737/1000000),(329913/1000000)), ((15131/100000),(24837/125000)), ((461251/1000000),(504929/1000000)), ((821439/1000000),(108261/125000)), ((15131/100000),(63567/200000)), ((40943/50000),(437183/500000)), ((43421/125000),(377349/1000000)), ((542361/1000000),(286449/500000)), ((657889/1000000),(752451/1000000)), ((960861/1000000),1), ((242627/250000),1), ((61533/250000),(131299/500000)), ((2081/2500),(84999/100000)), ((444999/1000000),(458329/1000000))]

def cuts15 : List Cut := [⟨23,12,true,(2081/2500)⟩, ⟨25,5,true,(40943/50000)⟩, ⟨26,1,false,(24837/125000)⟩, ⟨29,3,true,(821439/1000000)⟩, ⟨0,0,true,(259737/1000000)⟩, ⟨1,0,false,(81263/200000)⟩, ⟨1,1,true,(15131/100000)⟩, ⟨2,0,false,(329913/1000000)⟩, ⟨2,7,true,(542361/1000000)⟩, ⟨3,8,false,(821189/1000000)⟩, ⟨4,4,true,(15131/100000)⟩, ⟨5,6,true,(43421/125000)⟩, ⟨5,7,false,(286449/500000)⟩, ⟨5,8,false,(752451/1000000)⟩]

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
  exact factor7.false_of_corners (by decide +kernel) box15.lower box15.upper z
    (fun i _ => hbox i) (factor7_nonneg p hs)
    (by decide +kernel)

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpppmp
