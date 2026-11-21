module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! The fixed sign and coordinate row `rpmm` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpmm

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

def assumptions : List SFact := [Bracket.fact (6,8,9) true, Bracket.fact (0,6,7) false, Bracket.fact (3,5,6) false]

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
    (⟨4,0,5,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,0,5,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,0,5,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,3,4,6⟩, Bracket.fact (5,0,6) true),
    (⟨5,0,4,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨5,0,4,7,8⟩, Bracket.fact (5,7,8) false),
    (⟨5,0,4,7,9⟩, Bracket.fact (5,7,9) false),
    (⟨5,2,3,4,6⟩, Bracket.fact (5,2,6) true),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨1,0,4,7,8⟩, Bracket.fact (1,7,8) false),
    (⟨1,0,4,7,9⟩, Bracket.fact (1,7,9) false),
    (⟨6,0,2,4,7⟩, Bracket.fact (6,2,7) true),
    (⟨6,0,3,4,7⟩, Bracket.fact (6,3,7) true),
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

def factor4 : Polynomial := [(1,[0, 6]), (-1,[6, 9]), (-1,[0, 8]), (1,[7, 8]), ((-93/1000),[])]

def factor5 : Polynomial := [(-1,[0, 10]), (1,[10, 13]), (1,[0, 12]), (-1,[11, 12]), ((-93/1000),[])]

def factor6 : Polynomial := [(-1,[1, 11]), (1,[2, 11]), ((-93/1000),[])]

def factor7 : Polynomial := [(-1,[1]), (1,[6]), (1,[1, 7]), (-1,[4, 7]), ((-93/1000),[])]

def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (-1,[2, 3]), (1,[3, 10]), ((-279/1000),[])]

def factor9 : Polynomial := [(-1,[13]), (1,[2, 13]), (-1,[2, 3]), (1,[3, 12]), ((-93/1000),[])]

def factor10 : Polynomial := [(-1,[2]), (1,[6]), (1,[2, 7]), (-1,[4, 7]), ((-93/1000),[])]

def factor11 : Polynomial := [(1,[8]), (1,[9]), (1,[3, 4]), (-1,[4, 9]), (-1,[3, 8]), ((-1093/1000),[])]

def factor12 : Polynomial := [(1,[5]), (-1,[7]), (1,[3, 6]), (-1,[5, 6]), ((-93/1000),[])]

def factor13 : Polynomial := [(1,[7]), (-1,[11]), (-1,[3, 6]), (1,[6, 11]), (1,[3, 10]), (-1,[7, 10]), ((-279/1000),[])]

def factor14 : Polynomial := [(1,[9]), (-1,[11]), (-1,[3, 8]), (1,[8, 11]), (1,[3, 10]), (-1,[9, 10]), ((-93/1000),[])]

def factor15 : Polynomial := [(1,[9]), (-1,[13]), (-1,[3, 8]), (1,[8, 13]), (1,[3, 12]), (-1,[9, 12]), ((-93/1000),[])]

def factor16 : Polynomial := [(-1,[11]), (1,[13]), (1,[3, 10]), (-1,[10, 13]), (-1,[3, 12]), (1,[11, 12]), ((-93/1000),[])]

def factor17 : Polynomial := [(1,[6]), (-1,[4, 7]), (1,[4, 5]), (-1,[5, 6]), ((-93/1000),[])]

def factor18 : Polynomial := [(1,[8]), (-1,[4, 9]), (1,[4, 5]), (-1,[5, 8]), ((-93/1000),[])]

def factor19 : Polynomial := [(-1,[6]), (1,[8]), (-1,[4, 9]), (1,[6, 9]), (1,[4, 7]), (-1,[7, 8]), ((-93/1000),[])]

def factor20 : Polynomial := [(-1,[5, 6]), (1,[6, 9]), (1,[5, 8]), (-1,[7, 8]), ((-93/1000),[])]

def factor21 : Polynomial := [(-1,[6, 13]), (-1,[7, 10]), (1,[10, 13]), (1,[7, 12]), (1,[6, 11]), (-1,[11, 12]), ((-93/1000),[])]

def factor22 : Polynomial := [(1,[8]), ((-449/1000),[]), (1,[4, 5]), (-1,[4, 9]), (-1,[0, 8])]

def factor23 : Polynomial := [(5,[0]), (3,[11]), (-11,[13]), (-11,[0, 12]), (11,[3, 12]), (3,[0, 2]), (-3,[2, 3]), (3,[0, 10]), (-3,[3, 10])]

def factor24 : Polynomial := [(5,[0]), (-5,[11]), (3,[0, 10]), (-11,[10, 13]), (-11,[0, 12]), (11,[11, 12]), (3,[0, 2]), (-3,[2, 11]), (5,[3, 10])]

def factor25 : Polynomial := [(5,[0]), (-5,[13]), (3,[0, 2]), (-3,[2, 13]), (-11,[0, 12]), (5,[3, 12]), (3,[0, 10]), (-3,[10, 13]), (3,[11, 12])]

def factor26 : Polynomial := [(3,[11]), (-11,[13]), (11,[2, 13]), (-8,[2, 3]), (11,[3, 12]), (-3,[2, 11]), (-3,[3, 10])]

def factor27 : Polynomial := [(5,[5]), (3,[11]), (-11,[13]), (11,[3, 12]), (-11,[5, 12]), (3,[2, 5]), (-3,[2, 3]), (-3,[3, 10]), (3,[5, 10])]

def factor28 : Polynomial := [(1,[5]), (-1,[3])]

def factor29 : Polynomial := [(1,[3]), (-1,[3, 1]), ((-347/500),[])]

def factor30 : Polynomial := [(1,[5, 2]), ((-93/250),[])]

def factor31 : Polynomial := [((907/1000),[]), (-1,[3]), (-1,[4]), (1,[3, 4])]

def factor32 : Polynomial := [(11,[12]), (-5,[2]), (-3,[10]), (-3,[])]

def factor33 : Polynomial := [(-11,[13]), (5,[3]), (3,[11])]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]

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
  have hb := p.signed_clearance 0 6 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.signed_clearance 2 3 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor6,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor7_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor7.eval z := by
  have hb := p.signed_clearance 2 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,5,6)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.signed_clearance 3 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (3,5,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor10,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor11_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor11.eval z := by
  have hb := p.signed_clearance 4 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor11,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor12_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor12.eval z := by
  have hb := p.signed_clearance 4 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,1,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor12,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor13_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor13.eval z := by
  have hb := p.one_cost 4 6 8 9 (by decide) (triangleTests_sound (a := 4) (b := 6) (c := 8) (x := 9) hs (by decide +kernel))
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
  have hb := p.signed_clearance 4 7 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,9)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.signed_clearance 5 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor17,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor18_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor18.eval z := by
  have hb := p.signed_clearance 5 1 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor18,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor19_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor19.eval z := by
  have hb := p.signed_clearance 5 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,6,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor19,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor20_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor20.eval z := by
  have hb := p.signed_clearance 1 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (1,6,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor20,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor21_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor21.eval z := by
  have hb := p.signed_clearance 6 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor21,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor22_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor22.eval z := by
  have hb := p.one_quad_cost 0 7 5 1 6 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,7,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,5,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
  norm_num [factor22,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor23_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor23.eval z := by
  have hb := (p.barycentric_line (V 0) (V 4)).2
  change 11*sarea (V 0) (V 4) (V 9) ≤ max (3*sarea (V 0) (V 4) (V 3)) (5*sarea (V 0) (V 4) (V 3)) + max (3*sarea (V 0) (V 4) (V 4)) (5*sarea (V 0) (V 4) (V 4)) + max (3*sarea (V 0) (V 4) (V 8)) (5*sarea (V 0) (V 4) (V 8)) at hb
  have hcC : 5*Bracket.eval W (0,4,3) ≤ 3*Bracket.eval W (0,4,3) := by
    have hd : Bracket.eval W (0,4,3) < 0 := (show OrientHolds false (Bracket.eval W (0,4,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 0) (V 4) (V 3) ≤ 3*sarea (V 0) (V 4) (V 3) at hcC
  have hcR : 5*Bracket.eval W (0,4,8) ≤ 3*Bracket.eval W (0,4,8) := by
    have hd : Bracket.eval W (0,4,8) < 0 := (show OrientHolds false (Bracket.eval W (0,4,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 0) (V 4) (V 8) ≤ 3*sarea (V 0) (V 4) (V 8) at hcR
  simp only [sarea_self₁₃, sarea_self₂₃, mul_zero, min_self, max_self, max_eq_left hcC, max_eq_left hcR] at hb
  norm_num [factor23,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor24_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor24.eval z := by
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
  norm_num [factor24,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor25_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor25.eval z := by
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
  norm_num [factor25,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor26_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor26.eval z := by
  have hb := (p.barycentric_line (V 3) (V 4)).2
  change 11*sarea (V 3) (V 4) (V 9) ≤ max (3*sarea (V 3) (V 4) (V 3)) (5*sarea (V 3) (V 4) (V 3)) + max (3*sarea (V 3) (V 4) (V 4)) (5*sarea (V 3) (V 4) (V 4)) + max (3*sarea (V 3) (V 4) (V 8)) (5*sarea (V 3) (V 4) (V 8)) at hb
  have hcR : 5*Bracket.eval W (3,4,8) ≤ 3*Bracket.eval W (3,4,8) := by
    have hd : Bracket.eval W (3,4,8) < 0 := (show OrientHolds false (Bracket.eval W (3,4,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 3) (V 4) (V 8) ≤ 3*sarea (V 3) (V 4) (V 8) at hcR
  simp only [sarea_self₁₃, sarea_self₂₃, mul_zero, min_self, max_self, max_eq_left hcR] at hb
  norm_num [factor26,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor27_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor27.eval z := by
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
  norm_num [factor27,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor28_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor28.eval z := by
  have hb := p.anchors.2.2.2.2.2.2.2.1
  norm_num [factor28,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor29_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor29.eval z := by
  have hb := p.side_support
  norm_num [factor29,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor30_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor30.eval z := by
  have hb := p.lower_diagonal_area
  norm_num [factor30,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor31_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor31.eval z := by
  have hb := p.top_budget
  norm_num [factor31,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor32_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor32.eval z := by
  have hb := p.inner_coordinates.1
  norm_num [factor32,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor33_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor33.eval z := by
  have hb := p.inner_coordinates.2.2.2
  norm_num [factor33,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factors_nonneg (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) derived) :
    ∀ F ∈ factors, 0 ≤ F.eval z := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg p hs, factor1_nonneg p hs, factor2_nonneg p hs, factor3_nonneg p hs, factor4_nonneg p hs, factor5_nonneg p hs, factor6_nonneg p hs, factor7_nonneg p hs, factor8_nonneg p hs, factor9_nonneg p hs, factor10_nonneg p hs, factor11_nonneg p hs, factor12_nonneg p hs, factor13_nonneg p hs, factor14_nonneg p hs, factor15_nonneg p hs, factor16_nonneg p hs, factor17_nonneg p hs, factor18_nonneg p hs, factor19_nonneg p hs, factor20_nonneg p hs, factor21_nonneg p hs, factor22_nonneg p hs, factor23_nonneg p hs, factor24_nonneg p hs, factor25_nonneg p hs, factor26_nonneg p hs, factor27_nonneg p hs, factor28_nonneg p, factor29_nonneg p, factor30_nonneg p, factor31_nonneg p, factor32_nonneg p, factor33_nonneg p,List.forall_mem_nil _⟩

def box0 : Box := [((30/163),(119579/203000)), ((113977/1000000),(203/897)), ((93/250),(606561/1000000)), ((6940/8963),(895037/1000000)), ((113977/1000000),(1189441/2023000)), ((6940/8963),1), ((230973/1000000),(605469/1000000)), ((7123/20000),(882757/1000000)), ((263009/500000),(220091/250000)), ((879257/1000000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((381/550),(86849/100000)), ((277049/1000000),(458691/863500))]

def cuts0 : List Cut := [⟨1,1,true,(113977/1000000)⟩, ⟨2,7,true,(344323/1000000)⟩, ⟨3,4,true,(113977/1000000)⟩, ⟨4,7,true,(7123/20000)⟩, ⟨5,13,true,(277049/1000000)⟩, ⟨6,11,true,(18787/100000)⟩, ⟨7,6,true,(206977/1000000)⟩, ⟨8,2,false,(606561/1000000)⟩, ⟨10,6,true,(230973/1000000)⟩, ⟨11,3,false,(895037/1000000)⟩, ⟨11,8,true,(263009/500000)⟩, ⟨11,9,true,(879257/1000000)⟩, ⟨12,7,false,(882757/1000000)⟩, ⟨13,6,false,(605469/1000000)⟩, ⟨14,8,false,(220091/250000)⟩, ⟨16,12,false,(86849/100000)⟩]

theorem cuts0_checked : refineBox factors initialBox cuts0 = some box0 := by
  decide +kernel

def box1 : Box := [((118/625),(127673/250000)), ((126369/1000000),(112307/500000)), ((402277/1000000),(606561/1000000)), ((31331/40000),(895037/1000000)), ((113977/1000000),(114177/200000)), ((6940/8963),(184947/200000)), ((230973/1000000),(605469/1000000)), ((419107/1000000),(870861/1000000)), ((263009/500000),(220091/250000)), ((879257/1000000),1), ((23/25),1), ((18787/100000),(446281/1000000)), ((706489/1000000),(86849/100000)), ((335423/1000000),(132137/250000))]

def cuts1 : List Cut := [⟨18,5,false,(184947/200000)⟩, ⟨19,7,false,(219663/250000)⟩, ⟨20,7,false,(870861/1000000)⟩, ⟨21,11,false,(446281/1000000)⟩, ⟨21,13,true,(335423/1000000)⟩, ⟨22,0,false,(520357/1000000)⟩, ⟨29,1,false,(112307/500000)⟩, ⟨29,3,true,(31331/40000)⟩, ⟨30,2,true,(402277/1000000)⟩, ⟨31,4,false,(114177/200000)⟩, ⟨32,12,true,(706489/1000000)⟩, ⟨33,13,false,(132137/250000)⟩, ⟨0,0,true,(118/625)⟩, ⟨1,0,false,(127673/250000)⟩, ⟨1,1,true,(126369/1000000)⟩, ⟨2,7,true,(419107/1000000)⟩]

theorem cuts1_checked : refineBox factors box0 cuts1 = some box1 := by
  decide +kernel

def box2 : Box := [((118/625),(127673/250000)), ((126369/1000000),(112307/500000)), ((402277/1000000),(120441/200000)), ((31331/40000),(438329/500000)), ((126369/1000000),(451249/1000000)), ((6940/8963),(889861/1000000)), ((254999/1000000),(1183/2000)), ((237793/500000),(204869/250000)), ((138871/250000),(878281/1000000)), ((183881/200000),1), ((23/25),1), ((24209/125000),(214133/500000)), ((146037/200000),(431917/500000)), ((335423/1000000),(132137/250000))]

def cuts2 : List Cut := [⟨3,4,true,(126369/1000000)⟩, ⟨4,7,true,(237793/500000)⟩, ⟨6,11,true,(24209/125000)⟩, ⟨8,2,false,(120441/200000)⟩, ⟨8,11,false,(214133/500000)⟩, ⟨9,12,true,(146037/200000)⟩, ⟨10,6,true,(254999/1000000)⟩, ⟨11,3,false,(438329/500000)⟩, ⟨11,4,false,(451249/1000000)⟩, ⟨11,8,true,(138871/250000)⟩, ⟨11,9,true,(183881/200000)⟩, ⟨12,7,false,(204869/250000)⟩, ⟨13,6,false,(1183/2000)⟩, ⟨14,8,false,(878281/1000000)⟩, ⟨16,12,false,(431917/500000)⟩, ⟨18,5,false,(889861/1000000)⟩]

theorem cuts2_checked : refineBox factors box1 cuts2 = some box2 := by
  decide +kernel

def box3 : Box := [((39089/200000),(221757/500000)), ((5357/40000),(104179/500000)), ((209021/500000),(120441/200000)), ((158877/200000),(438329/500000)), ((5357/40000),(451249/1000000)), ((31331/40000),(889861/1000000)), ((254999/1000000),(1183/2000)), ((511527/1000000),(204869/250000)), ((558103/1000000),(878281/1000000)), ((183881/200000),1), ((23/25),1), ((24209/125000),(387643/1000000)), ((146037/200000),(431917/500000)), ((357331/1000000),(252101/500000))]

def cuts3 : List Cut := [⟨21,11,false,(387643/1000000)⟩, ⟨21,13,true,(357331/1000000)⟩, ⟨22,0,false,(121131/250000)⟩, ⟨22,8,true,(558103/1000000)⟩, ⟨24,13,false,(64979/125000)⟩, ⟨27,13,false,(7956/15625)⟩, ⟨28,5,true,(31331/40000)⟩, ⟨29,1,false,(104179/500000)⟩, ⟨29,3,true,(158877/200000)⟩, ⟨30,2,true,(209021/500000)⟩, ⟨33,13,false,(252101/500000)⟩, ⟨0,0,true,(39089/200000)⟩, ⟨1,0,false,(221757/500000)⟩, ⟨1,1,true,(5357/40000)⟩, ⟨3,4,true,(5357/40000)⟩, ⟨4,7,true,(511527/1000000)⟩]

theorem cuts3_checked : refineBox factors box2 cuts3 = some box3 := by
  decide +kernel

def box4 : Box := [((39089/200000),(221757/500000)), ((5357/40000),(104179/500000)), ((209021/500000),(147133/250000)), ((158877/200000),(43753/50000)), ((5357/40000),(21299/50000)), ((31331/40000),(443693/500000)), ((139107/500000),(278413/500000)), ((511527/1000000),(99093/125000)), ((293113/500000),(54831/62500)), ((930663/1000000),1), ((23/25),1), ((198599/1000000),(344319/1000000)), ((95167/125000),(21563/25000)), ((371533/1000000),(252101/500000))]

def cuts4 : List Cut := [⟨6,11,true,(198599/1000000)⟩, ⟨8,2,false,(147133/250000)⟩, ⟨9,12,true,(95167/125000)⟩, ⟨10,6,true,(139107/500000)⟩, ⟨11,3,false,(43753/50000)⟩, ⟨11,4,false,(21299/50000)⟩, ⟨11,8,true,(293113/500000)⟩, ⟨11,9,true,(930663/1000000)⟩, ⟨12,7,false,(99093/125000)⟩, ⟨13,6,false,(14689/25000)⟩, ⟨14,8,false,(54831/62500)⟩, ⟨16,12,false,(21563/25000)⟩, ⟨18,5,false,(443693/500000)⟩, ⟨21,6,false,(278413/500000)⟩, ⟨21,11,false,(344319/1000000)⟩, ⟨21,13,true,(371533/1000000)⟩]

theorem cuts4_checked : refineBox factors box3 cuts4 = some box4 := by
  decide +kernel

def box5 : Box := [((51143/250000),(2737/6250)), ((136201/1000000),(3233/15625)), ((52401/125000),(288191/500000)), ((200329/250000),(43753/50000)), ((136201/1000000),(21299/50000)), ((158877/200000),(443693/500000)), ((57571/200000),(278413/500000)), ((270421/500000),(99093/125000)), ((293113/500000),(54831/62500)), ((930663/1000000),1), ((23/25),1), ((205601/1000000),(344319/1000000)), ((772079/1000000),(21563/25000)), ((371533/1000000),(24583/50000))]

def cuts5 : List Cut := [⟨27,13,false,(123903/250000)⟩, ⟨28,5,true,(158877/200000)⟩, ⟨29,1,false,(3233/15625)⟩, ⟨29,3,true,(200329/250000)⟩, ⟨30,2,true,(52401/125000)⟩, ⟨33,13,false,(24583/50000)⟩, ⟨0,0,true,(51143/250000)⟩, ⟨1,0,false,(2737/6250)⟩, ⟨1,1,true,(136201/1000000)⟩, ⟨3,4,true,(136201/1000000)⟩, ⟨4,7,true,(270421/500000)⟩, ⟨6,11,true,(205601/1000000)⟩, ⟨8,2,false,(291623/500000)⟩, ⟨9,2,false,(288191/500000)⟩, ⟨9,12,true,(772079/1000000)⟩, ⟨10,6,true,(57571/200000)⟩]

theorem cuts5_checked : refineBox factors box4 cuts5 = some box5 := by
  decide +kernel

def box6 : Box := [((51143/250000),(2737/6250)), ((136201/1000000),(103207/500000)), ((13123/31250),(288191/500000)), ((803427/1000000),(874511/1000000)), ((136201/1000000),(409217/1000000)), ((200329/250000),(110731/125000)), ((57571/200000),(525711/1000000)), ((270421/500000),(19767/25000)), ((15107/25000),(875977/1000000)), ((937203/1000000),1), ((23/25),1), ((205601/1000000),(324323/1000000)), ((772079/1000000),(107621/125000)), ((15361/40000),(489257/1000000))]

def cuts6 : List Cut := [⟨11,3,false,(874511/1000000)⟩, ⟨11,4,false,(409217/1000000)⟩, ⟨11,8,true,(15107/25000)⟩, ⟨11,9,true,(937203/1000000)⟩, ⟨12,7,false,(19767/25000)⟩, ⟨14,8,false,(875977/1000000)⟩, ⟨16,12,false,(107621/125000)⟩, ⟨18,5,false,(110731/125000)⟩, ⟨21,6,false,(525711/1000000)⟩, ⟨21,11,false,(324323/1000000)⟩, ⟨21,13,true,(15361/40000)⟩, ⟨27,13,false,(489257/1000000)⟩, ⟨28,5,true,(200329/250000)⟩, ⟨29,1,false,(103207/500000)⟩, ⟨29,3,true,(803427/1000000)⟩, ⟨30,2,true,(13123/31250)⟩]

theorem cuts6_checked : refineBox factors box5 cuts6 = some box6 := by
  decide +kernel

def box7 : Box := [((52819/250000),(217649/500000)), ((27573/200000),(103207/500000)), ((53077/125000),(281253/500000)), ((803427/1000000),(874003/1000000)), ((27573/200000),(402871/1000000)), ((200329/250000),(110731/125000)), ((290887/1000000),(525711/1000000)), ((55599/100000),(789403/1000000)), ((610971/1000000),(875977/1000000)), ((117447/125000),1), ((23/25),1), ((106039/500000),(324323/1000000)), ((78363/100000),(107621/125000)), ((15361/40000),(485957/1000000))]

def cuts7 : List Cut := [⟨33,13,false,(485957/1000000)⟩, ⟨0,0,true,(52819/250000)⟩, ⟨1,0,false,(217649/500000)⟩, ⟨1,1,true,(27573/200000)⟩, ⟨3,4,true,(27573/200000)⟩, ⟨4,7,true,(55599/100000)⟩, ⟨6,2,true,(53077/125000)⟩, ⟨6,11,true,(106039/500000)⟩, ⟨9,2,false,(281253/500000)⟩, ⟨9,12,true,(78363/100000)⟩, ⟨10,6,true,(290887/1000000)⟩, ⟨11,3,false,(874003/1000000)⟩, ⟨11,4,false,(402871/1000000)⟩, ⟨11,8,true,(610971/1000000)⟩, ⟨11,9,true,(117447/125000)⟩, ⟨12,7,false,(789403/1000000)⟩]

theorem cuts7_checked : refineBox factors box6 cuts7 = some box7 := by
  decide +kernel

def box8 : Box := [((3422/15625),(6774/15625)), ((139621/1000000),(205953/1000000)), ((53077/125000),(281253/500000)), ((402489/500000),(874003/1000000)), ((139621/1000000),(402871/1000000)), ((803427/1000000),(177019/200000)), ((290887/1000000),(100893/200000)), ((141237/250000),(789403/1000000)), ((610971/1000000),(874729/1000000)), ((117447/125000),1), ((23/25),1), ((106039/500000),(314951/1000000)), ((78363/100000),(859501/1000000)), ((392977/1000000),(48317/100000))]

def cuts8 : List Cut := [⟨14,8,false,(874729/1000000)⟩, ⟨16,12,false,(859501/1000000)⟩, ⟨18,5,false,(177019/200000)⟩, ⟨21,6,false,(100893/200000)⟩, ⟨21,11,false,(314951/1000000)⟩, ⟨21,13,true,(392977/1000000)⟩, ⟨27,13,false,(9719/20000)⟩, ⟨28,5,true,(803427/1000000)⟩, ⟨29,1,false,(205953/1000000)⟩, ⟨29,3,true,(402489/500000)⟩, ⟨33,13,false,(48317/100000)⟩, ⟨0,0,true,(3422/15625)⟩, ⟨1,0,false,(6774/15625)⟩, ⟨1,1,true,(139621/1000000)⟩, ⟨3,4,true,(139621/1000000)⟩, ⟨4,7,true,(141237/250000)⟩]

theorem cuts8_checked : refineBox factors box7 cuts8 = some box8 := by
  decide +kernel

def box9 : Box := [((3422/15625),(6774/15625)), ((139621/1000000),(205953/1000000)), ((86981/200000),(551383/1000000)), ((402489/500000),(54593/62500)), ((139621/1000000),(19893/50000)), ((803427/1000000),(884037/1000000)), ((147403/500000),(242541/500000)), ((141237/250000),(394337/500000)), ((61649/100000),(217781/250000)), ((188293/200000),1), ((23/25),1), ((219917/1000000),(38613/125000)), ((397697/500000),(171541/200000)), ((392977/1000000),(48317/100000))]

def cuts9 : List Cut := [⟨6,2,true,(86981/200000)⟩, ⟨6,11,true,(219917/1000000)⟩, ⟨9,2,false,(551383/1000000)⟩, ⟨9,12,true,(397697/500000)⟩, ⟨10,6,true,(147403/500000)⟩, ⟨11,3,false,(54593/62500)⟩, ⟨11,4,false,(19893/50000)⟩, ⟨11,8,true,(61649/100000)⟩, ⟨11,9,true,(188293/200000)⟩, ⟨12,7,false,(394337/500000)⟩, ⟨14,8,false,(873191/1000000)⟩, ⟨15,8,false,(217781/250000)⟩, ⟨16,12,false,(171541/200000)⟩, ⟨18,5,false,(884037/1000000)⟩, ⟨21,6,false,(242541/500000)⟩, ⟨21,11,false,(38613/125000)⟩]

theorem cuts9_checked : refineBox factors box8 cuts9 = some box9 := by
  decide +kernel

def box10 : Box := [((112929/500000),(8629/20000)), ((70649/500000),(41097/200000)), ((221181/500000),(107621/200000)), ((806621/1000000),(54593/62500)), ((70649/500000),(37861/100000)), ((402489/500000),(884037/1000000)), ((931/3125),(242541/500000)), ((71849/125000),(394337/500000)), ((61649/100000),(217781/250000)), ((188293/200000),1), ((23/25),1), ((113391/500000),(38613/125000)), ((40307/50000),(171541/200000)), ((8061/20000),(481287/1000000))]

def cuts10 : List Cut := [⟨21,13,true,(8061/20000)⟩, ⟨28,5,true,(402489/500000)⟩, ⟨29,1,false,(41097/200000)⟩, ⟨29,3,true,(806621/1000000)⟩, ⟨33,13,false,(481287/1000000)⟩, ⟨0,0,true,(112929/500000)⟩, ⟨1,0,false,(8629/20000)⟩, ⟨1,1,true,(70649/500000)⟩, ⟨3,4,true,(70649/500000)⟩, ⟨4,7,true,(71849/125000)⟩, ⟨6,2,true,(221181/500000)⟩, ⟨6,11,true,(113391/500000)⟩, ⟨9,2,false,(107621/200000)⟩, ⟨9,12,true,(40307/50000)⟩, ⟨10,4,false,(37861/100000)⟩, ⟨10,6,true,(931/3125)⟩]

theorem cuts10_checked : refineBox factors box9 cuts10 = some box10 := by
  decide +kernel

def box11 : Box := [((23437/100000),(213797/500000)), ((70649/500000),(51163/250000)), ((221181/500000),(107621/200000)), ((202049/250000),(872573/1000000)), ((70649/500000),(37861/100000)), ((806621/1000000),(882023/1000000)), ((931/3125),(467059/1000000)), ((71849/125000),(393811/500000)), ((311109/500000),(17249/20000)), ((471973/500000),1), ((23/25),1), ((113391/500000),(303917/1000000)), ((40307/50000),(855991/1000000)), ((51511/125000),(479511/1000000))]

def cuts11 : List Cut := [⟨11,3,false,(872573/1000000)⟩, ⟨11,8,true,(311109/500000)⟩, ⟨11,9,true,(471973/500000)⟩, ⟨12,7,false,(393811/500000)⟩, ⟨15,8,false,(17249/20000)⟩, ⟨16,12,false,(855991/1000000)⟩, ⟨18,5,false,(882023/1000000)⟩, ⟨21,6,false,(467059/1000000)⟩, ⟨21,11,false,(303917/1000000)⟩, ⟨21,13,true,(51511/125000)⟩, ⟨28,5,true,(806621/1000000)⟩, ⟨29,1,false,(51163/250000)⟩, ⟨29,3,true,(202049/250000)⟩, ⟨33,13,false,(479511/1000000)⟩, ⟨0,0,true,(23437/100000)⟩, ⟨1,0,false,(213797/500000)⟩]

theorem cuts11_checked : refineBox factors box10 cuts11 = some box11 := by
  decide +kernel

def box12 : Box := [((23437/100000),(213797/500000)), ((28719/200000),(51163/250000)), ((449599/1000000),(525157/1000000)), ((202049/250000),(217657/250000)), ((28719/200000),(353691/1000000)), ((806621/1000000),(882023/1000000)), ((301583/1000000),(467059/1000000)), ((293657/500000),(785587/1000000)), ((39279/62500),(854257/1000000)), ((189519/200000),1), ((939931/1000000),1), ((47147/200000),(303917/1000000)), ((204029/250000),(855991/1000000)), ((51511/125000),(237651/500000))]

def cuts12 : List Cut := [⟨1,1,true,(28719/200000)⟩, ⟨3,4,true,(28719/200000)⟩, ⟨4,7,true,(293657/500000)⟩, ⟨6,2,true,(449599/1000000)⟩, ⟨6,11,true,(47147/200000)⟩, ⟨9,2,false,(525157/1000000)⟩, ⟨9,12,true,(204029/250000)⟩, ⟨9,13,false,(237651/500000)⟩, ⟨10,4,false,(353691/1000000)⟩, ⟨10,6,true,(301583/1000000)⟩, ⟨11,3,false,(217657/250000)⟩, ⟨11,8,true,(39279/62500)⟩, ⟨11,9,true,(189519/200000)⟩, ⟨12,7,false,(785587/1000000)⟩, ⟨15,8,false,(854257/1000000)⟩, ⟨16,10,true,(939931/1000000)⟩]

theorem cuts12_checked : refineBox factors box11 cuts12 = some box12 := by
  decide +kernel

def box13 : Box := [((121867/500000),(84263/200000)), ((36557/250000),(1623/8000)), ((467729/1000000),(525157/1000000)), ((202591/250000),(217657/250000)), ((36557/250000),(353691/1000000)), ((202049/250000),(35189/40000)), ((301583/1000000),(106229/250000)), ((9392/15625),(785587/1000000)), ((39279/62500),(854257/1000000)), ((189519/200000),1), ((939931/1000000),1), ((61357/250000),(72317/250000)), ((204029/250000),(853519/1000000)), ((53627/125000),(59329/125000))]

def cuts13 : List Cut := [⟨16,12,false,(853519/1000000)⟩, ⟨18,5,false,(35189/40000)⟩, ⟨21,6,false,(106229/250000)⟩, ⟨21,11,false,(72317/250000)⟩, ⟨21,13,true,(53627/125000)⟩, ⟨28,5,true,(202049/250000)⟩, ⟨29,1,false,(1623/8000)⟩, ⟨29,3,true,(202591/250000)⟩, ⟨33,13,false,(59329/125000)⟩, ⟨0,0,true,(121867/500000)⟩, ⟨1,0,false,(84263/200000)⟩, ⟨1,1,true,(36557/250000)⟩, ⟨3,4,true,(36557/250000)⟩, ⟨4,7,true,(9392/15625)⟩, ⟨6,2,true,(467729/1000000)⟩, ⟨6,11,true,(61357/250000)⟩]

theorem cuts13_checked : refineBox factors box12 cuts13 = some box13 := by
  decide +kernel

def box14 : Box := [((121867/500000),(84263/200000)), ((36557/250000),(1623/8000)), ((467729/1000000),(31289/62500)), ((832973/1000000),(17373/20000)), ((36557/250000),(294849/1000000)), ((202049/250000),(871677/1000000)), ((308161/1000000),(321789/1000000)), ((9392/15625),(153839/200000)), ((43939/62500),(209311/250000)), ((970413/1000000),1), ((489463/500000),1), ((61357/250000),(72317/250000)), ((836833/1000000),(106347/125000)), ((53627/125000),(456309/1000000))]

def cuts14 : List Cut := [⟨9,2,false,(31289/62500)⟩, ⟨9,3,true,(832973/1000000)⟩, ⟨9,12,true,(836833/1000000)⟩, ⟨9,13,false,(456309/1000000)⟩, ⟨10,4,false,(294849/1000000)⟩, ⟨10,6,true,(308161/1000000)⟩, ⟨11,3,false,(17373/20000)⟩, ⟨11,8,true,(43939/62500)⟩, ⟨11,9,true,(970413/1000000)⟩, ⟨12,7,false,(783313/1000000)⟩, ⟨15,8,false,(209311/250000)⟩, ⟨16,10,true,(489463/500000)⟩, ⟨16,12,false,(106347/125000)⟩, ⟨17,7,false,(153839/200000)⟩, ⟨18,5,false,(871677/1000000)⟩, ⟨21,6,false,(321789/1000000)⟩]

theorem cuts14_checked : refineBox factors box13 cuts14 = some box14 := by
  decide +kernel

def box15 : Box := [((26463/100000),(390873/1000000)), ((383/2500),(10053/50000)), ((467729/1000000),(497661/1000000)), ((844017/1000000),(17373/20000)), ((383/2500),(294849/1000000)), ((210777/250000),(871677/1000000)), ((308161/1000000),(321789/1000000)), ((9392/15625),(311757/500000)), ((43939/62500),(209311/250000)), ((970413/1000000),1), ((489463/500000),(124847/125000)), ((61357/250000),(10029/40000)), ((168539/200000),(106347/125000)), ((56503/125000),(456309/1000000))]

def cuts15 : List Cut := [⟨21,7,false,(311757/500000)⟩, ⟨21,10,false,(124847/125000)⟩, ⟨21,11,false,(10029/40000)⟩, ⟨21,12,true,(168539/200000)⟩, ⟨21,13,true,(56503/125000)⟩, ⟨23,3,true,(210449/250000)⟩, ⟨25,3,true,(210777/250000)⟩, ⟨26,2,false,(497661/1000000)⟩, ⟨28,5,true,(210777/250000)⟩, ⟨29,1,false,(10053/50000)⟩, ⟨33,3,true,(844017/1000000)⟩, ⟨0,0,true,(26463/100000)⟩, ⟨1,0,false,(409129/1000000)⟩, ⟨1,1,true,(383/2500)⟩, ⟨2,0,false,(390873/1000000)⟩, ⟨3,4,true,(383/2500)⟩]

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
  exact factor4.false_of_corners (by decide +kernel) box15.lower box15.upper z
    (fun i _ => hbox i) (factor4_nonneg p hs)
    (by decide +kernel)

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rpmm
