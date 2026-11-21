module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! The fixed sign and coordinate row `rmmpmp` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmmpmp

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

def assumptions : List SFact := [Bracket.fact (6,8,9) false, Bracket.fact (0,6,7) false, Bracket.fact (0,8,9) true, Bracket.fact (3,5,6) false, Bracket.fact (5,6,8) true]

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
    (⟨8,0,5,6,9⟩, Bracket.fact (8,5,9) true),
    (⟨8,0,5,7,9⟩, Bracket.fact (8,7,9) true)]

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

def factor4 : Polynomial := [(1,[10]), (1,[0, 4]), (-1,[4, 11]), (-1,[0, 10]), ((-347/500),[])]

def factor5 : Polynomial := [(1,[0, 6]), (-1,[6, 9]), (-1,[0, 8]), (1,[7, 8]), ((-93/1000),[])]

def factor6 : Polynomial := [(1,[0, 6]), (-1,[6, 11]), (-1,[0, 10]), (1,[7, 10]), ((-279/1000),[])]

def factor7 : Polynomial := [(-1,[0, 10]), (1,[10, 13]), (1,[0, 12]), (-1,[11, 12]), ((-93/1000),[])]

def factor8 : Polynomial := [(-1,[1, 11]), (1,[2, 11]), ((-93/1000),[])]

def factor9 : Polynomial := [(-1,[1]), (1,[6]), (1,[1, 7]), (-1,[4, 7]), ((-93/1000),[])]

def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (-1,[2, 3]), (1,[3, 10]), ((-279/1000),[])]

def factor11 : Polynomial := [(-1,[13]), (1,[2, 13]), (-1,[2, 3]), (1,[3, 12]), ((-93/1000),[])]

def factor12 : Polynomial := [(-1,[2]), (1,[6]), (1,[2, 7]), (-1,[4, 7]), ((-93/1000),[])]

def factor13 : Polynomial := [(-1,[2]), (1,[10]), (1,[2, 11]), (-1,[4, 11]), ((-347/500),[])]

def factor14 : Polynomial := [(-1,[2, 13]), (1,[10, 13]), (1,[2, 11]), (-1,[11, 12]), ((-93/1000),[])]

def factor15 : Polynomial := [(-1,[5]), (-1,[3, 4]), (1,[4, 5]), ((907/1000),[])]

def factor16 : Polynomial := [(-1,[6]), (-1,[7]), (-1,[3, 4]), (1,[4, 7]), (1,[3, 6]), ((907/1000),[])]

def factor17 : Polynomial := [(1,[8]), (1,[9]), (1,[3, 4]), (-1,[4, 9]), (-1,[3, 8]), ((-1093/1000),[])]

def factor18 : Polynomial := [(1,[5]), (-1,[7]), (1,[3, 6]), (-1,[5, 6]), ((-93/1000),[])]

def factor19 : Polynomial := [(1,[7]), (-1,[11]), (-1,[3, 6]), (1,[6, 11]), (1,[3, 10]), (-1,[7, 10]), ((-93/1000),[])]

def factor20 : Polynomial := [(1,[7]), (-1,[13]), (-1,[3, 6]), (1,[6, 13]), (1,[3, 12]), (-1,[7, 12]), ((-93/1000),[])]

def factor21 : Polynomial := [(1,[9]), (-1,[11]), (-1,[3, 8]), (1,[8, 11]), (1,[3, 10]), (-1,[9, 10]), ((-93/1000),[])]

def factor22 : Polynomial := [(-1,[11]), (1,[13]), (1,[3, 10]), (-1,[10, 13]), (-1,[3, 12]), (1,[11, 12]), ((-93/1000),[])]

def factor23 : Polynomial := [(1,[8]), (-1,[4, 9]), (1,[4, 5]), (-1,[5, 8]), ((-93/1000),[])]

def factor24 : Polynomial := [(-1,[6]), (1,[10]), (-1,[4, 11]), (1,[6, 11]), (1,[4, 7]), (-1,[7, 10]), ((-93/1000),[])]

def factor25 : Polynomial := [(1,[10]), (-1,[12]), (1,[4, 13]), (-1,[10, 13]), (-1,[4, 11]), (1,[11, 12]), ((-93/1000),[])]

def factor26 : Polynomial := [(1,[6, 13]), (1,[7, 8]), (-1,[8, 13]), (-1,[7, 12]), (-1,[6, 9]), (1,[9, 12]), ((-93/1000),[])]

def factor27 : Polynomial := [(1,[6, 13]), (1,[7, 10]), (-1,[10, 13]), (-1,[7, 12]), (-1,[6, 11]), (1,[11, 12]), ((-93/1000),[])]

def factor28 : Polynomial := [(1,[8]), ((-449/1000),[]), (1,[4, 5]), (-1,[4, 9]), (-1,[0, 8])]

def factor29 : Polynomial := [(1,[10]), ((-93/125),[]), (1,[4, 5]), (-1,[4, 11]), (-1,[0, 10])]

def factor30 : Polynomial := [(-1,[11]), ((-449/1000),[]), (1,[2, 11]), (-1,[1, 3]), (1,[3, 10])]

def factor31 : Polynomial := [(-11,[1, 13]), (11,[2, 13]), (3,[1, 3]), (-3,[2, 3]), (3,[1, 11]), (-3,[2, 11])]

def factor32 : Polynomial := [(3,[11]), (-11,[13]), (11,[2, 13]), (-8,[2, 3]), (11,[3, 12]), (-3,[2, 11]), (-3,[3, 10])]

def factor33 : Polynomial := [(-8,[11]), (11,[13]), (8,[3, 10]), (-11,[10, 13]), (-11,[3, 12]), (11,[11, 12]), (-3,[2, 11]), (3,[2, 3])]

def factor34 : Polynomial := [(1,[5]), (-1,[3])]

def factor35 : Polynomial := [(1,[4]), (-1,[1])]

def factor36 : Polynomial := [(1,[3]), (-1,[3, 1]), ((-347/500),[])]

def factor37 : Polynomial := [(1,[5, 2]), ((-93/250),[])]

def factor38 : Polynomial := [(11,[12]), (-5,[2]), (-3,[10]), (-3,[])]

def factor39 : Polynomial := [(11,[13]), (-3,[3]), (-3,[11])]

def factor40 : Polynomial := [(-11,[13]), (5,[3]), (3,[11])]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]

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
  have hb := p.two_cost 0 8 5 6 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 9) hs (by decide +kernel))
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
  have hb := p.one_cost 0 8 6 9 (by decide) (triangleTests_sound (a := 0) (b := 8) (c := 6) (x := 9) hs (by decide +kernel))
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
  have hb := p.signed_clearance 2 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (2,5,6)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.two_cost 3 8 5 6 9 (by decide) (triangleTests_sound (a := 3) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 8) (c := 5) (x := 9) hs (by decide +kernel))
  norm_num [factor13,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor14_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor14.eval z := by
  have hb := p.signed_clearance 3 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor14,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor15_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor15.eval z := by
  have hb := p.signed_clearance 4 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,5,1)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor15,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor16_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor16.eval z := by
  have hb := p.signed_clearance 4 5 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,5,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor16,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor17_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor17.eval z := by
  have hb := p.signed_clearance 4 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor17,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor18_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor18.eval z := by
  have hb := p.signed_clearance 4 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,1,6)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor18,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor19_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor19.eval z := by
  have hb := p.signed_clearance 4 6 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor19,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor20_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor20.eval z := by
  have hb := p.signed_clearance 4 6 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor20,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor21_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor21.eval z := by
  have hb := p.signed_clearance 4 7 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor21,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor22_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor22.eval z := by
  have hb := p.signed_clearance 4 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor22,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor23_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor23.eval z := by
  have hb := p.signed_clearance 5 1 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor23,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor24_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor24.eval z := by
  have hb := p.signed_clearance 5 6 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,6,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor24,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor25_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor25.eval z := by
  have hb := p.signed_clearance 5 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (5,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor25,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor26_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor26.eval z := by
  have hb := p.signed_clearance 6 7 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (6,7,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor26,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor27_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor27.eval z := by
  have hb := p.signed_clearance 6 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor27,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor28_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor28.eval z := by
  have hb := p.one_quad_cost 0 7 5 1 6 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,7,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (7,5,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩
  norm_num [factor28,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor29_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor29.eval z := by
  have hb := p.two_quad_cost 0 8 5 1 6 9 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,8,5)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,5,1)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,0)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,8)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (0,8,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,5,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,6)) from Bracket.read_sound hs (by decide +kernel))⟩ ⟨(show OrientHolds true (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,5,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (5,1,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (1,0,9)) from Bracket.read_sound hs (by decide +kernel))⟩
  norm_num [factor29,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor30_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor30.eval z := by
  have hb := p.one_quad_cost 2 3 8 4 9 (by decide) ⟨(show OrientHolds true (Bracket.eval W (2,3,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,8,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,4,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (4,2,9)) from Bracket.read_sound hs (by decide +kernel))⟩
  norm_num [factor30,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor31_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor31.eval z := by
  have hb := (p.barycentric_line (V 2) (V 3)).1
  change min (3*sarea (V 2) (V 3) (V 3)) (5*sarea (V 2) (V 3) (V 3)) + min (3*sarea (V 2) (V 3) (V 4)) (5*sarea (V 2) (V 3) (V 4)) + min (3*sarea (V 2) (V 3) (V 8)) (5*sarea (V 2) (V 3) (V 8)) ≤ 11*sarea (V 2) (V 3) (V 9) at hb
  have hcE : 3*Bracket.eval W (2,3,4) ≤ 5*Bracket.eval W (2,3,4) := by
    have hd : 0 < Bracket.eval W (2,3,4) := (show OrientHolds true (Bracket.eval W (2,3,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 3*sarea (V 2) (V 3) (V 4) ≤ 5*sarea (V 2) (V 3) (V 4) at hcE
  have hcR : 3*Bracket.eval W (2,3,8) ≤ 5*Bracket.eval W (2,3,8) := by
    have hd : 0 < Bracket.eval W (2,3,8) := (show OrientHolds true (Bracket.eval W (2,3,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 3*sarea (V 2) (V 3) (V 8) ≤ 5*sarea (V 2) (V 3) (V 8) at hcR
  simp only [sarea_self₂₃, mul_zero, min_self, min_eq_left hcE, min_eq_left hcR] at hb
  norm_num [factor31,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor32_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor32.eval z := by
  have hb := (p.barycentric_line (V 3) (V 4)).2
  change 11*sarea (V 3) (V 4) (V 9) ≤ max (3*sarea (V 3) (V 4) (V 3)) (5*sarea (V 3) (V 4) (V 3)) + max (3*sarea (V 3) (V 4) (V 4)) (5*sarea (V 3) (V 4) (V 4)) + max (3*sarea (V 3) (V 4) (V 8)) (5*sarea (V 3) (V 4) (V 8)) at hb
  have hcR : 5*Bracket.eval W (3,4,8) ≤ 3*Bracket.eval W (3,4,8) := by
    have hd : Bracket.eval W (3,4,8) < 0 := (show OrientHolds false (Bracket.eval W (3,4,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 3) (V 4) (V 8) ≤ 3*sarea (V 3) (V 4) (V 8) at hcR
  simp only [sarea_self₁₃, sarea_self₂₃, mul_zero, max_self, max_eq_left hcR] at hb
  norm_num [factor32,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor33_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor33.eval z := by
  have hb := (p.barycentric_line (V 4) (V 8)).2
  change 11*sarea (V 4) (V 8) (V 9) ≤ max (3*sarea (V 4) (V 8) (V 3)) (5*sarea (V 4) (V 8) (V 3)) + max (3*sarea (V 4) (V 8) (V 4)) (5*sarea (V 4) (V 8) (V 4)) + max (3*sarea (V 4) (V 8) (V 8)) (5*sarea (V 4) (V 8) (V 8)) at hb
  have hcC : 5*Bracket.eval W (4,8,3) ≤ 3*Bracket.eval W (4,8,3) := by
    have hd : Bracket.eval W (4,8,3) < 0 := (show OrientHolds false (Bracket.eval W (4,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 4) (V 8) (V 3) ≤ 3*sarea (V 4) (V 8) (V 3) at hcC
  simp only [sarea_self₁₃, sarea_self₂₃, mul_zero, max_self, max_eq_left hcC] at hb
  norm_num [factor33,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor34_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor34.eval z := by
  have hb := p.anchors.2.2.2.2.2.2.2.1
  norm_num [factor34,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor35_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor35.eval z := by
  have hb := p.anchors.2.2.2.2.2.2.2.2.1
  norm_num [factor35,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor36_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor36.eval z := by
  have hb := p.side_support
  norm_num [factor36,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor37_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor37.eval z := by
  have hb := p.lower_diagonal_area
  norm_num [factor37,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor38_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor38.eval z := by
  have hb := p.inner_coordinates.1
  norm_num [factor38,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor39_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor39.eval z := by
  have hb := p.inner_coordinates.2.2.1
  norm_num [factor39,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor40_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor40.eval z := by
  have hb := p.inner_coordinates.2.2.2
  norm_num [factor40,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factors_nonneg (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) derived) :
    ∀ F ∈ factors, 0 ≤ F.eval z := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg p hs, factor1_nonneg p hs, factor2_nonneg p hs, factor3_nonneg p hs, factor4_nonneg p hs, factor5_nonneg p hs, factor6_nonneg p hs, factor7_nonneg p hs, factor8_nonneg p hs, factor9_nonneg p hs, factor10_nonneg p hs, factor11_nonneg p hs, factor12_nonneg p hs, factor13_nonneg p hs, factor14_nonneg p hs, factor15_nonneg p hs, factor16_nonneg p hs, factor17_nonneg p hs, factor18_nonneg p hs, factor19_nonneg p hs, factor20_nonneg p hs, factor21_nonneg p hs, factor22_nonneg p hs, factor23_nonneg p hs, factor24_nonneg p hs, factor25_nonneg p hs, factor26_nonneg p hs, factor27_nonneg p hs, factor28_nonneg p hs, factor29_nonneg p hs, factor30_nonneg p hs, factor31_nonneg p hs, factor32_nonneg p hs, factor33_nonneg p hs, factor34_nonneg p, factor35_nonneg p, factor36_nonneg p, factor37_nonneg p, factor38_nonneg p, factor39_nonneg p, factor40_nonneg p,List.forall_mem_nil _⟩

def box0 : Box := [((30/163),(480017/1000000)), ((113977/1000000),(203/897)), ((93/250),(464853/1000000)), ((6940/8963),(897/1000)), ((113977/1000000),(226219/1000000)), ((6940/8963),1), ((230973/1000000),(907/1000)), ((463049/1000000),(907/1000)), ((10433441/20230000),1), ((7870/8963),1), ((14831/15625),1), ((255791/1000000),(71079/157000)), ((381/550),(9827/11000)), ((69681/250000),(458691/863500))]

def cuts0 : List Cut := [⟨1,1,true,(113977/1000000)⟩, ⟨2,7,true,(344323/1000000)⟩, ⟨3,4,true,(113977/1000000)⟩, ⟨4,0,false,(480017/1000000)⟩, ⟨5,7,true,(7123/20000)⟩, ⟨6,7,true,(463049/1000000)⟩, ⟨7,13,true,(277049/1000000)⟩, ⟨8,11,true,(18787/100000)⟩, ⟨9,6,true,(206977/1000000)⟩, ⟨10,2,false,(606561/1000000)⟩, ⟨12,6,true,(230973/1000000)⟩, ⟨13,2,false,(464853/1000000)⟩, ⟨13,4,false,(226219/1000000)⟩, ⟨13,10,true,(14831/15625)⟩, ⟨13,11,true,(255791/1000000)⟩, ⟨14,13,true,(69681/250000)⟩]

theorem cuts0_checked : refineBox factors initialBox cuts0 = some box0 := by
  decide +kernel

def box1 : Box := [((30/163),(80203/200000)), ((113977/1000000),(203/897)), ((93/250),(464853/1000000)), ((6940/8963),(895037/1000000)), ((113977/1000000),(226219/1000000)), ((6940/8963),(35873/40000)), ((230973/1000000),(183021/250000)), ((463049/1000000),(420537/500000)), ((545407/1000000),(43143/50000)), ((879257/1000000),1), ((14831/15625),1), ((255791/1000000),(71079/157000)), ((381/550),(854517/1000000)), ((70233/250000),(458691/863500))]

def cuts1 : List Cut := [⟨15,5,false,(472899/500000)⟩, ⟨16,7,false,(220359/250000)⟩, ⟨17,3,false,(895037/1000000)⟩, ⟨17,8,true,(263009/500000)⟩, ⟨17,9,true,(879257/1000000)⟩, ⟨18,7,false,(420537/500000)⟩, ⟨19,6,false,(854517/1000000)⟩, ⟨20,6,false,(53359/62500)⟩, ⟨21,8,false,(43143/50000)⟩, ⟨22,12,false,(854517/1000000)⟩, ⟨23,5,false,(35873/40000)⟩, ⟨24,6,false,(815479/1000000)⟩, ⟨26,6,false,(183021/250000)⟩, ⟨28,8,true,(545407/1000000)⟩, ⟨29,0,false,(80203/200000)⟩, ⟨31,13,true,(70233/250000)⟩]

theorem cuts1_checked : refineBox factors box0 cuts1 = some box1 := by
  decide +kernel

def box2 : Box := [((5301/20000),(320679/1000000)), ((36801/250000),(112307/500000)), ((103699/250000),(464853/1000000)), ((31331/40000),(895037/1000000)), ((36801/250000),(226219/1000000)), ((200063/250000),(35873/40000)), ((230973/1000000),(131561/200000)), ((537243/1000000),(420537/500000)), ((545407/1000000),(43143/50000)), ((879257/1000000),1), ((14831/15625),1), ((255791/1000000),(71079/157000)), ((720139/1000000),(854051/1000000)), ((283381/1000000),(132577/250000))]

def cuts2 : List Cut := [⟨33,12,false,(854051/1000000)⟩, ⟨35,1,false,(226219/1000000)⟩, ⟨36,1,false,(112307/500000)⟩, ⟨36,3,true,(31331/40000)⟩, ⟨37,2,true,(103699/250000)⟩, ⟨37,5,true,(200063/250000)⟩, ⟨38,12,true,(720139/1000000)⟩, ⟨39,13,true,(283381/1000000)⟩, ⟨40,13,false,(132577/250000)⟩, ⟨0,0,true,(5301/20000)⟩, ⟨1,1,true,(36801/250000)⟩, ⟨2,7,true,(95549/200000)⟩, ⟨3,4,true,(36801/250000)⟩, ⟨4,0,false,(320679/1000000)⟩, ⟨5,6,false,(131561/200000)⟩, ⟨5,7,true,(537243/1000000)⟩]

theorem cuts2_checked : refineBox factors box1 cuts2 = some box2 := by
  decide +kernel

def box3 : Box := [((5301/20000),(320679/1000000)), ((36801/250000),(112307/500000)), ((103699/250000),(210091/500000)), ((31331/40000),(17401/20000)), ((36801/250000),(77347/500000)), ((200063/250000),(35873/40000)), ((282731/1000000),(131561/200000)), ((537959/1000000),(420537/500000)), ((576319/1000000),(43143/50000)), ((46359/50000),1), ((996867/1000000),1), ((203287/500000),(418281/1000000)), ((186909/250000),(854051/1000000)), ((390009/1000000),(256449/500000))]

def cuts3 : List Cut := [⟨6,7,true,(537959/1000000)⟩, ⟨7,13,true,(175071/500000)⟩, ⟨8,11,true,(11711/40000)⟩, ⟨9,6,true,(60051/250000)⟩, ⟨10,11,false,(418281/1000000)⟩, ⟨11,12,true,(186909/250000)⟩, ⟨11,13,false,(256449/500000)⟩, ⟨12,6,true,(282731/1000000)⟩, ⟨13,2,false,(210091/500000)⟩, ⟨13,4,false,(77347/500000)⟩, ⟨13,10,true,(996867/1000000)⟩, ⟨13,11,true,(203287/500000)⟩, ⟨14,13,true,(390009/1000000)⟩, ⟨17,3,false,(17401/20000)⟩, ⟨17,8,true,(576319/1000000)⟩, ⟨17,9,true,(46359/50000)⟩]

theorem cuts3_checked : refineBox factors box2 cuts3 = some box3 := by
  decide +kernel

def box4 : Box := [((5301/20000),(320679/1000000)), ((36801/250000),(77347/500000)), ((103699/250000),(210091/500000)), ((813793/1000000),(17401/20000)), ((36801/250000),(77347/500000)), ((401467/500000),(437/500)), ((282731/1000000),(647467/1000000)), ((706441/1000000),(159251/200000)), ((621577/1000000),(800221/1000000)), ((46359/50000),1), ((996867/1000000),1), ((203287/500000),(418281/1000000)), ((759137/1000000),(799343/1000000)), ((390009/1000000),(425053/1000000))]

def cuts4 : List Cut := [⟨18,7,false,(159251/200000)⟩, ⟨21,8,false,(800221/1000000)⟩, ⟨22,12,false,(799343/1000000)⟩, ⟨23,5,false,(437/500)⟩, ⟨25,13,false,(481933/1000000)⟩, ⟨26,6,false,(647467/1000000)⟩, ⟨27,7,true,(706441/1000000)⟩, ⟨27,13,false,(425053/1000000)⟩, ⟨28,8,true,(621577/1000000)⟩, ⟨30,1,false,(212989/1000000)⟩, ⟨30,3,true,(401467/500000)⟩, ⟨32,12,true,(759137/1000000)⟩, ⟨34,5,true,(401467/500000)⟩, ⟨35,1,false,(77347/500000)⟩, ⟨36,3,true,(813793/1000000)⟩]

theorem cuts4_checked : refineBox factors box3 cuts4 = some box4 := by
  decide +kernel

theorem refined (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) : box4.Holds z := by
  have hf := factors_nonneg p hs
  have hbase := p.initialBox_holds
  have hbox0 := refineBox_sound hbase hf cuts0_checked
  have hbox1 := refineBox_sound hbox0 hf cuts1_checked
  have hbox2 := refineBox_sound hbox1 hf cuts2_checked
  have hbox3 := refineBox_sound hbox2 hf cuts3_checked
  have hbox4 := refineBox_sound hbox3 hf cuts4_checked
  exact hbox4

/-- The last printed coordinate constraint is negative at all endpoints. -/
theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hbox := refined p hs
  exact factor37.false_of_corners (by decide +kernel) box4.lower box4.upper z
    (fun i _ => hbox i) (factor37_nonneg p)
    (by decide +kernel)

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmmpmp
