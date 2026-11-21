module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! The fixed sign and coordinate row `rmmpp` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmmpp

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

def assumptions : List SFact := [Bracket.fact (6,8,9) false, Bracket.fact (0,6,7) false, Bracket.fact (0,8,9) true, Bracket.fact (3,5,6) true]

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

def factor4 : Polynomial := [(-1,[0, 6]), (1,[5, 6]), ((-93/1000),[])]

def factor5 : Polynomial := [(1,[0, 6]), (-1,[6, 9]), (-1,[0, 8]), (1,[7, 8]), ((-93/1000),[])]

def factor6 : Polynomial := [(1,[0, 6]), (-1,[6, 11]), (-1,[0, 10]), (1,[7, 10]), ((-279/1000),[])]

def factor7 : Polynomial := [(-1,[0, 10]), (1,[10, 13]), (1,[0, 12]), (-1,[11, 12]), ((-93/1000),[])]

def factor8 : Polynomial := [(-1,[1, 11]), (1,[2, 11]), ((-93/1000),[])]

def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (-1,[2, 3]), (1,[3, 10]), ((-279/1000),[])]

def factor10 : Polynomial := [(-1,[13]), (1,[2, 13]), (-1,[2, 3]), (1,[3, 12]), ((-93/1000),[])]

def factor11 : Polynomial := [(1,[2]), (-1,[2, 5]), (1,[4, 5]), ((-279/1000),[])]

def factor12 : Polynomial := [(1,[2]), (-1,[6]), (-1,[2, 7]), (1,[4, 7]), ((-93/1000),[])]

def factor13 : Polynomial := [(1,[8]), (1,[9]), (1,[3, 4]), (-1,[4, 9]), (-1,[3, 8]), ((-1093/1000),[])]

def factor14 : Polynomial := [(1,[5]), (-1,[7]), (1,[3, 6]), (-1,[5, 6]), ((-93/1000),[])]

def factor15 : Polynomial := [(1,[9]), (-1,[11]), (-1,[3, 8]), (1,[8, 11]), (1,[3, 10]), (-1,[9, 10]), ((-93/1000),[])]

def factor16 : Polynomial := [(-1,[11]), (1,[13]), (1,[3, 10]), (-1,[10, 13]), (-1,[3, 12]), (1,[11, 12]), ((-93/1000),[])]

def factor17 : Polynomial := [(1,[6]), (-1,[4, 7]), (1,[4, 5]), (-1,[5, 6]), ((-93/1000),[])]

def factor18 : Polynomial := [(1,[8]), (-1,[4, 9]), (1,[4, 5]), (-1,[5, 8]), ((-93/1000),[])]

def factor19 : Polynomial := [(-1,[6]), (1,[8]), (-1,[4, 9]), (1,[6, 9]), (1,[4, 7]), (-1,[7, 8]), ((-93/1000),[])]

def factor20 : Polynomial := [(-1,[5, 6]), (1,[6, 9]), (1,[5, 8]), (-1,[7, 8]), ((-93/1000),[])]

def factor21 : Polynomial := [(1,[6, 13]), (1,[7, 10]), (-1,[10, 13]), (-1,[7, 12]), (-1,[6, 11]), (1,[11, 12]), ((-93/1000),[])]

def factor22 : Polynomial := [(1,[8]), ((-449/1000),[]), (1,[4, 5]), (-1,[4, 9]), (-1,[0, 8])]

def factor23 : Polynomial := [(3,[11]), (-11,[13]), (11,[2, 13]), (-8,[2, 3]), (11,[3, 12]), (-3,[2, 11]), (-3,[3, 10])]

def factor24 : Polynomial := [(-3,[9]), (11,[2, 13]), (-11,[8, 13]), (-5,[2, 9]), (11,[9, 12]), (-3,[2, 3]), (3,[3, 8]), (-3,[2, 11]), (3,[8, 11]), (-3,[9, 10])]

def factor25 : Polynomial := [(6,[11]), (-11,[13]), (-6,[3, 10]), (11,[10, 13]), (11,[3, 12]), (-11,[11, 12]), (5,[2, 11]), (-5,[2, 3])]

def factor26 : Polynomial := [(1,[5]), (-1,[3])]

def factor27 : Polynomial := [(1,[3]), (-1,[3, 1]), ((-347/500),[])]

def factor28 : Polynomial := [(1,[5, 2]), ((-93/250),[])]

def factor29 : Polynomial := [((907/1000),[]), (-1,[3]), (-1,[4]), (1,[3, 4])]

def factor30 : Polynomial := [(11,[12]), (-5,[2]), (-3,[10]), (-3,[])]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]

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
  have hb := p.signed_clearance 4 5 7 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,5,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor13,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor14_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor14.eval z := by
  have hb := p.signed_clearance 4 1 6 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,1,6)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.signed_clearance 6 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := (p.barycentric_line (V 3) (V 7)).2
  change 11*sarea (V 3) (V 7) (V 9) ≤ max (3*sarea (V 3) (V 7) (V 3)) (5*sarea (V 3) (V 7) (V 3)) + max (3*sarea (V 3) (V 7) (V 4)) (5*sarea (V 3) (V 7) (V 4)) + max (3*sarea (V 3) (V 7) (V 8)) (5*sarea (V 3) (V 7) (V 8)) at hb
  have hcE : 5*Bracket.eval W (3,7,4) ≤ 3*Bracket.eval W (3,7,4) := by
    have hd : Bracket.eval W (3,7,4) < 0 := (show OrientHolds false (Bracket.eval W (3,7,4)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 3) (V 7) (V 4) ≤ 3*sarea (V 3) (V 7) (V 4) at hcE
  have hcR : 5*Bracket.eval W (3,7,8) ≤ 3*Bracket.eval W (3,7,8) := by
    have hd : Bracket.eval W (3,7,8) < 0 := (show OrientHolds false (Bracket.eval W (3,7,8)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 3) (V 7) (V 8) ≤ 3*sarea (V 3) (V 7) (V 8) at hcR
  simp only [sarea_self₁₃, sarea_self₂₃, mul_zero, min_self, max_self, max_eq_left hcE, max_eq_left hcR] at hb
  norm_num [factor24,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor25_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor25.eval z := by
  have hb := (p.barycentric_line (V 4) (V 8)).1
  change min (3*sarea (V 4) (V 8) (V 3)) (5*sarea (V 4) (V 8) (V 3)) + min (3*sarea (V 4) (V 8) (V 4)) (5*sarea (V 4) (V 8) (V 4)) + min (3*sarea (V 4) (V 8) (V 8)) (5*sarea (V 4) (V 8) (V 8)) ≤ 11*sarea (V 4) (V 8) (V 9) at hb
  have hcC : 5*Bracket.eval W (4,8,3) ≤ 3*Bracket.eval W (4,8,3) := by
    have hd : Bracket.eval W (4,8,3) < 0 := (show OrientHolds false (Bracket.eval W (4,8,3)) from Bracket.read_sound hs (by decide +kernel))
    linarith only [hd]
  change 5*sarea (V 4) (V 8) (V 3) ≤ 3*sarea (V 4) (V 8) (V 3) at hcC
  simp only [sarea_self₁₃, sarea_self₂₃, mul_zero, min_self, max_self, min_eq_right hcC] at hb
  norm_num [factor25,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor26_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor26.eval z := by
  have hb := p.anchors.2.2.2.2.2.2.2.1
  norm_num [factor26,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor27_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor27.eval z := by
  have hb := p.side_support
  norm_num [factor27,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor28_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor28.eval z := by
  have hb := p.lower_diagonal_area
  norm_num [factor28,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor29_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor29.eval z := by
  have hb := p.top_budget
  norm_num [factor29,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor30_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor30.eval z := by
  have hb := p.inner_coordinates.1
  norm_num [factor30,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factors_nonneg (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) derived) :
    ∀ F ∈ factors, 0 ≤ F.eval z := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg p hs, factor1_nonneg p hs, factor2_nonneg p hs, factor3_nonneg p hs, factor4_nonneg p hs, factor5_nonneg p hs, factor6_nonneg p hs, factor7_nonneg p hs, factor8_nonneg p hs, factor9_nonneg p hs, factor10_nonneg p hs, factor11_nonneg p hs, factor12_nonneg p hs, factor13_nonneg p hs, factor14_nonneg p hs, factor15_nonneg p hs, factor16_nonneg p hs, factor17_nonneg p hs, factor18_nonneg p hs, factor19_nonneg p hs, factor20_nonneg p hs, factor21_nonneg p hs, factor22_nonneg p hs, factor23_nonneg p hs, factor24_nonneg p hs, factor25_nonneg p hs, factor26_nonneg p, factor27_nonneg p, factor28_nonneg p, factor29_nonneg p, factor30_nonneg p,List.forall_mem_nil _⟩

def box0 : Box := [((30/163),(119579/203000)), ((113977/1000000),(203/897)), ((93/250),(606561/1000000)), ((6940/8963),(886097/1000000)), ((45879/250000),(1189441/2023000)), ((6940/8963),1), ((15159/133000),(126237/250000)), ((463049/1000000),(447009/500000)), ((595557/1000000),(879857/1000000)), ((888197/1000000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((381/550),(433403/500000)), ((277049/1000000),(458691/863500))]

def cuts0 : List Cut := [⟨1,1,true,(113977/1000000)⟩, ⟨2,7,true,(344323/1000000)⟩, ⟨3,4,true,(113977/1000000)⟩, ⟨5,7,true,(7123/20000)⟩, ⟨6,7,true,(463049/1000000)⟩, ⟨7,13,true,(277049/1000000)⟩, ⟨8,11,true,(18787/100000)⟩, ⟨9,2,false,(606561/1000000)⟩, ⟨11,4,true,(45879/250000)⟩, ⟨12,6,false,(126237/250000)⟩, ⟨13,3,false,(886097/1000000)⟩, ⟨13,8,true,(595557/1000000)⟩, ⟨13,9,true,(888197/1000000)⟩, ⟨14,7,false,(447009/500000)⟩, ⟨15,8,false,(879857/1000000)⟩, ⟨16,12,false,(433403/500000)⟩]

theorem cuts0_checked : refineBox factors initialBox cuts0 = some box0 := by
  decide +kernel

def box1 : Box := [((118/625),(477613/1000000)), ((129563/1000000),(216791/1000000)), ((16413/40000),(606561/1000000)), ((31331/40000),(886097/1000000)), ((45879/250000),(114177/200000)), ((6940/8963),(906597/1000000)), ((129563/1000000),(126237/250000)), ((46733/100000),(427251/500000)), ((595557/1000000),(879857/1000000)), ((888197/1000000),1), ((23/25),1), ((18787/100000),(71079/157000)), ((710147/1000000),(433403/500000)), ((277049/1000000),(514247/1000000))]

def cuts1 : List Cut := [⟨17,7,false,(888561/1000000)⟩, ⟨18,5,false,(906597/1000000)⟩, ⟨19,7,false,(87761/100000)⟩, ⟨20,7,false,(427251/500000)⟩, ⟨21,13,false,(514247/1000000)⟩, ⟨22,0,false,(250993/500000)⟩, ⟨27,1,false,(216791/1000000)⟩, ⟨27,3,true,(31331/40000)⟩, ⟨28,2,true,(16413/40000)⟩, ⟨29,4,false,(114177/200000)⟩, ⟨30,12,true,(710147/1000000)⟩, ⟨0,0,true,(118/625)⟩, ⟨1,0,false,(477613/1000000)⟩, ⟨1,1,true,(129563/1000000)⟩, ⟨4,6,true,(129563/1000000)⟩, ⟨6,7,true,(46733/100000)⟩]

theorem cuts1_checked : refineBox factors box0 cuts1 = some box1 := by
  decide +kernel

def box2 : Box := [((118/625),(477613/1000000)), ((129563/1000000),(216791/1000000)), ((16413/40000),(596313/1000000)), ((31331/40000),(86587/100000)), ((186503/1000000),(225371/500000)), ((31331/40000),(110549/125000)), ((129563/1000000),(49143/100000)), ((46733/100000),(808321/1000000)), ((307809/500000),(7019/8000)), ((929603/1000000),1), ((23/25),1), ((194969/1000000),(103239/250000)), ((710147/1000000),(861381/1000000)), ((280993/1000000),(7116/15625))]

def cuts2 : List Cut := [⟨7,13,true,(280993/1000000)⟩, ⟨8,11,true,(194969/1000000)⟩, ⟨9,2,false,(596313/1000000)⟩, ⟨9,11,false,(103239/250000)⟩, ⟨11,4,true,(186503/1000000)⟩, ⟨12,6,false,(49143/100000)⟩, ⟨13,3,false,(86587/100000)⟩, ⟨13,4,false,(225371/500000)⟩, ⟨13,8,true,(307809/500000)⟩, ⟨13,9,true,(929603/1000000)⟩, ⟨14,7,false,(808321/1000000)⟩, ⟨15,8,false,(7019/8000)⟩, ⟨16,12,false,(861381/1000000)⟩, ⟨18,5,false,(110549/125000)⟩, ⟨21,13,false,(7116/15625)⟩, ⟨26,5,true,(31331/40000)⟩]

theorem cuts2_checked : refineBox factors box1 cuts2 = some box2 := by
  decide +kernel

def box3 : Box := [((797/4000),(415867/1000000)), ((67869/500000),(39699/200000)), ((420627/1000000),(144947/250000)), ((7973/10000),(86587/100000)), ((97887/500000),(225371/500000)), ((31331/40000),(110549/125000)), ((67869/500000),(6646/15625)), ((238073/500000),(808321/1000000)), ((307809/500000),(7019/8000)), ((929603/1000000),1), ((23/25),1), ((201921/1000000),(76863/200000)), ((180279/250000),(861381/1000000)), ((144281/500000),(7116/15625))]

def cuts3 : List Cut := [⟨27,1,false,(39699/200000)⟩, ⟨27,3,true,(7973/10000)⟩, ⟨28,2,true,(420627/1000000)⟩, ⟨30,12,true,(71483/100000)⟩, ⟨0,0,true,(797/4000)⟩, ⟨1,0,false,(415867/1000000)⟩, ⟨1,1,true,(67869/500000)⟩, ⟨4,6,true,(67869/500000)⟩, ⟨6,7,true,(238073/500000)⟩, ⟨7,13,true,(144281/500000)⟩, ⟨8,11,true,(201921/1000000)⟩, ⟨9,2,false,(144947/250000)⟩, ⟨9,11,false,(76863/200000)⟩, ⟨10,12,true,(180279/250000)⟩, ⟨11,4,true,(97887/500000)⟩, ⟨12,6,false,(6646/15625)⟩]

theorem cuts3_checked : refineBox factors box2 cuts3 = some box3 := by
  decide +kernel

def box4 : Box := [((41887/200000),(50723/125000)), ((67869/500000),(49087/250000)), ((423/1000),(144947/250000)), ((802997/1000000),(863557/1000000)), ((97887/500000),(418569/1000000)), ((7973/10000),(109929/125000)), ((67869/500000),(6646/15625)), ((238073/500000),(781323/1000000)), ((32729/50000),(875937/1000000)), ((188769/200000),1), ((23/25),1), ((201921/1000000),(76863/200000)), ((180279/250000),(10743/12500)), ((144281/500000),(8303/20000))]

def cuts4 : List Cut := [⟨13,3,false,(863557/1000000)⟩, ⟨13,4,false,(418569/1000000)⟩, ⟨13,8,true,(32729/50000)⟩, ⟨13,9,true,(188769/200000)⟩, ⟨14,7,false,(197141/250000)⟩, ⟨15,8,false,(875937/1000000)⟩, ⟨16,12,false,(10743/12500)⟩, ⟨17,7,false,(781323/1000000)⟩, ⟨18,5,false,(109929/125000)⟩, ⟨21,13,false,(8303/20000)⟩, ⟨26,5,true,(7973/10000)⟩, ⟨27,1,false,(49087/250000)⟩, ⟨27,3,true,(802997/1000000)⟩, ⟨28,2,true,(423/1000)⟩, ⟨0,0,true,(41887/200000)⟩, ⟨1,0,false,(50723/125000)⟩]

theorem cuts4_checked : refineBox factors box3 cuts4 = some box4 := by
  decide +kernel

def box5 : Box := [((41887/200000),(50723/125000)), ((69403/500000),(49087/250000)), ((423/1000),(286261/500000)), ((802997/1000000),(861517/1000000)), ((204377/1000000),(403863/1000000)), ((7973/10000),(109929/125000)), ((69403/500000),(404819/1000000)), ((242619/500000),(781323/1000000)), ((676451/1000000),(874089/1000000)), ((190121/200000),1), ((23/25),1), ((52723/250000),(182871/500000)), ((91057/125000),(857061/1000000)), ((295977/1000000),(8303/20000))]

def cuts5 : List Cut := [⟨1,1,true,(69403/500000)⟩, ⟨4,6,true,(69403/500000)⟩, ⟨6,7,true,(242619/500000)⟩, ⟨7,11,false,(182871/500000)⟩, ⟨7,13,true,(295977/1000000)⟩, ⟨8,11,true,(52723/250000)⟩, ⟨9,2,false,(286261/500000)⟩, ⟨10,12,true,(91057/125000)⟩, ⟨11,4,true,(204377/1000000)⟩, ⟨12,6,false,(404819/1000000)⟩, ⟨13,3,false,(861517/1000000)⟩, ⟨13,4,false,(403863/1000000)⟩, ⟨13,8,true,(676451/1000000)⟩, ⟨13,9,true,(190121/200000)⟩, ⟨15,8,false,(874089/1000000)⟩, ⟨16,12,false,(857061/1000000)⟩]

theorem cuts5_checked : refineBox factors box4 cuts5 = some box5 := by
  decide +kernel

def box6 : Box := [((107213/500000),(15917/40000)), ((140529/1000000),(38889/200000)), ((106139/250000),(286261/500000)), ((805857/1000000),(861517/1000000)), ((204377/1000000),(403863/1000000)), ((802997/1000000),(876209/1000000)), ((140529/1000000),(404819/1000000)), ((98399/200000),(192551/250000)), ((676451/1000000),(874089/1000000)), ((190121/200000),1), ((23/25),1), ((215281/1000000),(333297/1000000)), ((91057/125000),(857061/1000000)), ((304397/1000000),(197009/500000))]

def cuts6 : List Cut := [⟨17,7,false,(192551/250000)⟩, ⟨18,5,false,(876209/1000000)⟩, ⟨21,7,true,(48697/100000)⟩, ⟨21,13,false,(197009/500000)⟩, ⟨26,5,true,(802997/1000000)⟩, ⟨27,1,false,(38889/200000)⟩, ⟨27,3,true,(805857/1000000)⟩, ⟨28,2,true,(106139/250000)⟩, ⟨0,0,true,(107213/500000)⟩, ⟨1,0,false,(15917/40000)⟩, ⟨1,1,true,(140529/1000000)⟩, ⟨4,6,true,(140529/1000000)⟩, ⟨6,7,true,(98399/200000)⟩, ⟨7,11,false,(333297/1000000)⟩, ⟨7,13,true,(304397/1000000)⟩, ⟨8,11,true,(215281/1000000)⟩]

theorem cuts6_checked : refineBox factors box5 cuts6 = some box6 := by
  decide +kernel

def box7 : Box := [((107213/500000),(15917/40000)), ((140529/1000000),(38889/200000)), ((106139/250000),(56827/100000)), ((805857/1000000),(860373/1000000)), ((6501/31250),(395061/1000000)), ((802997/1000000),(218629/250000)), ((140529/1000000),(394383/1000000)), ((591311/1000000),(764381/1000000)), ((34353/50000),(873151/1000000)), ((954151/1000000),1), ((23/25),1), ((110439/500000),(333297/1000000)), ((45989/62500),(210471/250000)), ((304397/1000000),(183889/500000))]

def cuts7 : List Cut := [⟨9,2,false,(56827/100000)⟩, ⟨10,12,true,(45989/62500)⟩, ⟨11,4,true,(6501/31250)⟩, ⟨12,6,false,(394383/1000000)⟩, ⟨13,3,false,(860373/1000000)⟩, ⟨13,4,false,(395061/1000000)⟩, ⟨13,8,true,(34353/50000)⟩, ⟨13,9,true,(954151/1000000)⟩, ⟨15,8,false,(873151/1000000)⟩, ⟨16,12,false,(171167/200000)⟩, ⟨17,7,false,(764381/1000000)⟩, ⟨18,5,false,(218629/250000)⟩, ⟨21,7,true,(591311/1000000)⟩, ⟨21,11,true,(110439/500000)⟩, ⟨21,12,false,(210471/250000)⟩, ⟨21,13,false,(183889/500000)⟩]

theorem cuts7_checked : refineBox factors box6 cuts7 = some box7 := by
  decide +kernel

def box8 : Box := [((217421/1000000),(393583/1000000)), ((35383/250000),(96687/500000)), ((45639/100000),(563719/1000000)), ((807473/1000000),(860373/1000000)), ((105203/500000),(395061/1000000)), ((805857/1000000),(218629/250000)), ((35383/250000),(37099/100000)), ((591311/1000000),(764381/1000000)), ((34353/50000),(873151/1000000)), ((954151/1000000),1), ((36809/40000),1), ((110439/500000),(295371/1000000)), ((381111/500000),(210471/250000)), ((78241/250000),(183889/500000))]

def cuts8 : List Cut := [⟨26,5,true,(805857/1000000)⟩, ⟨27,1,false,(96687/500000)⟩, ⟨27,3,true,(807473/1000000)⟩, ⟨28,2,true,(212689/500000)⟩, ⟨0,0,true,(217421/1000000)⟩, ⟨1,0,false,(393583/1000000)⟩, ⟨1,1,true,(35383/250000)⟩, ⟨4,6,true,(35383/250000)⟩, ⟨7,11,false,(295371/1000000)⟩, ⟨7,13,true,(78241/250000)⟩, ⟨8,2,true,(45639/100000)⟩, ⟨9,2,false,(563719/1000000)⟩, ⟨9,10,true,(36809/40000)⟩, ⟨10,12,true,(381111/500000)⟩, ⟨11,4,true,(105203/500000)⟩, ⟨12,6,false,(37099/100000)⟩]

theorem cuts8_checked : refineBox factors box7 cuts8 = some box8 := by
  decide +kernel

def box9 : Box := [((217421/1000000),(393583/1000000)), ((35383/250000),(96687/500000)), ((45639/100000),(50971/100000)), ((807473/1000000),(34387/40000)), ((105203/500000),(195051/500000)), ((807473/1000000),(436677/500000)), ((35383/250000),(37099/100000)), ((91629/125000),(377727/500000)), ((138691/200000),(871939/1000000)), ((119523/125000),1), ((987951/1000000),1), ((281743/1000000),(295371/1000000)), ((381111/500000),(773811/1000000)), ((78241/250000),(2009/6250))]

def cuts9 : List Cut := [⟨13,3,false,(34387/40000)⟩, ⟨13,4,false,(195051/500000)⟩, ⟨13,8,true,(138691/200000)⟩, ⟨13,9,true,(119523/125000)⟩, ⟨15,8,false,(871939/1000000)⟩, ⟨17,7,false,(377727/500000)⟩, ⟨18,5,false,(436677/500000)⟩, ⟨21,7,true,(91629/125000)⟩, ⟨21,10,true,(987951/1000000)⟩, ⟨21,11,true,(281743/1000000)⟩, ⟨21,12,false,(773811/1000000)⟩, ⟨21,13,false,(2009/6250)⟩, ⟨23,2,false,(128043/250000)⟩, ⟨24,2,false,(255657/500000)⟩, ⟨25,2,false,(50971/100000)⟩, ⟨26,5,true,(807473/1000000)⟩]

theorem cuts9_checked : refineBox factors box8 cuts9 = some box9 := by
  decide +kernel

def box10 : Box := [((252661/1000000),(390787/1000000)), ((18729/125000),(192719/1000000)), ((45639/100000),(254807/500000)), ((25263/31250),(34387/40000)), ((105203/500000),(195051/500000)), ((807473/1000000),(436677/500000)), ((18729/125000),(37099/100000)), ((91629/125000),(377727/500000)), ((138691/200000),(871939/1000000)), ((119523/125000),1), ((987951/1000000),1), ((281743/1000000),(295371/1000000)), ((381111/500000),(773811/1000000)), ((78241/250000),(2009/6250))]

def cuts10 : List Cut := [⟨27,1,false,(192719/1000000)⟩, ⟨27,3,true,(25263/31250)⟩, ⟨30,2,false,(254807/500000)⟩, ⟨0,0,true,(252661/1000000)⟩, ⟨1,0,false,(390787/1000000)⟩, ⟨1,1,true,(18729/125000)⟩, ⟨4,6,true,(18729/125000)⟩]

theorem cuts10_checked : refineBox factors box9 cuts10 = some box10 := by
  decide +kernel

theorem refined (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) : box10.Holds z := by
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
  exact hbox10

/-- The last printed coordinate constraint is negative at all endpoints. -/
theorem excluded (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : False := by
  have hs := signs_hold p ha
  have hbox := refined p hs
  exact factor7.false_of_corners (by decide +kernel) box10.lower box10.upper z
    (fun i _ => hbox i) (factor7_nonneg p hs)
    (by decide +kernel)

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmmpp
