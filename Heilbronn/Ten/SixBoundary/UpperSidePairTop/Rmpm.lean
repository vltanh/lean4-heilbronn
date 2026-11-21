module

public import Heilbronn.Ten.SixBoundary.UpperSidePairTop.Costs

/-! The fixed sign and coordinate row `rmpm` of the IRRT proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmpm

open Cover SignTrace IntervalCertificate Normalization
open TwoLowerSide (physical vertices triangleTests_sound)
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => sixConfig a h b c e f X
local notation "W" => vertices a h b c e f X
local notation "z" => coords a h b c e f X

def assumptions : List SFact := [Bracket.fact (6,8,9) false, Bracket.fact (0,6,7) true, Bracket.fact (0,8,9) false]

def starting : List SFact := assumptions ++ startingSigns

def initialStep0 : List (Plucker × SFact) :=
  [(⟨0,2,4,7,8⟩, Bracket.fact (0,7,8) false),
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
    (⟨4,2,5,6,7⟩, Bracket.fact (4,6,7) false),
    (⟨4,2,5,6,8⟩, Bracket.fact (4,6,8) true),
    (⟨4,2,5,6,9⟩, Bracket.fact (4,6,9) true),
    (⟨5,0,4,6,7⟩, Bracket.fact (5,6,7) true),
    (⟨5,0,4,7,8⟩, Bracket.fact (5,7,8) false),
    (⟨5,0,4,7,9⟩, Bracket.fact (5,7,9) false),
    (⟨1,0,4,6,7⟩, Bracket.fact (1,6,7) true),
    (⟨1,0,4,7,8⟩, Bracket.fact (1,7,8) false),
    (⟨1,0,4,7,9⟩, Bracket.fact (1,7,9) false),
    (⟨8,0,2,5,9⟩, Bracket.fact (8,5,9) true),
    (⟨8,0,2,1,9⟩, Bracket.fact (8,1,9) true),
    (⟨8,0,2,7,9⟩, Bracket.fact (8,7,9) true)]

def initialStep0Signs : List SFact := (applyTrace starting initialStep0).getD []

theorem initialStep0_checked : applyTrace starting initialStep0 = some initialStep0Signs := by
  decide +kernel

def initialStep1Signs : List SFact := Bracket.fact (8,0,6) false :: initialStep0Signs

theorem initialStep1_sound (p : Placement a h b c e f X) (hbox : initialBox.Holds z)
    (hs : AllHold (SFact.Holds W) initialStep0Signs) : AllHold (SFact.Holds W) initialStep1Signs := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply Bracket.fact_intro
    change sarea (V 8) (V 0) (V 6) < 0
    have hne := p.area_ne 8 0 6 (by decide) (by decide) (by decide)
    by_contra hn'
    have hn := lt_of_le_of_ne (le_of_not_gt hn') hne.symm
    have hinside : InTriangle (V 6) (V 0) (V 2) (V 8) :=
      ⟨(show OrientHolds true (Bracket.eval W (0,2,6)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (2,8,6)) from Bracket.read_sound hs (by decide +kernel)), hn⟩
    have hl := p.two_cost 0 2 8 9 6 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 8) (x := 9) hs (by decide +kernel)) hinside
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) initialBox 0 2 8 true
      [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((91616701979/159355000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
    simp only [ite_true,Bool.false_eq_true,ite_false] at hu
    norm_num [sarea] at hu hl
    nlinarith only [hl,hu]
  · exact hs f hf

def initialStep2 : List (Plucker × SFact) :=
  [(⟨0,2,6,8,9⟩, Bracket.fact (0,6,9) false)]

def initialStep2Signs : List SFact := (applyTrace initialStep1Signs initialStep2).getD []

theorem initialStep2_checked : applyTrace initialStep1Signs initialStep2 = some initialStep2Signs := by
  decide +kernel

def derived : List SFact := initialStep2Signs

theorem signs_hold (p : Placement a h b c e f X)
    (ha : AllHold (SFact.Holds W) assumptions) : AllHold (SFact.Holds W) derived := by
  have hbox := p.initialBox_holds
  have hs0 : AllHold (SFact.Holds W) starting :=
    fun s hs => (List.mem_append.mp hs).elim (ha s) (startingSigns_hold p s)
  have hs1 := applyTrace_sound hs0 initialStep0_checked
  have hs2 := initialStep1_sound p hbox hs1
  have hs3 := applyTrace_sound hs2 initialStep2_checked
  exact hs3

def factor0 : Polynomial := [(-1,[0, 1]), (1,[1, 5]), ((-93/1000),[])]

def factor1 : Polynomial := [(-1,[0, 1]), (1,[1, 11]), (1,[0, 10]), ((-279/1000),[])]

def factor2 : Polynomial := [(-1,[0, 4]), (1,[4, 5]), ((-93/1000),[])]

def factor3 : Polynomial := [(1,[6]), (1,[0, 4]), (-1,[4, 7]), (-1,[0, 6]), ((-93/1000),[])]

def factor4 : Polynomial := [(-1,[0, 6]), (1,[5, 6]), ((-93/1000),[])]

def factor5 : Polynomial := [(-1,[0, 6]), (1,[6, 9]), (1,[0, 8]), (-1,[7, 8]), ((-93/1000),[])]

def factor6 : Polynomial := [(1,[0, 6]), (-1,[6, 11]), (-1,[0, 10]), (1,[7, 10]), ((-93/1000),[])]

def factor7 : Polynomial := [(1,[0, 6]), (-1,[6, 13]), (-1,[0, 12]), (1,[7, 12]), ((-93/1000),[])]

def factor8 : Polynomial := [(1,[0, 10]), (-1,[10, 13]), (-1,[0, 12]), (1,[11, 12]), ((-93/1000),[])]

def factor9 : Polynomial := [(1,[1, 11]), (-1,[6, 11]), (-1,[1, 7]), (1,[7, 10]), ((-279/1000),[])]

def factor10 : Polynomial := [(-1,[1, 13]), (1,[10, 13]), (1,[1, 11]), (-1,[11, 12]), ((-93/1000),[])]

def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (-1,[2, 3]), (1,[3, 10]), ((-279/1000),[])]

def factor12 : Polynomial := [(-1,[13]), (1,[2, 13]), (-1,[2, 3]), (1,[3, 12]), ((-93/1000),[])]

def factor13 : Polynomial := [(-1,[2, 13]), (1,[10, 13]), (1,[2, 11]), (-1,[11, 12]), ((-93/1000),[])]

def factor14 : Polynomial := [(1,[8]), (1,[9]), (1,[3, 4]), (-1,[4, 9]), (-1,[3, 8]), ((-1093/1000),[])]

def factor15 : Polynomial := [(1,[5]), (-1,[7]), (1,[3, 6]), (-1,[5, 6]), ((-93/1000),[])]

def factor16 : Polynomial := [(1,[7]), (-1,[11]), (-1,[3, 6]), (1,[6, 11]), (1,[3, 10]), (-1,[7, 10]), ((-93/1000),[])]

def factor17 : Polynomial := [(1,[7]), (-1,[13]), (-1,[3, 6]), (1,[6, 13]), (1,[3, 12]), (-1,[7, 12]), ((-93/1000),[])]

def factor18 : Polynomial := [(1,[9]), (-1,[11]), (-1,[3, 8]), (1,[8, 11]), (1,[3, 10]), (-1,[9, 10]), ((-93/1000),[])]

def factor19 : Polynomial := [(-1,[11]), (1,[13]), (1,[3, 10]), (-1,[10, 13]), (-1,[3, 12]), (1,[11, 12]), ((-93/1000),[])]

def factor20 : Polynomial := [(1,[8]), (-1,[4, 9]), (1,[4, 5]), (-1,[5, 8]), ((-93/1000),[])]

def factor21 : Polynomial := [(-1,[6]), (1,[8]), (-1,[4, 9]), (1,[6, 9]), (1,[4, 7]), (-1,[7, 8]), ((-93/1000),[])]

def factor22 : Polynomial := [(1,[6, 13]), (1,[7, 10]), (-1,[10, 13]), (-1,[7, 12]), (-1,[6, 11]), (1,[11, 12]), ((-93/1000),[])]

def factor23 : Polynomial := [((-449/1000),[]), (-1,[0, 1]), (1,[2, 11]), (1,[0, 10])]

def factor24 : Polynomial := [(-11,[1, 13]), (11,[2, 13]), (3,[1, 3]), (-3,[2, 3]), (3,[1, 11]), (-3,[2, 11])]

def factor25 : Polynomial := [(1,[5]), (-1,[3])]

def factor26 : Polynomial := [(1,[2]), (-1,[4])]

def factor27 : Polynomial := [(1,[3]), (-1,[3, 1]), ((-347/500),[])]

def factor28 : Polynomial := [(1,[5, 2]), ((-93/250),[])]

def factor29 : Polynomial := [(11,[12]), (-5,[2]), (-3,[10]), (-3,[])]

def factor30 : Polynomial := [(11,[13]), (-3,[3]), (-3,[11])]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]

theorem factor0_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor0.eval z := by
  have hb := p.signed_clearance 0 2 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,2,1)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor0,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor1_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor1.eval z := by
  have hb := p.one_cost 0 2 8 9 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 8) (x := 9) hs (by decide +kernel))
  norm_num [factor1,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor2_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor2.eval z := by
  have hb := p.signed_clearance 0 5 1 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,5,1)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor2,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor3_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor3.eval z := by
  have hb := p.signed_clearance 0 5 6 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,5,6)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.signed_clearance 0 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (0,6,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor5,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor6_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor6.eval z := by
  have hb := p.signed_clearance 0 6 8 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,6,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor6,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor7_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor7.eval z := by
  have hb := p.signed_clearance 0 6 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,6,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor7,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor8_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor8.eval z := by
  have hb := p.signed_clearance 0 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (0,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor8,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor9_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor9.eval z := by
  have hb := p.one_cost 2 8 6 9 (by decide) (triangleTests_sound (a := 2) (b := 8) (c := 6) (x := 9) hs (by decide +kernel))
  norm_num [factor9,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor10_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor10.eval z := by
  have hb := p.signed_clearance 2 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (2,8,9)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.signed_clearance 3 8 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (3,8,9)) from Bracket.read_sound hs (by decide +kernel))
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
  have hb := p.signed_clearance 4 6 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,6,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor16,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor17_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor17.eval z := by
  have hb := p.signed_clearance 4 6 9 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,6,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor17,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor18_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor18.eval z := by
  have hb := p.signed_clearance 4 7 8 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (4,7,8)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor18,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor19_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor19.eval z := by
  have hb := p.signed_clearance 4 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (4,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor19,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor20_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor20.eval z := by
  have hb := p.signed_clearance 5 1 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,1,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor20,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor21_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor21.eval z := by
  have hb := p.signed_clearance 5 6 7 (by decide) (by decide) (by decide) true (show OrientHolds true (Bracket.eval W (5,6,7)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor21,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor22_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor22.eval z := by
  have hb := p.signed_clearance 6 8 9 (by decide) (by decide) (by decide) false (show OrientHolds false (Bracket.eval W (6,8,9)) from Bracket.read_sound hs (by decide +kernel))
  norm_num [factor22,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor23_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor23.eval z := by
  have hb := p.one_quad_cost 0 2 3 8 9 (by decide) ⟨(show OrientHolds true (Bracket.eval W (0,2,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (2,3,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (3,8,9)) from Bracket.read_sound hs (by decide +kernel)), (show OrientHolds true (Bracket.eval W (8,0,9)) from Bracket.read_sound hs (by decide +kernel))⟩
  norm_num [factor23,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor24_nonneg (p : Placement a h b c e f X)
    (hs : AllHold (SFact.Holds W) derived) :
    0 ≤ factor24.eval z := by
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
  simp only [sarea_self₁₃, sarea_self₂₃, mul_zero, min_self, max_self, min_eq_left hcE, min_eq_left hcR] at hb
  norm_num [factor24,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor25_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor25.eval z := by
  have hb := p.anchors.2.2.2.2.2.2.2.1
  norm_num [factor25,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor26_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor26.eval z := by
  have hb := p.anchors.2.2.2.2.2.2.2.2.2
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
  have hb := p.inner_coordinates.1
  norm_num [factor29,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factor30_nonneg (p : Placement a h b c e f X) :
    0 ≤ factor30.eval z := by
  have hb := p.inner_coordinates.2.2.1
  norm_num [factor30,IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea] at hb ⊢
  nlinarith only [hb]

theorem factors_nonneg (p : Placement a h b c e f X) (hs : AllHold (SFact.Holds W) derived) :
    ∀ F ∈ factors, 0 ≤ F.eval z := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg p hs, factor1_nonneg p hs, factor2_nonneg p hs, factor3_nonneg p hs, factor4_nonneg p hs, factor5_nonneg p hs, factor6_nonneg p hs, factor7_nonneg p hs, factor8_nonneg p hs, factor9_nonneg p hs, factor10_nonneg p hs, factor11_nonneg p hs, factor12_nonneg p hs, factor13_nonneg p hs, factor14_nonneg p hs, factor15_nonneg p hs, factor16_nonneg p hs, factor17_nonneg p hs, factor18_nonneg p hs, factor19_nonneg p hs, factor20_nonneg p hs, factor21_nonneg p hs, factor22_nonneg p hs, factor23_nonneg p hs, factor24_nonneg p hs, factor25_nonneg p, factor26_nonneg p, factor27_nonneg p, factor28_nonneg p, factor29_nonneg p, factor30_nonneg p,List.forall_mem_nil _⟩

def box0 : Box := [((228181/1000000),(119579/203000)), ((113977/1000000),(203/897)), ((93/250),(142151/250000)), ((6940/8963),(894259/1000000)), ((60247/500000),(1189441/2023000)), ((6940/8963),1), ((60247/500000),(907/1000)), ((29869/100000),(894259/1000000)), ((106507/200000),1), ((176007/200000),1), ((23/25),1), ((250263/1000000),(71079/157000)), ((381/550),(9827/11000)), ((275901/1000000),(200811/500000))]

def cuts0 : List Cut := [⟨0,1,true,(113977/1000000)⟩, ⟨1,0,true,(228181/1000000)⟩, ⟨2,4,true,(60247/500000)⟩, ⟨4,6,true,(60247/500000)⟩, ⟨6,7,true,(281153/1000000)⟩, ⟨7,7,true,(294257/1000000)⟩, ⟨8,11,true,(250263/1000000)⟩, ⟨8,13,false,(200811/500000)⟩, ⟨9,7,true,(29869/100000)⟩, ⟨10,13,true,(53687/200000)⟩, ⟨11,2,false,(142151/250000)⟩, ⟨13,13,true,(275901/1000000)⟩, ⟨14,3,false,(894259/1000000)⟩, ⟨14,8,true,(106507/200000)⟩, ⟨14,9,true,(176007/200000)⟩, ⟨15,7,false,(894259/1000000)⟩]

theorem cuts0_checked : refineBox factors initialBox cuts0 = some box0 := by
  decide +kernel

def box1 : Box := [((57217/250000),(252347/500000)), ((134431/1000000),(223939/1000000)), ((202177/500000),(142151/250000)), ((31331/40000),(894259/1000000)), ((33641/250000),(142151/250000)), ((6940/8963),(183997/200000)), ((60247/500000),(85559/100000)), ((29869/100000),(875707/1000000)), ((106507/200000),(34749/40000)), ((176007/200000),1), ((23/25),1), ((250263/1000000),(71079/157000)), ((707433/1000000),(85559/100000)), ((140937/500000),(200811/500000))]

def cuts1 : List Cut := [⟨16,6,false,(85559/100000)⟩, ⟨18,8,false,(34749/40000)⟩, ⟨19,12,false,(85559/100000)⟩, ⟨20,5,false,(183997/200000)⟩, ⟨21,7,false,(875707/1000000)⟩, ⟨24,13,true,(4366/15625)⟩, ⟨26,4,false,(142151/250000)⟩, ⟨27,1,false,(223939/1000000)⟩, ⟨27,3,true,(31331/40000)⟩, ⟨28,2,true,(202177/500000)⟩, ⟨29,12,true,(707433/1000000)⟩, ⟨30,13,true,(140937/500000)⟩, ⟨0,0,false,(252347/500000)⟩, ⟨0,1,true,(134431/1000000)⟩, ⟨1,0,true,(57217/250000)⟩, ⟨2,4,true,(33641/250000)⟩]

theorem cuts1_checked : refineBox factors box0 cuts1 = some box1 := by
  decide +kernel

def box2 : Box := [((57217/250000),(252347/500000)), ((134431/1000000),(223939/1000000)), ((202177/500000),(8018/15625)), ((49349/62500),(34933/40000)), ((33641/250000),(53343/125000)), ((6940/8963),(183997/200000)), ((33641/250000),(85559/100000)), ((345901/1000000),(875707/1000000)), ((106507/200000),(34749/40000)), ((176007/200000),1), ((465139/500000),1), ((64237/200000),(409463/1000000)), ((721453/1000000),(810129/1000000)), ((327119/1000000),(74987/200000))]

def cuts2 : List Cut := [⟨4,6,true,(33641/250000)⟩, ⟨6,7,true,(162373/500000)⟩, ⟨7,7,true,(345901/1000000)⟩, ⟨8,11,true,(64237/200000)⟩, ⟨8,13,false,(74987/200000)⟩, ⟨10,11,false,(409463/1000000)⟩, ⟨10,12,false,(8553/10000)⟩, ⟨10,13,true,(319937/1000000)⟩, ⟨11,2,false,(8018/15625)⟩, ⟨11,3,true,(49349/62500)⟩, ⟨11,10,true,(465139/500000)⟩, ⟨12,12,true,(721453/1000000)⟩, ⟨13,12,false,(810129/1000000)⟩, ⟨13,13,true,(327119/1000000)⟩, ⟨14,3,false,(34933/40000)⟩, ⟨14,4,false,(53343/125000)⟩]

theorem cuts2_checked : refineBox factors box1 cuts2 = some box2 := by
  decide +kernel

def box3 : Box := [((17249/62500),(53757/125000)), ((30643/200000),(25667/125000)), ((52663/125000),(8018/15625)), ((100223/125000),(34933/40000)), ((30643/200000),(53343/125000)), ((49349/62500),(220743/250000)), ((33641/250000),(16353/20000)), ((243749/500000),(820707/1000000)), ((115309/200000),(847561/1000000)), ((928961/1000000),1), ((465139/500000),1), ((64237/200000),(409463/1000000)), ((721453/1000000),(810129/1000000)), ((327119/1000000),(74987/200000))]

def cuts3 : List Cut := [⟨14,8,true,(115309/200000)⟩, ⟨14,9,true,(928961/1000000)⟩, ⟨15,7,false,(820707/1000000)⟩, ⟨16,6,false,(166313/200000)⟩, ⟨17,6,false,(16353/20000)⟩, ⟨18,8,false,(847561/1000000)⟩, ⟨20,5,false,(220743/250000)⟩, ⟨22,7,true,(243749/500000)⟩, ⟨23,0,true,(17249/62500)⟩, ⟨25,5,true,(49349/62500)⟩, ⟨27,1,false,(25667/125000)⟩, ⟨27,3,true,(100223/125000)⟩, ⟨28,2,true,(52663/125000)⟩, ⟨0,0,false,(53757/125000)⟩, ⟨0,1,true,(30643/200000)⟩, ⟨2,4,true,(30643/200000)⟩]

theorem cuts3_checked : refineBox factors box2 cuts3 = some box3 := by
  decide +kernel

def box4 : Box := [((17249/62500),(53757/125000)), ((30643/200000),(25667/125000)), ((52663/125000),(8018/15625)), ((100223/125000),(34933/40000)), ((30643/200000),(53343/125000)), ((49349/62500),(220743/250000)), ((221281/1000000),(16353/20000)), ((243749/500000),(820707/1000000)), ((115309/200000),(847561/1000000)), ((928961/1000000),1), ((465139/500000),1), ((64237/200000),(409463/1000000)), ((721453/1000000),(810129/1000000)), ((327119/1000000),(74987/200000))]

def cuts4 : List Cut := [⟨3,6,true,(17321/100000)⟩, ⟨5,6,true,(221281/1000000)⟩]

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
  exact factor8.false_of_corners (by decide +kernel) box4.lower box4.upper z
    (fun i _ => hbox i) (factor8_nonneg p hs)
    (by decide +kernel)

end Heilbronn.Ten.SixBoundary.UpperSidePairTop.rmpm
