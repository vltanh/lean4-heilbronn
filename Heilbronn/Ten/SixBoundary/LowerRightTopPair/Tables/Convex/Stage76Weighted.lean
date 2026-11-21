module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage76Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage76Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 76 of the convex catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage76Weighted

open Cover SignTrace IntervalCertificate
open LowerUpperPairSide (physical cloud pointAt)
open OneCorner.CentralPairThreeCaps (Combination)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

theorem earlier76 (hg : AllHold (SFact.Holds W) Context25.given) :
    AllHold (SFact.Holds W) Context25.given := by
  have he : Context25.given.all (Context25.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage76Areas.bound0 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((35483134579/100000000000),[]),
    ((1),[0,1]),
    ((-1),[0,2])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage76Areas.bound1 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor1,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor2 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-93/1000),[])]
theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage76Areas.bound2 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor2,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor3 : Polynomial := [((33436799/62500000),[]),
    ((-1),[1,3]),
    ((1),[0,1]),
    ((-1),[0])]
theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage76Areas.bound3 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor3,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor4 : Polynomial := [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4]),
    ((-93/1000),[])]
theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage76Areas.bound4 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage76Areas.bound6 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor5,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor6 : Polynomial := [((432062/1953125),[]),
    ((-1),[1,5]),
    ((1),[0,1])]
theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage76Areas.bound7 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor6,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor7 : Polynomial := [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage76Areas.bound8 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor7,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor8 : Polynomial := [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8]),
    ((-93/1000),[])]
theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage76Areas.bound10 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((62941625461/125000000000),[]),
    ((-1),[1,9]),
    ((1),[0,1]),
    ((-1),[0,8])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage76Areas.bound11 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10]),
    ((-50907/500000),[])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage76Areas.bound12 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((59077326919/100000000000),[]),
    ((-1),[1,11]),
    ((1),[0,1]),
    ((-1),[0,10])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage76Areas.bound13 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12]),
    ((-279/1000),[])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage76Areas.bound14 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((71209986069/125000000000),[]),
    ((-1),[2,3]),
    ((1),[0,2]),
    ((-1),[0])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage76Areas.bound17 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((91705198969/125000000000),[]),
    ((-1),[2]),
    ((1),[0,2]),
    ((-1),[0,4])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage76Areas.bound19 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-154123/500000),[])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage76Areas.bound20 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage76Areas.bound22 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor16,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor17 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-93/1000),[])]
theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage76Areas.bound24 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor17,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor18 : Polynomial := [((13857468707/31250000000),[]),
    ((-1),[2,9]),
    ((1),[0,2]),
    ((-1),[0,8])]
theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage76Areas.bound25 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10]),
    ((-50907/500000),[])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage76Areas.bound26 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((386801238499/500000000000),[]),
    ((-1),[2,11]),
    ((1),[0,2]),
    ((-1),[0,10])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage76Areas.bound27 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((1),[2,13]),
    ((-1),[0,2]),
    ((1),[0,12]),
    ((-279/1000),[])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage76Areas.bound28 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((197248247561/250000000000),[]),
    ((-1),[2,13]),
    ((1),[0,2]),
    ((-1),[0,12])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage76Areas.bound29 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((-41529192881/250000000000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage76Areas.bound31 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((1),[5]),
    ((-1),[0]),
    ((-154123/500000),[])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage76Areas.bound32 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((216031/250000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage76Areas.bound33 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage76Areas.bound34 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((109261836119/250000000000),[]),
    ((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage76Areas.bound35 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage76Areas.bound36 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((22363/50000),[]),
    ((1),[9]),
    ((-1),[0]),
    ((-1),[3,8]),
    ((1),[0,8])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage76Areas.bound37 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10]),
    ((-27557/250000),[])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage76Areas.bound38 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12]),
    ((-311421/1000000),[])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage76Areas.bound40 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((186817450357/250000000000),[]),
    ((-1),[13]),
    ((1),[0]),
    ((1),[3,12]),
    ((-1),[0,12])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage76Areas.bound41 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage76Areas.bound42 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((7821834417/25000000000),[]),
    ((-1),[4,5]),
    ((1),[0,4])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage76Areas.bound43 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8]),
    ((-314267/1000000),[])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage76Areas.bound46 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((216031/250000),[]),
    ((1),[4,9]),
    ((-1),[0,4]),
    ((-1),[8]),
    ((1),[0,8])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage76Areas.bound47 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-154123/500000),[])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage76Areas.bound48 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((98768345233/125000000000),[]),
    ((1),[4,11]),
    ((-1),[0,4]),
    ((-1),[10]),
    ((1),[0,10])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage76Areas.bound49 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-30181/200000),[])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage76Areas.bound50 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-61123/500000),[])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage76Areas.bound52 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((95276367961/250000000000),[]),
    ((-1),[5,6]),
    ((1),[0,6])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage76Areas.bound53 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((1),[5,8]),
    ((-1),[0,8]),
    ((-154123/500000),[])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage76Areas.bound54 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((216031/250000),[]),
    ((-1),[5,8]),
    ((1),[0,8])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage76Areas.bound55 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((1),[5,10]),
    ((-1),[0,10]),
    ((-154123/500000),[])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage76Areas.bound56 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((41959485099/50000000000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage76Areas.bound57 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((1),[5,12]),
    ((-1),[0,12]),
    ((-128561/1000000),[])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage76Areas.bound58 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((166222244547/250000000000),[]),
    ((-1),[5,12]),
    ((1),[0,12])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage76Areas.bound59 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage76Areas.bound62 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-93/1000),[])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage76Areas.bound64 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((216031/250000),[]),
    ((-1),[8,13]),
    ((1),[0,8]),
    ((1),[9,12]),
    ((-1),[0,12])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage76Areas.bound69 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((1),[10,13]),
    ((-1),[0,10]),
    ((-1),[11,12]),
    ((1),[0,12]),
    ((-31281/100000),[])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage76Areas.bound70 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((5075636919/7812500000),[]),
    ((-1),[10,13]),
    ((1),[0,10]),
    ((1),[11,12]),
    ((-1),[0,12])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage76Areas.bound71 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((1),[2,3]),
    ((-1),[1,3]),
    ((-93/1000),[])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage76Areas.bound72 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((2494528247/6250000000),[]),
    ((-1),[2,3]),
    ((1),[1,3])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage76Areas.bound73 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((1),[2]),
    ((-1),[1]),
    ((-75953/250000),[])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage76Areas.bound74 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((136889/200000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage76Areas.bound75 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((136889/200000),[]),
    ((-1),[2,5]),
    ((1),[1,5])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage76Areas.bound77 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-29453/250000),[])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage76Areas.bound78 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((5383981259/12500000000),[]),
    ((-1),[2,7]),
    ((1),[1,7])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage76Areas.bound79 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage76Areas.bound80 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((1),[2,11]),
    ((-1),[1,11]),
    ((-93/1000),[])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage76Areas.bound82 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((58826541971/100000000000),[]),
    ((-1),[2,11]),
    ((1),[1,11])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage76Areas.bound83 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((136889/200000),[]),
    ((-1),[2,13]),
    ((1),[1,13])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage76Areas.bound85 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((82027/125000),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage76Areas.bound86 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((-107623/1000000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage76Areas.bound87 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-308517/1000000),[])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage76Areas.bound88 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((29847995179/31250000000),[]),
    ((-1),[5]),
    ((1),[1,5]),
    ((-1),[1,3])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage76Areas.bound89 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-122517/1000000),[])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage76Areas.bound90 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((32675057787/62500000000),[]),
    ((-1),[7]),
    ((1),[1,7]),
    ((1),[3,6]),
    ((-1),[1,3])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage76Areas.bound91 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3]),
    ((-93/1000),[])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage76Areas.bound92 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3]),
    ((-93/1000),[])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage76Areas.bound94 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((284759129843/500000000000),[]),
    ((-1),[11]),
    ((1),[1,11]),
    ((1),[3,10]),
    ((-1),[1,3])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage76Areas.bound95 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3]),
    ((-60689/500000),[])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage76Areas.bound96 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((372988447/488281250),[]),
    ((-1),[13]),
    ((1),[1,13]),
    ((1),[3,12]),
    ((-1),[1,3])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage76Areas.bound97 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage76Areas.bound98 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((36207/100000),[]),
    ((-1),[4,5]),
    ((1),[1,5]),
    ((-1),[1])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage76Areas.bound99 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage76Areas.bound100 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((892377/1000000),[]),
    ((1),[4,9]),
    ((-1),[1,9]),
    ((-1),[8]),
    ((1),[1])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage76Areas.bound103 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-154123/500000),[])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage76Areas.bound104 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((431761/500000),[]),
    ((1),[4,11]),
    ((-1),[1,11]),
    ((-1),[10]),
    ((1),[1])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage76Areas.bound105 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1]),
    ((-154123/500000),[])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage76Areas.bound106 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((330907/500000),[]),
    ((1),[4,13]),
    ((-1),[1,13]),
    ((-1),[12]),
    ((1),[1])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage76Areas.bound107 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage76Areas.bound108 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((25070920213/62500000000),[]),
    ((-1),[1,7]),
    ((-1),[5,6]),
    ((1),[1,5])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage76Areas.bound109 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5]),
    ((-308517/1000000),[])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage76Areas.bound110 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-279/1000),[])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage76Areas.bound112 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((478010800397/500000000000),[]),
    ((-1),[1,11]),
    ((-1),[5,10]),
    ((1),[1,5])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage76Areas.bound113 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((1),[1,13]),
    ((1),[5,12]),
    ((-1),[1,5]),
    ((-279/1000),[])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage76Areas.bound114 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage76Areas.bound118 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((248816600563/500000000000),[]),
    ((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage76Areas.bound119 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((-1),[6,13]),
    ((1),[1,13]),
    ((1),[7,12]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage76Areas.bound120 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9]),
    ((-93/1000),[])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage76Areas.bound122 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9]),
    ((-60689/500000),[])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage76Areas.bound124 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-103529/1000000),[])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage76Areas.bound126 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((21286672821/31250000000),[]),
    ((-1),[10,13]),
    ((1),[1,13]),
    ((1),[11,12]),
    ((-1),[1,11])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage76Areas.bound127 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((35929/40000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage76Areas.bound128 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((-9021900037/31250000000),[]),
    ((1),[2]),
    ((1),[3,4]),
    ((-1),[2,3])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage76Areas.bound129 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3]),
    ((-93557/1000000),[])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage76Areas.bound130 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((6047328473/7812500000),[]),
    ((-1),[5]),
    ((1),[2,5]),
    ((-1),[2,3])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage76Areas.bound131 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((1),[7]),
    ((-1),[2,7]),
    ((-1),[3,6]),
    ((1),[2,3]),
    ((-94233/1000000),[])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage76Areas.bound132 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage76Areas.bound134 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage76Areas.bound136 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((1),[13]),
    ((-1),[2,13]),
    ((-1),[3,12]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage76Areas.bound138 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor103,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor104 : Polynomial := [((3322186621/6250000000),[]),
    ((-1),[13]),
    ((1),[2,13]),
    ((1),[3,12]),
    ((-1),[2,3])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage76Areas.bound139 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((248912549289/500000000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage76Areas.bound141 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor105,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor106 : Polynomial := [((1),[4,7]),
    ((-1),[2,7]),
    ((-1),[6]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage76Areas.bound142 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage76Areas.bound146 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((401240956559/500000000000),[]),
    ((1),[4,11]),
    ((-1),[2,11]),
    ((-1),[10]),
    ((1),[2])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage76Areas.bound147 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage76Areas.bound148 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor109,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor110 : Polynomial := [((330907/500000),[]),
    ((1),[4,13]),
    ((-1),[2,13]),
    ((-1),[12]),
    ((1),[2])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage76Areas.bound149 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage76Areas.bound150 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor111,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor112 : Polynomial := [((82999974539/125000000000),[]),
    ((-1),[2,9]),
    ((-1),[5,8]),
    ((1),[2,5])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage76Areas.bound153 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-93/1000),[])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage76Areas.bound154 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor113,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor114 : Polynomial := [((111872689239/125000000000),[]),
    ((-1),[2,11]),
    ((-1),[5,10]),
    ((1),[2,5])]
theorem factor114_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage76Areas.bound155 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((1),[2,13]),
    ((1),[5,12]),
    ((-1),[2,5]),
    ((-93/1000),[])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage76Areas.bound156 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((-1),[6,9]),
    ((1),[2,9]),
    ((1),[7,8]),
    ((-1),[2,7]),
    ((-94233/1000000),[])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage76Areas.bound158 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((208983229267/500000000000),[]),
    ((1),[6,9]),
    ((-1),[2,9]),
    ((-1),[7,8]),
    ((1),[2,7])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage76Areas.bound159 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-94569/1000000),[])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage76Areas.bound160 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((-1),[6,13]),
    ((1),[2,13]),
    ((1),[7,12]),
    ((-1),[2,7]),
    ((-93/1000),[])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage76Areas.bound162 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage76Areas.bound164 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-93/1000),[])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage76Areas.bound168 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((53755125753/100000000000),[]),
    ((-1),[10,13]),
    ((1),[2,13]),
    ((1),[11,12]),
    ((-1),[2,11])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage76Areas.bound169 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor122,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor123 : Polynomial := [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((907/1000),[])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage76Areas.bound170 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((-2349849721/4000000000),[]),
    ((-1),[4,5]),
    ((1),[3,4]),
    ((1),[5])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage76Areas.bound171 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((-437107253929/1000000000000),[]),
    ((-1),[4,7]),
    ((1),[3,4]),
    ((1),[7]),
    ((1),[6]),
    ((-1),[3,6])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage76Areas.bound173 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1093/1000),[]),
    ((-1),[3,10])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor126.eval phys := by
  have he := Stage76Areas.bound176 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor126,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor127 : Polynomial := [((689076082099/500000000000),[]),
    ((1),[4,11]),
    ((-1),[3,4]),
    ((-1),[11]),
    ((-1),[10]),
    ((1),[3,10])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor127.eval phys := by
  have he := Stage76Areas.bound177 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor127,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor128 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor128.eval phys := by
  have he := Stage76Areas.bound178 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor128,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor129 : Polynomial := [((21655118261/15625000000),[]),
    ((1),[4,13]),
    ((-1),[3,4]),
    ((-1),[13]),
    ((-1),[12]),
    ((1),[3,12])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor129.eval phys := by
  have he := Stage76Areas.bound179 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor129,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor130 : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6]),
    ((-93/1000),[])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor130.eval phys := by
  have he := Stage76Areas.bound180 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor130,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor131 : Polynomial := [((295053/500000),[]),
    ((1),[7]),
    ((1),[5,6]),
    ((-1),[5]),
    ((-1),[3,6])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor131.eval phys := by
  have he := Stage76Areas.bound181 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor131,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor132 : Polynomial := [((16475414519/31250000000),[]),
    ((1),[9]),
    ((1),[5,8]),
    ((-1),[5]),
    ((-1),[3,8])]
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor132.eval phys := by
  have he := Stage76Areas.bound183 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor132,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor133 : Polynomial := [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor133.eval phys := by
  have he := Stage76Areas.bound184 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor133,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor134 : Polynomial := [((3479179613/8000000000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor134.eval phys := by
  have he := Stage76Areas.bound185 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor134,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor135 : Polynomial := [((1),[13]),
    ((1),[5,12]),
    ((-1),[5]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor135.eval phys := by
  have he := Stage76Areas.bound186 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor135,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor136 : Polynomial := [((20859107589/40000000000),[]),
    ((-1),[13]),
    ((-1),[5,12]),
    ((1),[5]),
    ((1),[3,12])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor136.eval phys := by
  have he := Stage76Areas.bound187 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor136,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor137 : Polynomial := [((1),[6,9]),
    ((-1),[3,6]),
    ((-1),[9]),
    ((-1),[7,8]),
    ((1),[7]),
    ((1),[3,8]),
    ((-93/1000),[])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor137.eval phys := by
  have he := Stage76Areas.bound188 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor137,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor138 : Polynomial := [((18319135327/50000000000),[]),
    ((-1),[6,9]),
    ((1),[3,6]),
    ((1),[9]),
    ((1),[7,8]),
    ((-1),[7]),
    ((-1),[3,8])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor138.eval phys := by
  have he := Stage76Areas.bound189 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor138,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor139 : Polynomial := [((-1),[6,13]),
    ((1),[3,6]),
    ((1),[13]),
    ((1),[7,12]),
    ((-1),[7]),
    ((-1),[3,12]),
    ((-125421/1000000),[])]
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor139.eval phys := by
  have he := Stage76Areas.bound192 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor139,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor140 : Polynomial := [((519352246669/1000000000000),[]),
    ((1),[6,13]),
    ((-1),[3,6]),
    ((-1),[13]),
    ((-1),[7,12]),
    ((1),[7]),
    ((1),[3,12])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor140.eval phys := by
  have he := Stage76Areas.bound193 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor140,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor141 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor141.eval phys := by
  have he := Stage76Areas.bound194 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor141,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor142 : Polynomial := [((-1),[8,13]),
    ((1),[3,8]),
    ((1),[13]),
    ((1),[9,12]),
    ((-1),[9]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor142.eval phys := by
  have he := Stage76Areas.bound196 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor142,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor143 : Polynomial := [((85302923917/250000000000),[]),
    ((1),[8,13]),
    ((-1),[3,8]),
    ((-1),[13]),
    ((-1),[9,12]),
    ((1),[9]),
    ((1),[3,12])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor143.eval phys := by
  have he := Stage76Areas.bound197 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor143,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor144 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor144.eval phys := by
  have he := Stage76Areas.bound198 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor144,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor145 : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6]),
    ((-93/1000),[])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor145.eval phys := by
  have he := Stage76Areas.bound200 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor145,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor146 : Polynomial := [((51427489491/100000000000),[]),
    ((1),[4,9]),
    ((1),[5,8]),
    ((-1),[4,5]),
    ((-1),[8])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor146.eval phys := by
  have he := Stage76Areas.bound203 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor146,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor147 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor147.eval phys := by
  have he := Stage76Areas.bound204 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor147,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor148 : Polynomial := [((68034530313/200000000000),[]),
    ((1),[4,11]),
    ((1),[5,10]),
    ((-1),[4,5]),
    ((-1),[10])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor148.eval phys := by
  have he := Stage76Areas.bound205 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor148,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor149 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor149.eval phys := by
  have he := Stage76Areas.bound206 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor149,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor150 : Polynomial := [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10]),
    ((-61123/500000),[])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor150.eval phys := by
  have he := Stage76Areas.bound210 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor150,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor151 : Polynomial := [((27531/50000),[]),
    ((-1),[6,11]),
    ((1),[6]),
    ((1),[4,11]),
    ((1),[7,10]),
    ((-1),[4,7]),
    ((-1),[10])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor151.eval phys := by
  have he := Stage76Areas.bound211 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor151,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor152 : Polynomial := [((1),[6,13]),
    ((-1),[6]),
    ((-1),[4,13]),
    ((-1),[7,12]),
    ((1),[4,7]),
    ((1),[12]),
    ((-61123/500000),[])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor152.eval phys := by
  have he := Stage76Areas.bound212 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor152,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor153 : Polynomial := [((71486170117/125000000000),[]),
    ((-1),[8,13]),
    ((1),[8]),
    ((1),[4,13]),
    ((1),[9,12]),
    ((-1),[4,9]),
    ((-1),[12])]
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor153.eval phys := by
  have he := Stage76Areas.bound217 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor153,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor154 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor154.eval phys := by
  have he := Stage76Areas.bound218 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor154,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor155 : Polynomial := [((8447062989/31250000000),[]),
    ((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12])]
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor155.eval phys := by
  have he := Stage76Areas.bound219 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor155,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor156 : Polynomial := [((1),[6,9]),
    ((-1),[5,6]),
    ((-1),[7,8]),
    ((1),[5,8]),
    ((-93/1000),[])]
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor156.eval phys := by
  have he := Stage76Areas.bound220 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor156,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor157 : Polynomial := [((292811/500000),[]),
    ((-1),[6,11]),
    ((1),[5,6]),
    ((1),[7,10]),
    ((-1),[5,10])]
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor157.eval phys := by
  have he := Stage76Areas.bound223 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor157,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor158 : Polynomial := [((1),[6,13]),
    ((-1),[5,6]),
    ((-1),[7,12]),
    ((1),[5,12]),
    ((-93/1000),[])]
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor158.eval phys := by
  have he := Stage76Areas.bound224 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor158,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor159 : Polynomial := [((1),[8,13]),
    ((-1),[5,8]),
    ((-1),[9,12]),
    ((1),[5,12]),
    ((-93/1000),[])]
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor159.eval phys := by
  have he := Stage76Areas.bound228 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor159,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor160 : Polynomial := [((1),[10,13]),
    ((-1),[5,10]),
    ((-1),[11,12]),
    ((1),[5,12]),
    ((-93/1000),[])]
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor160.eval phys := by
  have he := Stage76Areas.bound230 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor160,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor161 : Polynomial := [((94486031793/250000000000),[]),
    ((-1),[10,13]),
    ((1),[5,10]),
    ((1),[11,12]),
    ((-1),[5,12])]
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor161.eval phys := by
  have he := Stage76Areas.bound231 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor161,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor162 : Polynomial := [((1),[8,11]),
    ((-1),[7,8]),
    ((-1),[6,11]),
    ((-1),[9,10]),
    ((1),[6,9]),
    ((1),[7,10]),
    ((-9647/100000),[])]
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor162.eval phys := by
  have he := Stage76Areas.bound232 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor162,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor163 : Polynomial := [((1),[8,13]),
    ((-1),[7,8]),
    ((-1),[6,13]),
    ((-1),[9,12]),
    ((1),[6,9]),
    ((1),[7,12]),
    ((-61123/500000),[])]
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor163.eval phys := by
  have he := Stage76Areas.bound234 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor163,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor164 : Polynomial := [((1),[10,13]),
    ((-1),[7,10]),
    ((-1),[6,13]),
    ((-1),[11,12]),
    ((1),[6,11]),
    ((1),[7,12]),
    ((-12681/100000),[])]
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor164.eval phys := by
  have he := Stage76Areas.bound236 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor164,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor165 : Polynomial := [((23114660241/50000000000),[]),
    ((-1),[10,13]),
    ((1),[7,10]),
    ((1),[6,13]),
    ((1),[11,12]),
    ((-1),[6,11]),
    ((-1),[7,12])]
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor165.eval phys := by
  have he := Stage76Areas.bound237 S ht (earlier76 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor165,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor166 : Polynomial := [((1),[0]),
    ((-33969/250000),[])]
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor166.eval phys := by
  have he : (((33969/250000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor166,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor167 : Polynomial := [((259211/500000),[]),
    ((-1),[0])]
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor167.eval phys := by
  have he : phys 0 ≤ (((259211/500000) : ℚ) : ℝ) := (hf 0).2
  norm_num [factor167,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor168 : Polynomial := [((1),[1]),
    ((-107623/1000000),[])]
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor168.eval phys := by
  have he : (((107623/1000000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor168,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor169 : Polynomial := [((32/125),[]),
    ((-1),[1])]
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor169.eval phys := by
  have he : phys 1 ≤ (((32/125) : ℚ) : ℝ) := (hf 1).2
  norm_num [factor169,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor170 : Polynomial := [((1),[2]),
    ((-135501/250000),[])]
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor170.eval phys := by
  have he : (((135501/250000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor170,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor171 : Polynomial := [((198017/250000),[]),
    ((-1),[2])]
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor171.eval phys := by
  have he : phys 2 ≤ (((198017/250000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor171,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor172 : Polynomial := [((1),[3]),
    ((-13027/31250),[])]
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor172.eval phys := by
  have he : (((13027/31250) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor172,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor173 : Polynomial := [((18223/31250),[]),
    ((-1),[3])]
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor173.eval phys := by
  have he : phys 3 ≤ (((18223/31250) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor173,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor174 : Polynomial := [((1),[4]),
    ((-107623/1000000),[])]
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor174.eval phys := by
  have he : (((107623/1000000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor174,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor175 : Polynomial := [((36207/100000),[]),
    ((-1),[4])]
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor175.eval phys := by
  have he : phys 4 ≤ (((36207/100000) : ℚ) : ℝ) := (hf 4).2
  norm_num [factor175,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor176 : Polynomial := [((1),[5]),
    ((-684289/1000000),[])]
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor176.eval phys := by
  have he : (((684289/1000000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor176,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor177 : Polynomial := [((1),[]),
    ((-1),[5])]
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor177.eval phys := by
  have he : phys 5 ≤ (((1) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor177,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor178 : Polynomial := [((1),[6]),
    ((-200623/1000000),[])]
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor178.eval phys := by
  have he : (((200623/1000000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor178,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor179 : Polynomial := [((441031/1000000),[]),
    ((-1),[6])]
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor179.eval phys := by
  have he : phys 6 ≤ (((441031/1000000) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor179,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor180 : Polynomial := [((1),[7]),
    ((-325777/1000000),[])]
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor180.eval phys := by
  have he : (((325777/1000000) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor180,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor181 : Polynomial := [((39331/62500),[]),
    ((-1),[7])]
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor181.eval phys := by
  have he : phys 7 ≤ (((39331/62500) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor181,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor182 : Polynomial := [((1),[8]),
    ((-808203/1000000),[])]
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor182.eval phys := by
  have he : (((808203/1000000) : ℚ) : ℝ) ≤ phys 8 := (hf 8).1
  norm_num [factor182,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor183 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor183.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor183,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor184 : Polynomial := [((1),[9]),
    ((-33969/250000),[])]
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor184.eval phys := by
  have he : (((33969/250000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor184,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor185 : Polynomial := [((190039/500000),[]),
    ((-1),[9])]
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor185.eval phys := by
  have he : phys 9 ≤ (((190039/500000) : ℚ) : ℝ) := (hf 9).2
  norm_num [factor185,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor186 : Polynomial := [((1),[10]),
    ((-581303/1000000),[])]
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor186.eval phys := by
  have he : (((581303/1000000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor186,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor187 : Polynomial := [((194229/200000),[]),
    ((-1),[10])]
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor187.eval phys := by
  have he : phys 10 ≤ (((194229/200000) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor187,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor188 : Polynomial := [((1),[11]),
    ((-36973/62500),[])]
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor188.eval phys := by
  have he : (((36973/62500) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor188,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor189 : Polynomial := [((429739/500000),[]),
    ((-1),[11])]
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor189.eval phys := by
  have he : phys 11 ≤ (((429739/500000) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor189,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor190 : Polynomial := [((1),[12]),
    ((-415869/1000000),[])]
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor190.eval phys := by
  have he : (((415869/1000000) : ℚ) : ℝ) ≤ phys 12 := (hf 12).1
  norm_num [factor190,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor191 : Polynomial := [((769437/1000000),[]),
    ((-1),[12])]
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor191.eval phys := by
  have he : phys 12 ≤ (((769437/1000000) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor191,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor192 : Polynomial := [((1),[13]),
    ((-730521/1000000),[])]
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor192.eval phys := by
  have he : (((730521/1000000) : ℚ) : ℝ) ≤ phys 13 := (hf 13).1
  norm_num [factor192,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor193 : Polynomial := [((1),[]),
    ((-1),[13])]
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor193.eval phys := by
  have he : phys 13 ≤ (((1) : ℚ) : ℝ) := (hf 13).2
  norm_num [factor193,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor194 : Polynomial := Stage76Coordinates.factor0
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor194.eval phys := by
  exact Stage76Coordinates.factor0_nonneg S ht hi hs

def factor195 : Polynomial := Stage76Coordinates.factor1
theorem factor195_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor195.eval phys := by
  exact Stage76Coordinates.factor1_nonneg S ht hi hs

def factor196 : Polynomial := Stage76Coordinates.factor2
theorem factor196_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor196.eval phys := by
  exact Stage76Coordinates.factor2_nonneg S ht hi hs

def factor197 : Polynomial := Stage76Coordinates.factor3
theorem factor197_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor197.eval phys := by
  exact Stage76Coordinates.factor3_nonneg S ht hi hs

def factor198 : Polynomial := Stage76Coordinates.factor4
theorem factor198_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor198.eval phys := by
  exact Stage76Coordinates.factor4_nonneg S ht hi hs

def factor199 : Polynomial := Stage76Coordinates.factor5
theorem factor199_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor199.eval phys := by
  exact Stage76Coordinates.factor5_nonneg S ht hi hs

def factor200 : Polynomial := Stage76Coordinates.factor6
theorem factor200_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor200.eval phys := by
  exact Stage76Coordinates.factor6_nonneg S ht hi hs

def factor201 : Polynomial := Stage76Coordinates.factor7
theorem factor201_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor201.eval phys := by
  exact Stage76Coordinates.factor7_nonneg S ht hi hs

def factor202 : Polynomial := Stage76Coordinates.factor8
theorem factor202_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor202.eval phys := by
  exact Stage76Coordinates.factor8_nonneg S ht hi hs

def factor203 : Polynomial := Stage76Coordinates.factor9
theorem factor203_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor203.eval phys := by
  exact Stage76Coordinates.factor9_nonneg S ht hi hs

def factor204 : Polynomial := Stage76Coordinates.factor10
theorem factor204_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor204.eval phys := by
  exact Stage76Coordinates.factor10_nonneg S ht hi hs

def factor205 : Polynomial := Stage76Coordinates.factor11
theorem factor205_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor205.eval phys := by
  exact Stage76Coordinates.factor11_nonneg S ht hi hs

def factor206 : Polynomial := Stage76Coordinates.factor12
theorem factor206_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor206.eval phys := by
  exact Stage76Coordinates.factor12_nonneg S ht hi hs

def factor207 : Polynomial := Stage76Coordinates.factor13
theorem factor207_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor207.eval phys := by
  exact Stage76Coordinates.factor13_nonneg S ht hi hs

def factor208 : Polynomial := Stage76Coordinates.factor14
theorem factor208_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor208.eval phys := by
  exact Stage76Coordinates.factor14_nonneg S ht hi hs

def factor209 : Polynomial := Stage76Coordinates.factor15
theorem factor209_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor209.eval phys := by
  exact Stage76Coordinates.factor15_nonneg S ht hi hs

def factor210 : Polynomial := Stage76Coordinates.factor16
theorem factor210_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor210.eval phys := by
  exact Stage76Coordinates.factor16_nonneg S ht hi hs

def factor211 : Polynomial := Stage76Coordinates.factor17
theorem factor211_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor211.eval phys := by
  exact Stage76Coordinates.factor17_nonneg S ht hi hs

def factor212 : Polynomial := Stage76Coordinates.factor18
theorem factor212_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor212.eval phys := by
  exact Stage76Coordinates.factor18_nonneg S ht hi hs

def factor213 : Polynomial := Stage76Coordinates.factor19
theorem factor213_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor213.eval phys := by
  exact Stage76Coordinates.factor19_nonneg S ht hi hs

def factor214 : Polynomial := Stage76Coordinates.factor20
theorem factor214_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor214.eval phys := by
  exact Stage76Coordinates.factor20_nonneg S ht hi hs

def factor215 : Polynomial := Stage76Coordinates.factor21
theorem factor215_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor215.eval phys := by
  exact Stage76Coordinates.factor21_nonneg S ht hi hs

def factor216 : Polynomial := Stage76Coordinates.factor22
theorem factor216_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor216.eval phys := by
  exact Stage76Coordinates.factor22_nonneg S ht hi hs

def factor217 : Polynomial := Stage76Coordinates.factor23
theorem factor217_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor217.eval phys := by
  exact Stage76Coordinates.factor23_nonneg S ht hi hs

def factor218 : Polynomial := Stage76Coordinates.factor24
theorem factor218_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor218.eval phys := by
  exact Stage76Coordinates.factor24_nonneg S ht hi hs

def factor219 : Polynomial := Stage76Coordinates.factor25
theorem factor219_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor219.eval phys := by
  exact Stage76Coordinates.factor25_nonneg S ht hi hs

def factor220 : Polynomial := Stage76Coordinates.factor26
theorem factor220_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor220.eval phys := by
  exact Stage76Coordinates.factor26_nonneg S ht hi hs

def factor221 : Polynomial := Stage76Coordinates.factor27
theorem factor221_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor221.eval phys := by
  exact Stage76Coordinates.factor27_nonneg S ht hi hs

def factor222 : Polynomial := Stage76Coordinates.factor28
theorem factor222_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor222.eval phys := by
  exact Stage76Coordinates.factor28_nonneg S ht hi hs

def factor223 : Polynomial := Stage76Coordinates.factor29
theorem factor223_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor223.eval phys := by
  exact Stage76Coordinates.factor29_nonneg S ht hi hs

def factor224 : Polynomial := Stage76Coordinates.factor30
theorem factor224_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor224.eval phys := by
  exact Stage76Coordinates.factor30_nonneg S ht hi hs

def factor225 : Polynomial := Stage76Coordinates.factor31
theorem factor225_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor225.eval phys := by
  exact Stage76Coordinates.factor31_nonneg S ht hi hs

def factor226 : Polynomial := Stage76Coordinates.factor32
theorem factor226_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor226.eval phys := by
  exact Stage76Coordinates.factor32_nonneg S ht hi hs

def factor227 : Polynomial := Stage76Coordinates.factor33
theorem factor227_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor227.eval phys := by
  exact Stage76Coordinates.factor33_nonneg S ht hi hs

def factor228 : Polynomial := Stage76Coordinates.factor34
theorem factor228_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor228.eval phys := by
  exact Stage76Coordinates.factor34_nonneg S ht hi hs

def factor229 : Polynomial := Stage76Coordinates.factor35
theorem factor229_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor229.eval phys := by
  exact Stage76Coordinates.factor35_nonneg S ht hi hs

def factor230 : Polynomial := Stage76Coordinates.factor36
theorem factor230_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor230.eval phys := by
  exact Stage76Coordinates.factor36_nonneg S ht hi hs

def factor231 : Polynomial := Stage76Coordinates.factor37
theorem factor231_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor231.eval phys := by
  exact Stage76Coordinates.factor37_nonneg S ht hi hs

def factor232 : Polynomial := Stage76Coordinates.factor38
theorem factor232_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor232.eval phys := by
  exact Stage76Coordinates.factor38_nonneg S ht hi hs

def factor233 : Polynomial := Stage76Coordinates.factor39
theorem factor233_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor233.eval phys := by
  exact Stage76Coordinates.factor39_nonneg S ht hi hs

def factor234 : Polynomial := Stage76Coordinates.factor40
theorem factor234_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor234.eval phys := by
  exact Stage76Coordinates.factor40_nonneg S ht hi hs

def factor235 : Polynomial := Stage76Coordinates.factor41
theorem factor235_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor235.eval phys := by
  exact Stage76Coordinates.factor41_nonneg S ht hi hs

def factor236 : Polynomial := Stage76Coordinates.factor42
theorem factor236_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor236.eval phys := by
  exact Stage76Coordinates.factor42_nonneg S ht hi hs

def factor237 : Polynomial := Stage76Coordinates.factor43
theorem factor237_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor237.eval phys := by
  exact Stage76Coordinates.factor43_nonneg S ht hi hs

def factor238 : Polynomial := Stage76Coordinates.factor44
theorem factor238_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor238.eval phys := by
  exact Stage76Coordinates.factor44_nonneg S ht hi hs

def factor239 : Polynomial := Stage76Coordinates.factor45
theorem factor239_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor239.eval phys := by
  exact Stage76Coordinates.factor45_nonneg S ht hi hs

def factor240 : Polynomial := Stage76Coordinates.factor46
theorem factor240_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor240.eval phys := by
  exact Stage76Coordinates.factor46_nonneg S ht hi hs

def factor241 : Polynomial := Stage76Coordinates.factor47
theorem factor241_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor241.eval phys := by
  exact Stage76Coordinates.factor47_nonneg S ht hi hs

def factor242 : Polynomial := Stage76Coordinates.factor48
theorem factor242_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given)
    (hi : Box.Holds Stage76Coordinates.initial phys) (hf : Box.Holds Stage76Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context25.facts) : 0 ≤ factor242.eval phys := by
  exact Stage76Coordinates.factor48_nonneg S ht hi hs

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3,
    factor4,
    factor5,
    factor6,
    factor7,
    factor8,
    factor9,
    factor10,
    factor11,
    factor12,
    factor13,
    factor14,
    factor15,
    factor16,
    factor17,
    factor18,
    factor19,
    factor20,
    factor21,
    factor22,
    factor23,
    factor24,
    factor25,
    factor26,
    factor27,
    factor28,
    factor29,
    factor30,
    factor31,
    factor32,
    factor33,
    factor34,
    factor35,
    factor36,
    factor37,
    factor38,
    factor39,
    factor40,
    factor41,
    factor42,
    factor43,
    factor44,
    factor45,
    factor46,
    factor47,
    factor48,
    factor49,
    factor50,
    factor51,
    factor52,
    factor53,
    factor54,
    factor55,
    factor56,
    factor57,
    factor58,
    factor59,
    factor60,
    factor61,
    factor62,
    factor63,
    factor64,
    factor65,
    factor66,
    factor67,
    factor68,
    factor69,
    factor70,
    factor71,
    factor72,
    factor73,
    factor74,
    factor75,
    factor76,
    factor77,
    factor78,
    factor79,
    factor80,
    factor81,
    factor82,
    factor83,
    factor84,
    factor85,
    factor86,
    factor87,
    factor88,
    factor89,
    factor90,
    factor91,
    factor92,
    factor93,
    factor94,
    factor95,
    factor96,
    factor97,
    factor98,
    factor99,
    factor100,
    factor101,
    factor102,
    factor103,
    factor104,
    factor105,
    factor106,
    factor107,
    factor108,
    factor109,
    factor110,
    factor111,
    factor112,
    factor113,
    factor114,
    factor115,
    factor116,
    factor117,
    factor118,
    factor119,
    factor120,
    factor121,
    factor122,
    factor123,
    factor124,
    factor125,
    factor126,
    factor127,
    factor128,
    factor129,
    factor130,
    factor131,
    factor132,
    factor133,
    factor134,
    factor135,
    factor136,
    factor137,
    factor138,
    factor139,
    factor140,
    factor141,
    factor142,
    factor143,
    factor144,
    factor145,
    factor146,
    factor147,
    factor148,
    factor149,
    factor150,
    factor151,
    factor152,
    factor153,
    factor154,
    factor155,
    factor156,
    factor157,
    factor158,
    factor159,
    factor160,
    factor161,
    factor162,
    factor163,
    factor164,
    factor165,
    factor166,
    factor167,
    factor168,
    factor169,
    factor170,
    factor171,
    factor172,
    factor173,
    factor174,
    factor175,
    factor176,
    factor177,
    factor178,
    factor179,
    factor180,
    factor181,
    factor182,
    factor183,
    factor184,
    factor185,
    factor186,
    factor187,
    factor188,
    factor189,
    factor190,
    factor191,
    factor192,
    factor193,
    factor194,
    factor195,
    factor196,
    factor197,
    factor198,
    factor199,
    factor200,
    factor201,
    factor202,
    factor203,
    factor204,
    factor205,
    factor206,
    factor207,
    factor208,
    factor209,
    factor210,
    factor211,
    factor212,
    factor213,
    factor214,
    factor215,
    factor216,
    factor217,
    factor218,
    factor219,
    factor220,
    factor221,
    factor222,
    factor223,
    factor224,
    factor225,
    factor226,
    factor227,
    factor228,
    factor229,
    factor230,
    factor231,
    factor232,
    factor233,
    factor234,
    factor235,
    factor236,
    factor237,
    factor238,
    factor239,
    factor240,
    factor241,
    factor242]

def combination : Combination := ⟨[.physical 0,
    .physical 1,
    .physical 2,
    .physical 3,
    .physical 4,
    .physical 5,
    .physical 6,
    .physical 7,
    .physical 8,
    .physical 9,
    .physical 10,
    .physical 11,
    .physical 12,
    .physical 13,
    .physical 14,
    .physical 15,
    .physical 16,
    .physical 17,
    .physical 18,
    .physical 19,
    .physical 20,
    .physical 21,
    .physical 22,
    .physical 23,
    .physical 24,
    .physical 25,
    .physical 26,
    .physical 27,
    .physical 28,
    .physical 29,
    .physical 30,
    .physical 31,
    .physical 32,
    .physical 33,
    .physical 34,
    .physical 35,
    .physical 36,
    .physical 37,
    .physical 38,
    .physical 39,
    .physical 40,
    .physical 41,
    .physical 42,
    .physical 43,
    .physical 44,
    .physical 45,
    .physical 46,
    .physical 47,
    .physical 48,
    .physical 49,
    .physical 50,
    .physical 51,
    .physical 52,
    .physical 53,
    .physical 54,
    .physical 55,
    .physical 56,
    .physical 57,
    .physical 58,
    .physical 59,
    .physical 60,
    .physical 61,
    .physical 62,
    .physical 63,
    .physical 64,
    .physical 65,
    .physical 66,
    .physical 67,
    .physical 68,
    .physical 69,
    .physical 70,
    .physical 71,
    .physical 72,
    .physical 73,
    .physical 74,
    .physical 75,
    .physical 76,
    .physical 77,
    .physical 78,
    .physical 79,
    .physical 80,
    .physical 81,
    .physical 82,
    .physical 83,
    .physical 84,
    .physical 85,
    .physical 86,
    .physical 87,
    .physical 88,
    .physical 89,
    .physical 90,
    .physical 91,
    .physical 92,
    .physical 93,
    .physical 94,
    .physical 95,
    .physical 96,
    .physical 97,
    .physical 98,
    .physical 99,
    .physical 100,
    .physical 101,
    .physical 102,
    .physical 103,
    .physical 104,
    .physical 105,
    .physical 106,
    .physical 107,
    .physical 108,
    .physical 109,
    .physical 110,
    .physical 111,
    .physical 112,
    .physical 113,
    .physical 114,
    .physical 115,
    .physical 116,
    .physical 117,
    .physical 118,
    .physical 119,
    .physical 120,
    .physical 121,
    .physical 122,
    .physical 123,
    .physical 124,
    .physical 125,
    .physical 126,
    .physical 127,
    .physical 128,
    .physical 129,
    .physical 130,
    .physical 131,
    .physical 132,
    .physical 133,
    .physical 134,
    .physical 135,
    .physical 136,
    .physical 137,
    .physical 138,
    .physical 139,
    .physical 140,
    .physical 141,
    .physical 142,
    .physical 143,
    .physical 144,
    .physical 145,
    .physical 146,
    .physical 147,
    .physical 148,
    .physical 149,
    .physical 150,
    .physical 151,
    .physical 152,
    .physical 153,
    .physical 154,
    .physical 155,
    .physical 156,
    .physical 157,
    .physical 158,
    .physical 159,
    .physical 160,
    .physical 161,
    .physical 162,
    .physical 163,
    .physical 164,
    .physical 165,
    .physical 166,
    .physical 167,
    .physical 168,
    .physical 169,
    .physical 170,
    .physical 171,
    .physical 172,
    .physical 173,
    .physical 174,
    .physical 175,
    .physical 176,
    .physical 177,
    .physical 178,
    .physical 179,
    .physical 180,
    .physical 181,
    .physical 182,
    .physical 183,
    .physical 184,
    .physical 185,
    .physical 186,
    .physical 187,
    .physical 188,
    .physical 189,
    .physical 190,
    .physical 191,
    .physical 192,
    .physical 193,
    .physical 194,
    .physical 195,
    .physical 196,
    .physical 197,
    .physical 198,
    .physical 199,
    .physical 200,
    .physical 201,
    .physical 202,
    .physical 203,
    .physical 204,
    .physical 205,
    .physical 206,
    .physical 207,
    .physical 208,
    .physical 209,
    .physical 210,
    .physical 211,
    .physical 212,
    .physical 213,
    .physical 214,
    .physical 215,
    .physical 216,
    .physical 217,
    .physical 218,
    .physical 219,
    .physical 220,
    .physical 221,
    .physical 222,
    .physical 223,
    .physical 224,
    .physical 225,
    .physical 226,
    .physical 227,
    .physical 228,
    .physical 229,
    .physical 230,
    .physical 231,
    .physical 232,
    .physical 233,
    .physical 234,
    .physical 235,
    .physical 236,
    .physical 237,
    .physical 238,
    .physical 239,
    .physical 240,
    .physical 241,
    .physical 242], [(11847300,[0,51]),
    (685700,[0,68]),
    (26823900,[0,94]),
    (876800,[0,134]),
    (135000,[0,180]),
    (60927200,[0,191]),
    (128800,[0,209]),
    (312200,[1,149]),
    (84100,[2,23]),
    (321000,[2,166]),
    (13825800,[3,91]),
    (11800,[3,141]),
    (254600,[3,154]),
    (4436300,[4,48]),
    (1292000,[5,32]),
    (8333000,[5,49]),
    (3239000,[5,52]),
    (8620000,[5,74]),
    (8750000,[5,81]),
    (4699000,[5,91]),
    (387000,[5,111]),
    (21000,[5,117]),
    (69056000,[5,152]),
    (8326000,[5,155]),
    (15629000,[5,165]),
    (114998000,[5,181]),
    (78000,[5,184]),
    (106626000,[5,190]),
    (131873000,[5,193]),
    (3810000,[5,205]),
    (16265000,[5,215]),
    (3056700,[6,144]),
    (11118400,[6,154]),
    (533000,[7,26]),
    (2363000,[7,33]),
    (1246000,[7,38]),
    (4384000,[7,40]),
    (3851000,[7,48]),
    (15649000,[7,52]),
    (3813000,[7,58]),
    (74000,[7,60]),
    (5577000,[7,110]),
    (8061000,[7,111]),
    (168000,[7,129]),
    (3813000,[7,140]),
    (37260000,[7,155]),
    (86752000,[7,161]),
    (31050000,[7,168]),
    (25552000,[7,170]),
    (509000,[7,173]),
    (7037000,[7,175]),
    (68000,[7,182]),
    (12514000,[7,191]),
    (172795000,[7,193]),
    (20800,[8,111]),
    (74600,[8,191]),
    (32600,[9,144]),
    (4900,[9,149]),
    (40709200,[10,193]),
    (27859300,[11,91]),
    (53400,[11,101]),
    (646100,[11,205]),
    (23659600,[12,68]),
    (7184100,[12,89]),
    (6137100,[12,111]),
    (26823900,[12,118]),
    (156800,[12,131]),
    (7344300,[12,133]),
    (42772000,[12,151]),
    (13605600,[12,165]),
    (172825900,[12,180]),
    (10279300,[12,186]),
    (68729200,[12,188]),
    (15596900,[12,209]),
    (11400,[12,213]),
    (312200,[13,154]),
    (3802000,[14,51]),
    (22504200,[15,77]),
    (299000,[16,145]),
    (20479500,[16,187]),
    (5000,[17,145]),
    (37500,[18,91]),
    (15649300,[19,49]),
    (7741500,[19,77]),
    (21521800,[20,91]),
    (15649300,[21,48]),
    (10435100,[21,205]),
    (37500,[22,156]),
    (494400,[22,189]),
    (597200,[23,51]),
    (255600,[23,166]),
    (137456900,[24,77]),
    (6738600,[24,81]),
    (112366400,[25,48]),
    (175118100,[25,49]),
    (16667800,[25,60]),
    (66360600,[25,101]),
    (39844100,[25,111]),
    (133632400,[25,141]),
    (45582400,[25,144]),
    (5408000,[25,145]),
    (48869300,[25,149]),
    (6012500,[26,30]),
    (6036500,[26,74]),
    (971800,[26,80]),
    (60450400,[26,81]),
    (28300,[26,123]),
    (172500,[26,182]),
    (169298400,[26,187]),
    (10884200,[26,190]),
    (4014000,[26,205]),
    (1749800,[26,206]),
    (6057900,[27,144]),
    (4500,[28,144]),
    (4500,[29,154]),
    (118460700,[30,178]),
    (13605600,[31,91]),
    (57900,[32,36]),
    (75000,[32,183]),
    (549100,[32,210]),
    (25700,[32,214]),
    (58400,[33,83]),
    (31940500,[33,91]),
    (53000,[33,116]),
    (131881200,[33,180]),
    (35300,[33,188]),
    (2680700,[33,190]),
    (4399200,[34,49]),
    (16300,[34,141]),
    (20800,[35,48]),
    (58300,[35,111]),
    (57900,[35,144]),
    (57900,[36,51]),
    (280300,[36,189]),
    (33100,[36,193]),
    (41600,[37,101]),
    (15649300,[37,111]),
    (3551900,[38,40]),
    (1988100,[38,83]),
    (300400,[39,102]),
    (11800,[39,120]),
    (16564500,[40,71]),
    (19173200,[40,95]),
    (4900,[40,143]),
    (4120100,[40,148]),
    (198600,[40,166]),
    (7686800,[40,209]),
    (240200,[40,211]),
    (16660200,[41,144]),
    (7419500,[41,149]),
    (58300,[42,77]),
    (28600,[42,205]),
    (20800,[43,48]),
    (30629900,[44,77]),
    (41042000,[44,91]),
    (20800,[45,60]),
    (7075800,[45,149]),
    (51776900,[46,77]),
    (14600,[46,210]),
    (20800,[47,141]),
    (13605600,[47,144]),
    (1121900,[48,66]),
    (2244500,[48,73]),
    (2003500,[48,75]),
    (95000,[48,85]),
    (88748100,[48,88]),
    (11507600,[48,109]),
    (74200,[48,112]),
    (15628500,[48,115]),
    (3813400,[48,131]),
    (3813400,[48,139]),
    (4101000,[48,145]),
    (32600,[48,153]),
    (1660600,[48,190]),
    (69629300,[48,196]),
    (118378900,[48,197]),
    (115057900,[48,199]),
    (49426900,[48,200]),
    (4160200,[48,201]),
    (971800,[48,207]),
    (26891100,[49,62]),
    (1168300,[49,64]),
    (2527200,[49,68]),
    (13605600,[49,73]),
    (30653200,[49,79]),
    (1286300,[49,84]),
    (91523000,[49,86]),
    (73000,[49,99]),
    (359200,[49,100]),
    (16518000,[49,107]),
    (6522300,[49,113]),
    (37000,[49,116]),
    (3850900,[49,118]),
    (1455600,[49,131]),
    (6062800,[49,133]),
    (4900,[49,137]),
    (4399000,[49,145]),
    (32600,[49,156]),
    (75459500,[49,196]),
    (187539400,[49,197]),
    (176650700,[49,199]),
    (7183300,[49,201]),
    (8281000,[49,202]),
    (171700,[50,172]),
    (7300,[50,210]),
    (47691500,[51,166]),
    (31000,[51,215]),
    (31734000,[52,77]),
    (7633500,[53,77]),
    (286100,[53,91]),
    (82400,[54,101]),
    (318000,[55,145]),
    (61986100,[56,60]),
    (6501100,[56,144]),
    (8013100,[56,149]),
    (14447700,[56,193]),
    (105200,[57,101]),
    (3350500,[59,144]),
    (136500,[60,66]),
    (148900,[60,80]),
    (82500,[60,82]),
    (92300,[60,86]),
    (4900,[60,88]),
    (83600,[60,96]),
    (241600,[60,98]),
    (32600,[60,103]),
    (114400,[60,108]),
    (71500,[60,114]),
    (32600,[60,122]),
    (74200,[60,151]),
    (20800,[60,157]),
    (14426900,[60,187]),
    (105200,[60,188]),
    (17775300,[60,192]),
    (61737200,[60,196]),
    (16879800,[60,197]),
    (16324200,[60,199]),
    (52900,[60,207]),
    (24960000,[61,145]),
    (21467200,[62,149]),
    (38299900,[63,111]),
    (11800,[63,141]),
    (8868500,[63,144]),
    (51857500,[65,91]),
    (7823000,[65,210]),
    (287200,[66,144]),
    (299000,[67,177]),
    (3501600,[68,149]),
    (15900,[69,141]),
    (20800,[70,77]),
    (295900,[71,101]),
    (163600,[71,205]),
    (13049100,[71,206]),
    (4343100,[72,111]),
    (1670800,[72,149]),
    (14643200,[72,183]),
    (4500,[73,101]),
    (18792400,[74,77]),
    (254600,[74,126]),
    (4900,[74,141]),
    (11400,[74,214]),
    (4699200,[75,91]),
    (37000,[75,116]),
    (57800,[76,101]),
    (58000,[76,145]),
    (95601700,[76,193]),
    (466300,[77,80]),
    (3813400,[77,90]),
    (53400,[77,92]),
    (8881800,[77,95]),
    (9006000,[77,104]),
    (45491000,[77,115]),
    (5083800,[77,129]),
    (34491300,[77,136]),
    (586000,[77,145]),
    (160704800,[77,176]),
    (3145400,[77,188]),
    (15156300,[77,190]),
    (5687700,[77,193]),
    (21354000,[77,198]),
    (2764700,[77,208]),
    (136500,[78,209]),
    (187300,[79,101]),
    (12001500,[79,111]),
    (625500,[80,205]),
    (466900,[81,102]),
    (3351300,[81,126]),
    (10376300,[81,171]),
    (13669100,[81,188]),
    (70700,[81,214]),
    (8233100,[83,209]),
    (36700,[84,101]),
    (7134200,[84,149]),
    (7800300,[86,111]),
    (7134200,[86,149]),
    (7413300,[87,206]),
    (20800,[88,141]),
    (4737100,[88,144]),
    (16120700,[89,149]),
    (4210100,[91,106]),
    (5614300,[91,108]),
    (37000,[91,116]),
    (4346800,[91,131]),
    (8609000,[91,145]),
    (37500,[91,162]),
    (67700,[91,182]),
    (7584900,[91,194]),
    (60768700,[91,196]),
    (29029300,[91,199]),
    (185948000,[91,203]),
    (5040600,[91,209]),
    (295900,[92,205]),
    (16600,[93,111]),
    (26571500,[94,111]),
    (11581900,[95,206]),
    (57900,[96,141]),
    (5277000,[97,209]),
    (4500,[98,141]),
    (312200,[98,144]),
    (328300,[99,101]),
    (1678100,[99,111]),
    (7271000,[99,149]),
    (6886600,[100,149]),
    (62400,[101,107]),
    (57900,[101,126]),
    (20800,[101,131]),
    (20800,[101,133]),
    (20800,[101,150]),
    (14557000,[101,186]),
    (113974900,[101,188]),
    (90274900,[101,192]),
    (114600,[101,196]),
    (66174200,[101,197]),
    (66880100,[101,199]),
    (63354500,[101,200]),
    (210000,[101,201]),
    (4954600,[101,202]),
    (34983200,[102,178]),
    (114515800,[102,184]),
    (238000,[102,206]),
    (57900,[102,208]),
    (483900,[104,209]),
    (4500,[105,141]),
    (215800,[105,144]),
    (4051600,[105,149]),
    (10856200,[105,193]),
    (299000,[106,145]),
    (5083800,[106,147]),
    (12443700,[106,160]),
    (21430500,[109,111]),
    (11800,[109,141]),
    (938300,[109,205]),
    (16869300,[111,115]),
    (1989800,[111,128]),
    (20800,[111,132]),
    (1360700,[111,135]),
    (20800,[111,159]),
    (387000,[111,160]),
    (4976700,[111,186]),
    (712000,[111,189]),
    (4425700,[111,190]),
    (485500,[111,195]),
    (21677000,[111,196]),
    (39023400,[111,197]),
    (44601200,[111,199]),
    (36194200,[111,200]),
    (57172500,[111,201]),
    (16854400,[111,206]),
    (1663200,[111,207]),
    (240200,[111,211]),
    (32600,[112,149]),
    (8868500,[115,144]),
    (33000,[116,154]),
    (42000,[116,205]),
    (79000,[116,208]),
    (24157500,[118,149]),
    (21727000,[119,205]),
    (204217600,[120,173]),
    (240200,[120,178]),
    (159000,[120,205]),
    (1371200,[121,166]),
    (548800,[124,193]),
    (196100,[125,209]),
    (3952000,[126,145]),
    (20800,[126,156]),
    (594000,[126,178]),
    (39106400,[126,182]),
    (125898200,[126,190]),
    (2319100,[127,149]),
    (2179300,[128,209]),
    (294500,[128,210]),
    (32965900,[130,171]),
    (2934100,[133,178]),
    (18180200,[134,183]),
    (81042000,[135,205]),
    (93000,[138,171]),
    (67700,[138,187]),
    (4900,[139,141]),
    (20895800,[141,190]),
    (88064100,[141,192]),
    (74200,[141,196]),
    (133997200,[141,197]),
    (133452900,[141,199]),
    (15258600,[141,200]),
    (38783500,[141,201]),
    (172500,[141,216]),
    (88253200,[142,189]),
    (274000,[144,145]),
    (20828100,[144,183]),
    (87070700,[144,185]),
    (1681300,[144,196]),
    (41704200,[144,197]),
    (45065600,[144,199]),
    (37184600,[144,201]),
    (1182500,[144,212]),
    (8742400,[144,216]),
    (58000,[145,147]),
    (4052000,[145,149]),
    (287000,[145,150]),
    (13000,[145,169]),
    (391000,[145,205]),
    (1633000,[145,210]),
    (198100,[146,193]),
    (673200,[147,177]),
    (91832100,[147,191]),
    (1032200,[149,151]),
    (32600,[149,156]),
    (2565000,[149,179]),
    (2211100,[149,188]),
    (2453900,[149,195]),
    (64427300,[149,196]),
    (62429200,[149,197]),
    (56106400,[149,199]),
    (1463900,[149,201]),
    (7282600,[149,206]),
    (198100,[149,212]),
    (206301000,[149,217]),
    (35260600,[152,171]),
    (3535900,[154,171]),
    (10372000,[154,179]),
    (469200,[154,204]),
    (737700,[154,210]),
    (382800,[156,171]),
    (9500,[156,173]),
    (57800,[156,208]),
    (13140800,[158,210]),
    (4300,[163,205]),
    (67700,[164,183]),
    (6411800,[165,206]),
    (116428500,[166,191]),
    (123832900,[167,205]),
    (803000,[168,218]),
    (7672800,[169,205]),
    (49833700,[170,177]),
    (68032700,[170,209]),
    (258200,[170,214]),
    (165500,[171,171]),
    (108820300,[171,176]),
    (214383400,[171,184]),
    (87972600,[171,189]),
    (4358300,[171,205]),
    (437700,[171,208]),
    (3007500,[172,177]),
    (204556300,[172,183]),
    (1815500,[172,193]),
    (2429600,[173,184]),
    (214443100,[173,187]),
    (2555300,[173,209]),
    (5990700,[177,205]),
    (3882400,[177,206]),
    (37662900,[178,209]),
    (5304600,[179,205]),
    (55627100,[180,205]),
    (104046000,[183,189]),
    (668200,[183,193]),
    (63721600,[183,209]),
    (104061100,[184,187]),
    (52300,[184,189]),
    (711800,[184,191]),
    (1429800,[185,205]),
    (13718300,[186,193]),
    (15099900,[187,206]),
    (2766300,[187,208]),
    (77269000,[188,205]),
    (14846000,[188,218]),
    (16858800,[189,191]),
    (245100,[189,193]),
    (510700,[189,209]),
    (22923800,[190,209]),
    (5190900,[191,205]),
    (14421200,[192,205]),
    (8553900,[205,208]),
    (14895200,[205,219]),
    (3934100,[206,209]),
    (8117500,[208,208]),
    (57900,[208,211]),
    (1926000,[209,218]),
    (4266000,[187,220]),
    (47393100,[193,221]),
    (3076800,[193,222]),
    (71616900,[166,223]),
    (38900,[166,224]),
    (9846000,[193,225]),
    (6016300,[166,226]),
    (35000,[173,227]),
    (198879000,[193,228]),
    (87408100,[184,229]),
    (29340200,[184,230]),
    (200300,[193,231]),
    (68700,[187,232]),
    (319700,[184,233]),
    (16000,[174,234]),
    (174159000,[172,235]),
    (194000,[177,235]),
    (30300,[188,236]),
    (184900,[193,237]),
    (53501100,[187,238]),
    (728000,[172,239]),
    (30300,[193,239]),
    (3456300,[187,240]),
    (72016300,[187,241]),
    (73531900,[187,242])]⟩

theorem combination_checked : combination.check factors Stage76Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context25.given) : False := by
  have hi := Stage76Coordinates.initial_holds S ht hg
  have hf := Stage76Coordinates.final_holds S ht hg
  have hs := Context25.facts_hold S ht hg
  apply Combination.false_of_check hf ?_ combination_checked
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hg hi hf hs,
    factor1_nonneg S ht hg hi hf hs,
    factor2_nonneg S ht hg hi hf hs,
    factor3_nonneg S ht hg hi hf hs,
    factor4_nonneg S ht hg hi hf hs,
    factor5_nonneg S ht hg hi hf hs,
    factor6_nonneg S ht hg hi hf hs,
    factor7_nonneg S ht hg hi hf hs,
    factor8_nonneg S ht hg hi hf hs,
    factor9_nonneg S ht hg hi hf hs,
    factor10_nonneg S ht hg hi hf hs,
    factor11_nonneg S ht hg hi hf hs,
    factor12_nonneg S ht hg hi hf hs,
    factor13_nonneg S ht hg hi hf hs,
    factor14_nonneg S ht hg hi hf hs,
    factor15_nonneg S ht hg hi hf hs,
    factor16_nonneg S ht hg hi hf hs,
    factor17_nonneg S ht hg hi hf hs,
    factor18_nonneg S ht hg hi hf hs,
    factor19_nonneg S ht hg hi hf hs,
    factor20_nonneg S ht hg hi hf hs,
    factor21_nonneg S ht hg hi hf hs,
    factor22_nonneg S ht hg hi hf hs,
    factor23_nonneg S ht hg hi hf hs,
    factor24_nonneg S ht hg hi hf hs,
    factor25_nonneg S ht hg hi hf hs,
    factor26_nonneg S ht hg hi hf hs,
    factor27_nonneg S ht hg hi hf hs,
    factor28_nonneg S ht hg hi hf hs,
    factor29_nonneg S ht hg hi hf hs,
    factor30_nonneg S ht hg hi hf hs,
    factor31_nonneg S ht hg hi hf hs,
    factor32_nonneg S ht hg hi hf hs,
    factor33_nonneg S ht hg hi hf hs,
    factor34_nonneg S ht hg hi hf hs,
    factor35_nonneg S ht hg hi hf hs,
    factor36_nonneg S ht hg hi hf hs,
    factor37_nonneg S ht hg hi hf hs,
    factor38_nonneg S ht hg hi hf hs,
    factor39_nonneg S ht hg hi hf hs,
    factor40_nonneg S ht hg hi hf hs,
    factor41_nonneg S ht hg hi hf hs,
    factor42_nonneg S ht hg hi hf hs,
    factor43_nonneg S ht hg hi hf hs,
    factor44_nonneg S ht hg hi hf hs,
    factor45_nonneg S ht hg hi hf hs,
    factor46_nonneg S ht hg hi hf hs,
    factor47_nonneg S ht hg hi hf hs,
    factor48_nonneg S ht hg hi hf hs,
    factor49_nonneg S ht hg hi hf hs,
    factor50_nonneg S ht hg hi hf hs,
    factor51_nonneg S ht hg hi hf hs,
    factor52_nonneg S ht hg hi hf hs,
    factor53_nonneg S ht hg hi hf hs,
    factor54_nonneg S ht hg hi hf hs,
    factor55_nonneg S ht hg hi hf hs,
    factor56_nonneg S ht hg hi hf hs,
    factor57_nonneg S ht hg hi hf hs,
    factor58_nonneg S ht hg hi hf hs,
    factor59_nonneg S ht hg hi hf hs,
    factor60_nonneg S ht hg hi hf hs,
    factor61_nonneg S ht hg hi hf hs,
    factor62_nonneg S ht hg hi hf hs,
    factor63_nonneg S ht hg hi hf hs,
    factor64_nonneg S ht hg hi hf hs,
    factor65_nonneg S ht hg hi hf hs,
    factor66_nonneg S ht hg hi hf hs,
    factor67_nonneg S ht hg hi hf hs,
    factor68_nonneg S ht hg hi hf hs,
    factor69_nonneg S ht hg hi hf hs,
    factor70_nonneg S ht hg hi hf hs,
    factor71_nonneg S ht hg hi hf hs,
    factor72_nonneg S ht hg hi hf hs,
    factor73_nonneg S ht hg hi hf hs,
    factor74_nonneg S ht hg hi hf hs,
    factor75_nonneg S ht hg hi hf hs,
    factor76_nonneg S ht hg hi hf hs,
    factor77_nonneg S ht hg hi hf hs,
    factor78_nonneg S ht hg hi hf hs,
    factor79_nonneg S ht hg hi hf hs,
    factor80_nonneg S ht hg hi hf hs,
    factor81_nonneg S ht hg hi hf hs,
    factor82_nonneg S ht hg hi hf hs,
    factor83_nonneg S ht hg hi hf hs,
    factor84_nonneg S ht hg hi hf hs,
    factor85_nonneg S ht hg hi hf hs,
    factor86_nonneg S ht hg hi hf hs,
    factor87_nonneg S ht hg hi hf hs,
    factor88_nonneg S ht hg hi hf hs,
    factor89_nonneg S ht hg hi hf hs,
    factor90_nonneg S ht hg hi hf hs,
    factor91_nonneg S ht hg hi hf hs,
    factor92_nonneg S ht hg hi hf hs,
    factor93_nonneg S ht hg hi hf hs,
    factor94_nonneg S ht hg hi hf hs,
    factor95_nonneg S ht hg hi hf hs,
    factor96_nonneg S ht hg hi hf hs,
    factor97_nonneg S ht hg hi hf hs,
    factor98_nonneg S ht hg hi hf hs,
    factor99_nonneg S ht hg hi hf hs,
    factor100_nonneg S ht hg hi hf hs,
    factor101_nonneg S ht hg hi hf hs,
    factor102_nonneg S ht hg hi hf hs,
    factor103_nonneg S ht hg hi hf hs,
    factor104_nonneg S ht hg hi hf hs,
    factor105_nonneg S ht hg hi hf hs,
    factor106_nonneg S ht hg hi hf hs,
    factor107_nonneg S ht hg hi hf hs,
    factor108_nonneg S ht hg hi hf hs,
    factor109_nonneg S ht hg hi hf hs,
    factor110_nonneg S ht hg hi hf hs,
    factor111_nonneg S ht hg hi hf hs,
    factor112_nonneg S ht hg hi hf hs,
    factor113_nonneg S ht hg hi hf hs,
    factor114_nonneg S ht hg hi hf hs,
    factor115_nonneg S ht hg hi hf hs,
    factor116_nonneg S ht hg hi hf hs,
    factor117_nonneg S ht hg hi hf hs,
    factor118_nonneg S ht hg hi hf hs,
    factor119_nonneg S ht hg hi hf hs,
    factor120_nonneg S ht hg hi hf hs,
    factor121_nonneg S ht hg hi hf hs,
    factor122_nonneg S ht hg hi hf hs,
    factor123_nonneg S ht hg hi hf hs,
    factor124_nonneg S ht hg hi hf hs,
    factor125_nonneg S ht hg hi hf hs,
    factor126_nonneg S ht hg hi hf hs,
    factor127_nonneg S ht hg hi hf hs,
    factor128_nonneg S ht hg hi hf hs,
    factor129_nonneg S ht hg hi hf hs,
    factor130_nonneg S ht hg hi hf hs,
    factor131_nonneg S ht hg hi hf hs,
    factor132_nonneg S ht hg hi hf hs,
    factor133_nonneg S ht hg hi hf hs,
    factor134_nonneg S ht hg hi hf hs,
    factor135_nonneg S ht hg hi hf hs,
    factor136_nonneg S ht hg hi hf hs,
    factor137_nonneg S ht hg hi hf hs,
    factor138_nonneg S ht hg hi hf hs,
    factor139_nonneg S ht hg hi hf hs,
    factor140_nonneg S ht hg hi hf hs,
    factor141_nonneg S ht hg hi hf hs,
    factor142_nonneg S ht hg hi hf hs,
    factor143_nonneg S ht hg hi hf hs,
    factor144_nonneg S ht hg hi hf hs,
    factor145_nonneg S ht hg hi hf hs,
    factor146_nonneg S ht hg hi hf hs,
    factor147_nonneg S ht hg hi hf hs,
    factor148_nonneg S ht hg hi hf hs,
    factor149_nonneg S ht hg hi hf hs,
    factor150_nonneg S ht hg hi hf hs,
    factor151_nonneg S ht hg hi hf hs,
    factor152_nonneg S ht hg hi hf hs,
    factor153_nonneg S ht hg hi hf hs,
    factor154_nonneg S ht hg hi hf hs,
    factor155_nonneg S ht hg hi hf hs,
    factor156_nonneg S ht hg hi hf hs,
    factor157_nonneg S ht hg hi hf hs,
    factor158_nonneg S ht hg hi hf hs,
    factor159_nonneg S ht hg hi hf hs,
    factor160_nonneg S ht hg hi hf hs,
    factor161_nonneg S ht hg hi hf hs,
    factor162_nonneg S ht hg hi hf hs,
    factor163_nonneg S ht hg hi hf hs,
    factor164_nonneg S ht hg hi hf hs,
    factor165_nonneg S ht hg hi hf hs,
    factor166_nonneg S ht hg hi hf hs,
    factor167_nonneg S ht hg hi hf hs,
    factor168_nonneg S ht hg hi hf hs,
    factor169_nonneg S ht hg hi hf hs,
    factor170_nonneg S ht hg hi hf hs,
    factor171_nonneg S ht hg hi hf hs,
    factor172_nonneg S ht hg hi hf hs,
    factor173_nonneg S ht hg hi hf hs,
    factor174_nonneg S ht hg hi hf hs,
    factor175_nonneg S ht hg hi hf hs,
    factor176_nonneg S ht hg hi hf hs,
    factor177_nonneg S ht hg hi hf hs,
    factor178_nonneg S ht hg hi hf hs,
    factor179_nonneg S ht hg hi hf hs,
    factor180_nonneg S ht hg hi hf hs,
    factor181_nonneg S ht hg hi hf hs,
    factor182_nonneg S ht hg hi hf hs,
    factor183_nonneg S ht hg hi hf hs,
    factor184_nonneg S ht hg hi hf hs,
    factor185_nonneg S ht hg hi hf hs,
    factor186_nonneg S ht hg hi hf hs,
    factor187_nonneg S ht hg hi hf hs,
    factor188_nonneg S ht hg hi hf hs,
    factor189_nonneg S ht hg hi hf hs,
    factor190_nonneg S ht hg hi hf hs,
    factor191_nonneg S ht hg hi hf hs,
    factor192_nonneg S ht hg hi hf hs,
    factor193_nonneg S ht hg hi hf hs,
    factor194_nonneg S ht hg hi hf hs,
    factor195_nonneg S ht hg hi hf hs,
    factor196_nonneg S ht hg hi hf hs,
    factor197_nonneg S ht hg hi hf hs,
    factor198_nonneg S ht hg hi hf hs,
    factor199_nonneg S ht hg hi hf hs,
    factor200_nonneg S ht hg hi hf hs,
    factor201_nonneg S ht hg hi hf hs,
    factor202_nonneg S ht hg hi hf hs,
    factor203_nonneg S ht hg hi hf hs,
    factor204_nonneg S ht hg hi hf hs,
    factor205_nonneg S ht hg hi hf hs,
    factor206_nonneg S ht hg hi hf hs,
    factor207_nonneg S ht hg hi hf hs,
    factor208_nonneg S ht hg hi hf hs,
    factor209_nonneg S ht hg hi hf hs,
    factor210_nonneg S ht hg hi hf hs,
    factor211_nonneg S ht hg hi hf hs,
    factor212_nonneg S ht hg hi hf hs,
    factor213_nonneg S ht hg hi hf hs,
    factor214_nonneg S ht hg hi hf hs,
    factor215_nonneg S ht hg hi hf hs,
    factor216_nonneg S ht hg hi hf hs,
    factor217_nonneg S ht hg hi hf hs,
    factor218_nonneg S ht hg hi hf hs,
    factor219_nonneg S ht hg hi hf hs,
    factor220_nonneg S ht hg hi hf hs,
    factor221_nonneg S ht hg hi hf hs,
    factor222_nonneg S ht hg hi hf hs,
    factor223_nonneg S ht hg hi hf hs,
    factor224_nonneg S ht hg hi hf hs,
    factor225_nonneg S ht hg hi hf hs,
    factor226_nonneg S ht hg hi hf hs,
    factor227_nonneg S ht hg hi hf hs,
    factor228_nonneg S ht hg hi hf hs,
    factor229_nonneg S ht hg hi hf hs,
    factor230_nonneg S ht hg hi hf hs,
    factor231_nonneg S ht hg hi hf hs,
    factor232_nonneg S ht hg hi hf hs,
    factor233_nonneg S ht hg hi hf hs,
    factor234_nonneg S ht hg hi hf hs,
    factor235_nonneg S ht hg hi hf hs,
    factor236_nonneg S ht hg hi hf hs,
    factor237_nonneg S ht hg hi hf hs,
    factor238_nonneg S ht hg hi hf hs,
    factor239_nonneg S ht hg hi hf hs,
    factor240_nonneg S ht hg hi hf hs,
    factor241_nonneg S ht hg hi hf hs,
    factor242_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage76Weighted
