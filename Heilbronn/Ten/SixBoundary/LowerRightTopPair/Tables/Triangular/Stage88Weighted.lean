module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage88Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage88Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 88 of the triangular catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage88Weighted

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

theorem earlier88 (hg : AllHold (SFact.Holds W) Context30.given) :
    AllHold (SFact.Holds W) Context30.given := by
  have he : Context30.given.all (Context30.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage88Areas.bound0 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((371131151631/1000000000000),[]),
    ((1),[0,1]),
    ((-1),[0,2])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage88Areas.bound1 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor1,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor2 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-93/1000),[])]
theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage88Areas.bound2 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor2,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor3 : Polynomial := [((572230781/1000000000),[]),
    ((-1),[1,3]),
    ((1),[0,1]),
    ((-1),[0])]
theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage88Areas.bound3 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor3,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor4 : Polynomial := [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4]),
    ((-93/1000),[])]
theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage88Areas.bound4 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((437251704299/1000000000000),[]),
    ((-1),[1]),
    ((1),[0,1]),
    ((-1),[0,4])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage88Areas.bound5 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor5,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor6 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage88Areas.bound6 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor6,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor7 : Polynomial := [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage88Areas.bound8 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor7,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor8 : Polynomial := [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8]),
    ((-93/1000),[])]
theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage88Areas.bound10 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10]),
    ((-19751/200000),[])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage88Areas.bound12 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((681224179/1000000000),[]),
    ((-1),[1,11]),
    ((1),[0,1]),
    ((-1),[0,10])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage88Areas.bound13 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((277227/500000),[]),
    ((-1),[1,13]),
    ((1),[0,1]),
    ((-1),[0,12])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage88Areas.bound15 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0]),
    ((-14833/125000),[])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage88Areas.bound16 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4]),
    ((-279/1000),[])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage88Areas.bound18 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((1240599377/1562500000),[]),
    ((-1),[2]),
    ((1),[0,2]),
    ((-1),[0,4])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage88Areas.bound19 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-306273/1000000),[])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage88Areas.bound20 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((145447813/200000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage88Areas.bound21 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor16,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor17 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage88Areas.bound22 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor17,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor18 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-93/1000),[])]
theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage88Areas.bound24 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((124101364811/250000000000),[]),
    ((-1),[2,9]),
    ((1),[0,2]),
    ((-1),[0,8])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage88Areas.bound25 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10]),
    ((-189927/500000),[])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage88Areas.bound26 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((7349227241/8000000000),[]),
    ((-1),[2,11]),
    ((1),[0,2]),
    ((-1),[0,10])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage88Areas.bound27 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((1),[2,13]),
    ((-1),[0,2]),
    ((1),[0,12]),
    ((-96927/500000),[])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage88Areas.bound28 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((-39661734657/250000000000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage88Areas.bound31 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((1),[5]),
    ((-1),[0]),
    ((-306273/1000000),[])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage88Areas.bound32 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((21803/25000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage88Areas.bound33 S ht (earlier88 hg)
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
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage88Areas.bound34 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((115896355593/250000000000),[]),
    ((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage88Areas.bound35 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-11879/125000),[])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage88Areas.bound36 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((140683831857/200000000000),[]),
    ((-1),[11]),
    ((1),[0]),
    ((1),[3,10]),
    ((-1),[0,10])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage88Areas.bound39 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage88Areas.bound42 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((11379661593/25000000000),[]),
    ((-1),[4,5]),
    ((1),[0,4])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage88Areas.bound43 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8]),
    ((-316181/1000000),[])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage88Areas.bound46 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((21803/25000),[]),
    ((1),[4,9]),
    ((-1),[0,4]),
    ((-1),[8]),
    ((1),[0,8])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage88Areas.bound47 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-42951/125000),[])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage88Areas.bound48 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((100863397593/125000000000),[]),
    ((1),[4,11]),
    ((-1),[0,4]),
    ((-1),[10]),
    ((1),[0,10])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage88Areas.bound49 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-120273/1000000),[])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage88Areas.bound52 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((9672312269/25000000000),[]),
    ((-1),[5,6]),
    ((1),[0,6])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage88Areas.bound53 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((1),[5,10]),
    ((-1),[0,10]),
    ((-39177/125000),[])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage88Areas.bound56 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((21803/25000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage88Areas.bound57 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage88Areas.bound62 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((49887300343/125000000000),[]),
    ((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage88Areas.bound63 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((-1),[6,13]),
    ((1),[0,6]),
    ((1),[7,12]),
    ((-1),[0,12]),
    ((-93/1000),[])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage88Areas.bound64 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((-1),[10,13]),
    ((1),[0,10]),
    ((1),[11,12]),
    ((-1),[0,12]),
    ((-93/1000),[])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage88Areas.bound70 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((1),[2,3]),
    ((-1),[1,3]),
    ((-129731/1000000),[])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage88Areas.bound72 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((250060402911/500000000000),[]),
    ((-1),[2,3]),
    ((1),[1,3])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage88Areas.bound73 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((727239/1000000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage88Areas.bound75 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((727239/1000000),[]),
    ((-1),[2,5]),
    ((1),[1,5])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage88Areas.bound77 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-40793/250000),[])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage88Areas.bound78 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((94405076307/200000000000),[]),
    ((-1),[2,7]),
    ((1),[1,7])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage88Areas.bound79 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage88Areas.bound80 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((1),[2,11]),
    ((-1),[1,11]),
    ((-403753/1000000),[])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage88Areas.bound82 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((727239/1000000),[]),
    ((-1),[2,11]),
    ((1),[1,11])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage88Areas.bound83 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((1),[2,13]),
    ((-1),[1,13]),
    ((-217753/1000000),[])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage88Areas.bound84 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((541239/1000000),[]),
    ((-1),[2,13]),
    ((1),[1,13])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage88Areas.bound85 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((155019/250000),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage88Areas.bound86 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((-26659/250000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage88Areas.bound87 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-84237/250000),[])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage88Areas.bound88 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((120837170491/125000000000),[]),
    ((-1),[5]),
    ((1),[1,5]),
    ((-1),[1,3])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage88Areas.bound89 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-37737/250000),[])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage88Areas.bound90 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3]),
    ((-789/8000),[])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage88Areas.bound92 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((62515155969/125000000000),[]),
    ((1),[9]),
    ((-1),[1,9]),
    ((-1),[3,8]),
    ((1),[1,3])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage88Areas.bound93 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3]),
    ((-4826/15625),[])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage88Areas.bound94 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((694294634193/1000000000000),[]),
    ((-1),[11]),
    ((1),[1,11]),
    ((1),[3,10]),
    ((-1),[1,3])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage88Areas.bound95 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3]),
    ((-7679/62500),[])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage88Areas.bound96 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((500131/1000000),[]),
    ((-1),[13]),
    ((1),[1,13]),
    ((1),[3,12]),
    ((-1),[1,3])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage88Areas.bound97 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage88Areas.bound98 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((521931/1000000),[]),
    ((-1),[4,5]),
    ((1),[1,5]),
    ((-1),[1])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage88Areas.bound99 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage88Areas.bound100 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1]),
    ((-383753/1000000),[])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage88Areas.bound102 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((223341/250000),[]),
    ((1),[4,9]),
    ((-1),[1,9]),
    ((-1),[8]),
    ((1),[1])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage88Areas.bound103 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-348093/1000000),[])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage88Areas.bound104 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((223341/250000),[]),
    ((1),[4,11]),
    ((-1),[1,11]),
    ((-1),[10]),
    ((1),[1])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage88Areas.bound105 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage88Areas.bound108 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((20310034767/50000000000),[]),
    ((-1),[1,7]),
    ((-1),[5,6]),
    ((1),[1,5])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage88Areas.bound109 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-72657/250000),[])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage88Areas.bound112 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7]),
    ((-19497/200000),[])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage88Areas.bound118 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((114381063/200000000),[]),
    ((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage88Areas.bound119 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((20805713407/25000000000),[]),
    ((-1),[8,11]),
    ((1),[1,11]),
    ((1),[9,10]),
    ((-1),[1,9])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage88Areas.bound123 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9]),
    ((-50227/250000),[])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage88Areas.bound124 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((151871/250000),[]),
    ((-1),[8,13]),
    ((1),[1,13]),
    ((1),[9,12]),
    ((-1),[1,9])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage88Areas.bound125 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((-1),[10,13]),
    ((1),[1,13]),
    ((1),[11,12]),
    ((-1),[1,11]),
    ((-93/1000),[])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage88Areas.bound126 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((171571/200000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage88Areas.bound128 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((-15162643571/62500000000),[]),
    ((1),[2]),
    ((1),[3,4]),
    ((-1),[2,3])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage88Areas.bound129 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3]),
    ((-5669/40000),[])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage88Areas.bound130 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((103841383349/125000000000),[]),
    ((-1),[5]),
    ((1),[2,5]),
    ((-1),[2,3])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage88Areas.bound131 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((1),[7]),
    ((-1),[2,7]),
    ((-1),[3,6]),
    ((1),[2,3]),
    ((-43757/250000),[])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage88Areas.bound132 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage88Areas.bound134 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-95157/1000000),[])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage88Areas.bound136 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((440215175497/1000000000000),[]),
    ((-1),[11]),
    ((1),[2,11]),
    ((1),[3,10]),
    ((-1),[2,3])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage88Areas.bound137 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((1),[13]),
    ((-1),[2,13]),
    ((-1),[3,12]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage88Areas.bound138 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((1),[4,5]),
    ((-1),[2,5]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage88Areas.bound140 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((39444813437/62500000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage88Areas.bound141 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((1),[4,7]),
    ((-1),[2,7]),
    ((-1),[6]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage88Areas.bound142 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((-1),[4,9]),
    ((1),[2,9]),
    ((1),[8]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage88Areas.bound144 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-289881/1000000),[])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage88Areas.bound146 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-103881/1000000),[])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage88Areas.bound148 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage88Areas.bound150 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((1126051279/1562500000),[]),
    ((-1),[2,9]),
    ((-1),[5,8]),
    ((1),[2,5])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage88Areas.bound153 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-329959/1000000),[])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage88Areas.bound154 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((1),[]),
    ((-1),[2,11]),
    ((-1),[5,10]),
    ((1),[2,5])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage88Areas.bound155 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((-1),[6,9]),
    ((1),[2,9]),
    ((1),[7,8]),
    ((-1),[2,7]),
    ((-93/1000),[])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage88Areas.bound158 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-337189/1000000),[])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage88Areas.bound160 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((1187303877/1600000000),[]),
    ((1),[6,11]),
    ((-1),[2,11]),
    ((-1),[7,10]),
    ((1),[2,7])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage88Areas.bound161 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor103,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor104 : Polynomial := [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage88Areas.bound164 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage88Areas.bound166 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor105,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor106 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-93/1000),[])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage88Areas.bound168 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((907/1000),[])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage88Areas.bound170 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((1),[4,7]),
    ((-1),[3,4]),
    ((-1),[7]),
    ((-1),[6]),
    ((108003/125000),[]),
    ((1),[3,6])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage88Areas.bound172 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((-113534611111/250000000000),[]),
    ((-1),[4,7]),
    ((1),[3,4]),
    ((1),[7]),
    ((1),[6]),
    ((-1),[3,6])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage88Areas.bound173 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor109,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor110 : Polynomial := [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((907/1000),[]),
    ((1),[3,8])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage88Areas.bound174 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((-212838366977/500000000000),[]),
    ((-1),[4,9]),
    ((1),[3,4]),
    ((1),[9]),
    ((1),[8]),
    ((-1),[3,8])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage88Areas.bound175 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor111,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor112 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage88Areas.bound176 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((380341137577/250000000000),[]),
    ((1),[4,11]),
    ((-1),[3,4]),
    ((-1),[11]),
    ((-1),[10]),
    ((1),[3,10])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage88Areas.bound177 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor113,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor114 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]
theorem factor114_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage88Areas.bound178 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6]),
    ((-93/1000),[])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage88Areas.bound180 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((72647784741/125000000000),[]),
    ((1),[7]),
    ((1),[5,6]),
    ((-1),[5]),
    ((-1),[3,6])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage88Areas.bound181 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((317010009147/500000000000),[]),
    ((1),[9]),
    ((1),[5,8]),
    ((-1),[5]),
    ((-1),[3,8])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage88Areas.bound183 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10]),
    ((-279/1000),[])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage88Areas.bound184 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((1),[13]),
    ((1),[5,12]),
    ((-1),[5]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage88Areas.bound186 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10]),
    ((-141713/500000),[])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage88Areas.bound190 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((15374359039/31250000000),[]),
    ((1),[6,11]),
    ((-1),[3,6]),
    ((-1),[11]),
    ((-1),[7,10]),
    ((1),[7]),
    ((1),[3,10])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage88Areas.bound191 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((-1),[6,13]),
    ((1),[3,6]),
    ((1),[13]),
    ((1),[7,12]),
    ((-1),[7]),
    ((-1),[3,12]),
    ((-48713/500000),[])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage88Areas.bound192 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor122,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor123 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage88Areas.bound194 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((-1),[8,13]),
    ((1),[3,8]),
    ((1),[13]),
    ((1),[9,12]),
    ((-1),[9]),
    ((-1),[3,12]),
    ((-93719/1000000),[])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage88Areas.bound196 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage88Areas.bound198 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6]),
    ((-93/1000),[])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor126.eval phys := by
  have he := Stage88Areas.bound200 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor126,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor127 : Polynomial := [((311259609481/500000000000),[]),
    ((1),[4,9]),
    ((1),[5,8]),
    ((-1),[4,5]),
    ((-1),[8])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor127.eval phys := by
  have he := Stage88Areas.bound203 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor127,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor128 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor128.eval phys := by
  have he := Stage88Areas.bound204 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor128,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor129 : Polynomial := [((21280003101/62500000000),[]),
    ((1),[4,11]),
    ((1),[5,10]),
    ((-1),[4,5]),
    ((-1),[10])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor129.eval phys := by
  have he := Stage88Areas.bound205 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor129,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor130 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor130.eval phys := by
  have he := Stage88Areas.bound206 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor130,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor131 : Polynomial := [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10]),
    ((-19701/125000),[])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor131.eval phys := by
  have he := Stage88Areas.bound210 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor131,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor132 : Polynomial := [((143726410389/250000000000),[]),
    ((-1),[6,11]),
    ((1),[6]),
    ((1),[4,11]),
    ((1),[7,10]),
    ((-1),[4,7]),
    ((-1),[10])]
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor132.eval phys := by
  have he := Stage88Areas.bound211 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor132,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor133 : Polynomial := [((1),[6,13]),
    ((-1),[6]),
    ((-1),[4,13]),
    ((-1),[7,12]),
    ((1),[4,7]),
    ((1),[12]),
    ((-31523/250000),[])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor133.eval phys := by
  have he := Stage88Areas.bound212 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor133,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor134 : Polynomial := [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10]),
    ((-287239/1000000),[])]
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor134.eval phys := by
  have he := Stage88Areas.bound214 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor134,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor135 : Polynomial := [((4869503823/6250000000),[]),
    ((-1),[8,11]),
    ((1),[8]),
    ((1),[4,11]),
    ((1),[9,10]),
    ((-1),[4,9]),
    ((-1),[10])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor135.eval phys := by
  have he := Stage88Areas.bound215 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor135,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor136 : Polynomial := [((1),[8,13]),
    ((-1),[8]),
    ((-1),[4,13]),
    ((-1),[9,12]),
    ((1),[4,9]),
    ((1),[12]),
    ((-101239/1000000),[])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor136.eval phys := by
  have he := Stage88Areas.bound216 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor136,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor137 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor137.eval phys := by
  have he := Stage88Areas.bound218 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor137,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor138 : Polynomial := [((67073/200000),[]),
    ((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor138.eval phys := by
  have he := Stage88Areas.bound219 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor138,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor139 : Polynomial := [((1),[6,9]),
    ((-1),[5,6]),
    ((-1),[7,8]),
    ((1),[5,8]),
    ((-93/1000),[])]
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor139.eval phys := by
  have he := Stage88Areas.bound220 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor139,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor140 : Polynomial := [((1),[6,11]),
    ((-1),[5,6]),
    ((-1),[7,10]),
    ((1),[5,10]),
    ((-100143/1000000),[])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor140.eval phys := by
  have he := Stage88Areas.bound222 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor140,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor141 : Polynomial := [((643529/1000000),[]),
    ((-1),[6,11]),
    ((1),[5,6]),
    ((1),[7,10]),
    ((-1),[5,10])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor141.eval phys := by
  have he := Stage88Areas.bound223 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor141,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor142 : Polynomial := [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10]),
    ((-319381/1000000),[])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor142.eval phys := by
  have he := Stage88Areas.bound226 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor142,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor143 : Polynomial := [((-1),[10,13]),
    ((1),[5,10]),
    ((1),[11,12]),
    ((-1),[5,12]),
    ((-93/1000),[])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor143.eval phys := by
  have he := Stage88Areas.bound230 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor143,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor144 : Polynomial := [((-1),[10,13]),
    ((1),[7,10]),
    ((1),[6,13]),
    ((1),[11,12]),
    ((-1),[6,11]),
    ((-1),[7,12]),
    ((-93/1000),[])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor144.eval phys := by
  have he := Stage88Areas.bound236 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor144,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor145 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-93/1000),[])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor145.eval phys := by
  have he := Stage88Areas.bound238 S ht (earlier88 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor145,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor146 : Polynomial := [((1),[0]),
    ((-3197/25000),[])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor146.eval phys := by
  have he : (((3197/25000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor146,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor147 : Polynomial := [((1),[1]),
    ((-26659/250000),[])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor147.eval phys := by
  have he : (((26659/250000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor147,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor148 : Polynomial := [((349/1000),[]),
    ((-1),[1])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor148.eval phys := by
  have he : phys 1 ≤ (((349/1000) : ℚ) : ℝ) := (hf 1).2
  norm_num [factor148,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor149 : Polynomial := [((1),[2]),
    ((-135501/250000),[])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor149.eval phys := by
  have he : (((135501/250000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor149,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor150 : Polynomial := [((6671/8000),[]),
    ((-1),[2])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor150.eval phys := by
  have he : phys 2 ≤ (((6671/8000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor150,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor151 : Polynomial := [((1),[3]),
    ((-416403/1000000),[])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor151.eval phys := by
  have he : (((416403/1000000) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor151,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor152 : Polynomial := [((343849/500000),[]),
    ((-1),[3])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor152.eval phys := by
  have he : phys 3 ≤ (((343849/500000) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor152,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor153 : Polynomial := [((1),[4]),
    ((-26659/250000),[])]
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor153.eval phys := by
  have he : (((26659/250000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor153,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor154 : Polynomial := [((1),[5]),
    ((-324991/500000),[])]
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor154.eval phys := by
  have he : (((324991/500000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor154,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor155 : Polynomial := [((1),[]),
    ((-1),[5])]
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor155.eval phys := by
  have he : phys 5 ≤ (((1) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor155,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor156 : Polynomial := [((1),[6]),
    ((-49909/250000),[])]
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor156.eval phys := by
  have he : (((49909/250000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor156,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor157 : Polynomial := [((443623/1000000),[]),
    ((-1),[6])]
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor157.eval phys := by
  have he : phys 6 ≤ (((443623/1000000) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor157,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor158 : Polynomial := [((1),[7]),
    ((-356471/1000000),[])]
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor158.eval phys := by
  have he : (((356471/1000000) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor158,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor159 : Polynomial := [((129813/200000),[]),
    ((-1),[7])]
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor159.eval phys := by
  have he : phys 7 ≤ (((129813/200000) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor159,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor160 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor160.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor160,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor161 : Polynomial := [((1),[9]),
    ((-3197/25000),[])]
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor161.eval phys := by
  have he : (((3197/25000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor161,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor162 : Polynomial := [((3029/6250),[]),
    ((-1),[9])]
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor162.eval phys := by
  have he : phys 9 ≤ (((3029/6250) : ℚ) : ℝ) := (hf 9).2
  norm_num [factor162,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor163 : Polynomial := [((1),[10]),
    ((-116941/200000),[])]
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor163.eval phys := by
  have he : (((116941/200000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor163,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor164 : Polynomial := [((1),[]),
    ((-1),[10])]
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor164.eval phys := by
  have he : phys 10 ≤ (((1) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor164,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor165 : Polynomial := [((1),[11]),
    ((-369713/500000),[])]
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor165.eval phys := by
  have he : (((369713/500000) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor165,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor166 : Polynomial := [((1),[]),
    ((-1),[11])]
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor166.eval phys := by
  have he : phys 11 ≤ (((1) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor166,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor167 : Polynomial := [((1),[12]),
    ((-498239/1000000),[])]
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor167.eval phys := by
  have he : (((498239/1000000) : ℚ) : ℝ) ≤ phys 12 := (hf 12).1
  norm_num [factor167,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor168 : Polynomial := [((210161/250000),[]),
    ((-1),[12])]
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor168.eval phys := by
  have he : phys 12 ≤ (((210161/250000) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor168,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor169 : Polynomial := [((1),[13]),
    ((-156151/250000),[])]
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor169.eval phys := by
  have he : (((156151/250000) : ℚ) : ℝ) ≤ phys 13 := (hf 13).1
  norm_num [factor169,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor170 : Polynomial := [((8959/10000),[]),
    ((-1),[13])]
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor170.eval phys := by
  have he : phys 13 ≤ (((8959/10000) : ℚ) : ℝ) := (hf 13).2
  norm_num [factor170,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor171 : Polynomial := Stage88Coordinates.factor0
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor171.eval phys := by
  exact Stage88Coordinates.factor0_nonneg S ht hi hs

def factor172 : Polynomial := Stage88Coordinates.factor1
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor172.eval phys := by
  exact Stage88Coordinates.factor1_nonneg S ht hi hs

def factor173 : Polynomial := Stage88Coordinates.factor2
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor173.eval phys := by
  exact Stage88Coordinates.factor2_nonneg S ht hi hs

def factor174 : Polynomial := Stage88Coordinates.factor3
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor174.eval phys := by
  exact Stage88Coordinates.factor3_nonneg S ht hi hs

def factor175 : Polynomial := Stage88Coordinates.factor4
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor175.eval phys := by
  exact Stage88Coordinates.factor4_nonneg S ht hi hs

def factor176 : Polynomial := Stage88Coordinates.factor5
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor176.eval phys := by
  exact Stage88Coordinates.factor5_nonneg S ht hi hs

def factor177 : Polynomial := Stage88Coordinates.factor6
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor177.eval phys := by
  exact Stage88Coordinates.factor6_nonneg S ht hi hs

def factor178 : Polynomial := Stage88Coordinates.factor7
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor178.eval phys := by
  exact Stage88Coordinates.factor7_nonneg S ht hi hs

def factor179 : Polynomial := Stage88Coordinates.factor8
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor179.eval phys := by
  exact Stage88Coordinates.factor8_nonneg S ht hi hs

def factor180 : Polynomial := Stage88Coordinates.factor9
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor180.eval phys := by
  exact Stage88Coordinates.factor9_nonneg S ht hi hs

def factor181 : Polynomial := Stage88Coordinates.factor10
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor181.eval phys := by
  exact Stage88Coordinates.factor10_nonneg S ht hi hs

def factor182 : Polynomial := Stage88Coordinates.factor11
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor182.eval phys := by
  exact Stage88Coordinates.factor11_nonneg S ht hi hs

def factor183 : Polynomial := Stage88Coordinates.factor12
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor183.eval phys := by
  exact Stage88Coordinates.factor12_nonneg S ht hi hs

def factor184 : Polynomial := Stage88Coordinates.factor13
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor184.eval phys := by
  exact Stage88Coordinates.factor13_nonneg S ht hi hs

def factor185 : Polynomial := Stage88Coordinates.factor14
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor185.eval phys := by
  exact Stage88Coordinates.factor14_nonneg S ht hi hs

def factor186 : Polynomial := Stage88Coordinates.factor15
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor186.eval phys := by
  exact Stage88Coordinates.factor15_nonneg S ht hi hs

def factor187 : Polynomial := Stage88Coordinates.factor16
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor187.eval phys := by
  exact Stage88Coordinates.factor16_nonneg S ht hi hs

def factor188 : Polynomial := Stage88Coordinates.factor17
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor188.eval phys := by
  exact Stage88Coordinates.factor17_nonneg S ht hi hs

def factor189 : Polynomial := Stage88Coordinates.factor18
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor189.eval phys := by
  exact Stage88Coordinates.factor18_nonneg S ht hi hs

def factor190 : Polynomial := Stage88Coordinates.factor19
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor190.eval phys := by
  exact Stage88Coordinates.factor19_nonneg S ht hi hs

def factor191 : Polynomial := Stage88Coordinates.factor20
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor191.eval phys := by
  exact Stage88Coordinates.factor20_nonneg S ht hi hs

def factor192 : Polynomial := Stage88Coordinates.factor21
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor192.eval phys := by
  exact Stage88Coordinates.factor21_nonneg S ht hi hs

def factor193 : Polynomial := Stage88Coordinates.factor22
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor193.eval phys := by
  exact Stage88Coordinates.factor22_nonneg S ht hi hs

def factor194 : Polynomial := Stage88Coordinates.factor23
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor194.eval phys := by
  exact Stage88Coordinates.factor23_nonneg S ht hi hs

def factor195 : Polynomial := Stage88Coordinates.factor24
theorem factor195_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor195.eval phys := by
  exact Stage88Coordinates.factor24_nonneg S ht hi hs

def factor196 : Polynomial := Stage88Coordinates.factor25
theorem factor196_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor196.eval phys := by
  exact Stage88Coordinates.factor25_nonneg S ht hi hs

def factor197 : Polynomial := Stage88Coordinates.factor26
theorem factor197_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor197.eval phys := by
  exact Stage88Coordinates.factor26_nonneg S ht hi hs

def factor198 : Polynomial := Stage88Coordinates.factor27
theorem factor198_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor198.eval phys := by
  exact Stage88Coordinates.factor27_nonneg S ht hi hs

def factor199 : Polynomial := Stage88Coordinates.factor28
theorem factor199_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor199.eval phys := by
  exact Stage88Coordinates.factor28_nonneg S ht hi hs

def factor200 : Polynomial := Stage88Coordinates.factor29
theorem factor200_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor200.eval phys := by
  exact Stage88Coordinates.factor29_nonneg S ht hi hs

def factor201 : Polynomial := Stage88Coordinates.factor30
theorem factor201_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor201.eval phys := by
  exact Stage88Coordinates.factor30_nonneg S ht hi hs

def factor202 : Polynomial := Stage88Coordinates.factor31
theorem factor202_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor202.eval phys := by
  exact Stage88Coordinates.factor31_nonneg S ht hi hs

def factor203 : Polynomial := Stage88Coordinates.factor32
theorem factor203_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor203.eval phys := by
  exact Stage88Coordinates.factor32_nonneg S ht hi hs

def factor204 : Polynomial := Stage88Coordinates.factor33
theorem factor204_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor204.eval phys := by
  exact Stage88Coordinates.factor33_nonneg S ht hi hs

def factor205 : Polynomial := Stage88Coordinates.factor34
theorem factor205_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor205.eval phys := by
  exact Stage88Coordinates.factor34_nonneg S ht hi hs

def factor206 : Polynomial := Stage88Coordinates.factor35
theorem factor206_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor206.eval phys := by
  exact Stage88Coordinates.factor35_nonneg S ht hi hs

def factor207 : Polynomial := Stage88Coordinates.factor36
theorem factor207_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor207.eval phys := by
  exact Stage88Coordinates.factor36_nonneg S ht hi hs

def factor208 : Polynomial := Stage88Coordinates.factor37
theorem factor208_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor208.eval phys := by
  exact Stage88Coordinates.factor37_nonneg S ht hi hs

def factor209 : Polynomial := Stage88Coordinates.factor38
theorem factor209_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor209.eval phys := by
  exact Stage88Coordinates.factor38_nonneg S ht hi hs

def factor210 : Polynomial := Stage88Coordinates.factor39
theorem factor210_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor210.eval phys := by
  exact Stage88Coordinates.factor39_nonneg S ht hi hs

def factor211 : Polynomial := Stage88Coordinates.factor40
theorem factor211_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor211.eval phys := by
  exact Stage88Coordinates.factor40_nonneg S ht hi hs

def factor212 : Polynomial := Stage88Coordinates.factor41
theorem factor212_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given)
    (hi : Box.Holds Stage88Coordinates.initial phys) (hf : Box.Holds Stage88Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context30.facts) : 0 ≤ factor212.eval phys := by
  exact Stage88Coordinates.factor41_nonneg S ht hi hs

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
    factor212]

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
    .physical 212], [(2262600,[0,23]),
    (43511900,[0,39]),
    (47381600,[0,40]),
    (3170600,[0,59]),
    (5872100,[0,76]),
    (4578400,[0,128]),
    (31792300,[0,151]),
    (3170600,[0,155]),
    (11572800,[0,185]),
    (4775400,[1,126]),
    (7635000,[2,7]),
    (697300,[2,40]),
    (224700,[2,81]),
    (3725000,[2,97]),
    (1616600,[2,128]),
    (2801100,[2,147]),
    (1180700,[3,123]),
    (3893900,[4,51]),
    (35688400,[4,97]),
    (53200,[4,102]),
    (1622700,[4,189]),
    (1631300,[4,190]),
    (3987300,[5,166]),
    (125900,[6,14]),
    (301300,[6,16]),
    (46954400,[6,21]),
    (9228700,[6,25]),
    (5288500,[6,27]),
    (1320700,[6,37]),
    (51521400,[6,41]),
    (5602300,[6,45]),
    (4554200,[6,46]),
    (2585100,[6,52]),
    (952600,[6,74]),
    (2585100,[6,77]),
    (3121700,[6,85]),
    (36560100,[6,103]),
    (682100,[6,108]),
    (28300,[6,117]),
    (83500,[6,118]),
    (8600,[6,134]),
    (533600,[6,140]),
    (28300,[6,142]),
    (30236700,[6,159]),
    (28300,[6,162]),
    (35878000,[6,163]),
    (81600,[6,170]),
    (11756200,[6,175]),
    (12127400,[6,176]),
    (2762000,[6,177]),
    (19103300,[6,178]),
    (2066400,[6,179]),
    (15988100,[6,192]),
    (225000,[7,11]),
    (15262000,[7,12]),
    (2388000,[7,13]),
    (29506000,[7,15]),
    (225000,[7,22]),
    (4061000,[7,45]),
    (953000,[7,57]),
    (1097000,[7,62]),
    (656000,[7,72]),
    (8728000,[7,85]),
    (1187000,[7,92]),
    (87791000,[7,99]),
    (358000,[7,129]),
    (664000,[7,132]),
    (664000,[7,140]),
    (337000,[7,160]),
    (630000,[7,163]),
    (167000,[7,170]),
    (3479000,[7,174]),
    (26340000,[7,175]),
    (14041000,[7,176]),
    (5952000,[7,178]),
    (57230000,[7,179]),
    (10946000,[7,185]),
    (3354000,[7,186]),
    (224700,[8,106]),
    (8600,[8,189]),
    (53517600,[9,97]),
    (511700,[9,189]),
    (1622700,[10,87]),
    (1986700,[12,126]),
    (8600,[16,87]),
    (2262600,[17,30]),
    (8600,[18,78]),
    (8600,[18,190]),
    (8600,[19,123]),
    (36444600,[20,126]),
    (125900,[23,26]),
    (697500,[23,107]),
    (21662600,[23,147]),
    (29593500,[24,68]),
    (70300,[25,30]),
    (2809500,[25,40]),
    (81600,[25,42]),
    (4085700,[25,50]),
    (99376300,[25,81]),
    (67994200,[25,87]),
    (94751600,[25,106]),
    (68358100,[25,114]),
    (16527900,[25,126]),
    (399300,[26,166]),
    (224700,[28,106]),
    (1217600,[29,87]),
    (264000,[29,97]),
    (3600,[29,160]),
    (2405100,[30,59]),
    (57400,[30,62]),
    (631300,[30,88]),
    (697500,[30,109]),
    (55600,[30,146]),
    (31978700,[30,158]),
    (4565500,[30,164]),
    (140100,[31,50]),
    (5202400,[31,97]),
    (697500,[31,126]),
    (8600,[32,50]),
    (688700,[33,63]),
    (38800,[33,147]),
    (8600,[34,161]),
    (157300,[35,50]),
    (1622700,[35,87]),
    (34248700,[36,51]),
    (663900,[36,68]),
    (6508100,[36,150]),
    (337400,[36,160]),
    (4286000,[37,128]),
    (36532000,[38,68]),
    (28300,[38,161]),
    (1060300,[39,50]),
    (140600,[39,126]),
    (697300,[40,44]),
    (34521000,[40,66]),
    (663900,[40,73]),
    (2064300,[40,91]),
    (22124500,[40,151]),
    (69400,[40,169]),
    (13110500,[40,171]),
    (19339200,[40,172]),
    (16489700,[40,174]),
    (1667300,[40,180]),
    (4565500,[40,181]),
    (7227600,[40,182]),
    (403300,[42,146]),
    (566500,[42,151]),
    (69400,[42,166]),
    (179400,[43,146]),
    (676700,[44,128]),
    (64840400,[44,166]),
    (875400,[44,190]),
    (737600,[45,87]),
    (2245500,[45,126]),
    (439500,[46,68]),
    (89919300,[46,81]),
    (5623400,[46,114]),
    (33499600,[46,125]),
    (12404600,[46,126]),
    (5774800,[47,87]),
    (1948700,[47,97]),
    (6487300,[47,181]),
    (433300,[48,123]),
    (394200,[48,128]),
    (224700,[49,81]),
    (433300,[49,87]),
    (1180900,[50,52]),
    (680300,[50,92]),
    (86800,[50,96]),
    (1217600,[50,98]),
    (433300,[50,103]),
    (393200,[50,113]),
    (1209000,[50,117]),
    (8600,[50,127]),
    (10684900,[50,138]),
    (315900,[50,157]),
    (136675100,[50,164]),
    (1156300,[50,167]),
    (146022800,[50,169]),
    (969100,[50,174]),
    (47433600,[50,175]),
    (5257800,[50,176]),
    (1636800,[50,178]),
    (2331200,[50,183]),
    (737600,[50,186]),
    (1122200,[50,190]),
    (36800,[50,193]),
    (2429800,[51,56]),
    (224700,[52,125]),
    (1408700,[52,126]),
    (433300,[52,139]),
    (224700,[52,144]),
    (3839700,[52,161]),
    (2961300,[53,56]),
    (502268200,[54,125]),
    (5756300,[54,146]),
    (78106000,[54,161]),
    (17879800,[55,106]),
    (2799900,[56,68]),
    (7838500,[56,114]),
    (3472200,[56,119]),
    (5351500,[56,125]),
    (3472200,[56,130]),
    (2773200,[56,145]),
    (20507700,[56,155]),
    (1504700,[56,190]),
    (36900,[58,123]),
    (1493600,[60,128]),
    (1180900,[61,81]),
    (1130700,[61,87]),
    (2223000,[62,147]),
    (136671100,[63,160]),
    (15856200,[63,185]),
    (16604700,[63,186]),
    (511700,[64,87]),
    (502268200,[64,106]),
    (4366900,[65,185]),
    (1369800,[66,68]),
    (8600,[66,160]),
    (23116900,[66,189]),
    (23108300,[66,190]),
    (16900200,[67,87]),
    (433300,[67,123]),
    (1305900,[67,166]),
    (663900,[68,115]),
    (663900,[68,121]),
    (43843300,[68,151]),
    (3132500,[68,153]),
    (149300,[68,166]),
    (8989500,[68,182]),
    (9279300,[69,106]),
    (65595500,[70,170]),
    (30473500,[71,97]),
    (4358500,[71,161]),
    (2006600,[72,107]),
    (645400,[74,128]),
    (913100,[74,166]),
    (4769100,[75,97]),
    (645400,[75,126]),
    (663900,[76,126]),
    (42175900,[78,146]),
    (1043900,[79,87]),
    (8190800,[80,150]),
    (1130700,[80,189]),
    (502268200,[81,90]),
    (16561000,[81,92]),
    (10684900,[81,94]),
    (86800,[81,111]),
    (224700,[81,118]),
    (224700,[81,141]),
    (16442500,[81,173]),
    (105561200,[81,175]),
    (99682600,[81,176]),
    (121952000,[81,177]),
    (1112900,[81,179]),
    (16561000,[81,183]),
    (1107500,[81,187]),
    (28700,[81,192]),
    (133400,[81,193]),
    (8037900,[82,123]),
    (5351500,[83,124]),
    (17611800,[84,128]),
    (125900,[86,107]),
    (120600,[87,89]),
    (7710200,[87,92]),
    (1493600,[87,99]),
    (86800,[87,105]),
    (174400,[87,116]),
    (135088000,[87,163]),
    (155283200,[87,165]),
    (964100,[87,168]),
    (74138900,[87,170]),
    (25858800,[87,175]),
    (66123600,[87,176]),
    (44321700,[87,177]),
    (19358300,[87,178]),
    (210007900,[87,179]),
    (129200,[87,186]),
    (1130700,[87,189]),
    (315900,[87,192]),
    (133456100,[88,161]),
    (23460910,[88,195]),
    (2867600,[90,161]),
    (109566600,[90,166]),
    (86800,[92,106]),
    (11310700,[92,114]),
    (60800,[93,107]),
    (10199000,[93,147]),
    (8124700,[94,125]),
    (837900,[95,126]),
    (1585200,[97,163]),
    (81600,[97,169]),
    (1831400,[97,172]),
    (818400,[97,175]),
    (16784200,[97,178]),
    (2382000,[97,182]),
    (433300,[97,183]),
    (1909800,[97,184]),
    (654000,[100,184]),
    (315900,[101,147]),
    (15473900,[102,181]),
    (27828000,[104,147]),
    (19172600,[105,153]),
    (6632300,[106,110]),
    (224700,[106,118]),
    (224700,[106,141]),
    (237965200,[106,172]),
    (722800,[106,174]),
    (100687800,[106,175]),
    (95057900,[106,176]),
    (55652900,[106,177]),
    (2730200,[106,178]),
    (86800,[106,183]),
    (9687600,[106,188]),
    (28700,[106,192]),
    (2429500,[107,151]),
    (12661400,[107,164]),
    (1309100,[108,128]),
    (471200,[112,126]),
    (24492500,[112,150]),
    (765100,[112,156]),
    (7722900,[112,189]),
    (2086400,[112,190]),
    (19172600,[114,164]),
    (23785800,[114,172]),
    (104661100,[114,174]),
    (68924500,[114,175]),
    (68358100,[114,176]),
    (11310700,[114,183]),
    (6532400,[114,185]),
    (18135700,[114,187]),
    (9633000,[114,188]),
    (33900,[114,193]),
    (535200,[115,128]),
    (352700,[115,160]),
    (174400,[115,189]),
    (174400,[115,190]),
    (192700,[118,126]),
    (407500,[118,151]),
    (81600,[119,158]),
    (20900,[119,164]),
    (598500,[120,153]),
    (1300700,[122,147]),
    (2355500,[123,165]),
    (19193500,[123,167]),
    (65650000,[123,169]),
    (176155400,[123,172]),
    (10684900,[123,174]),
    (38136200,[123,175]),
    (104740600,[123,177]),
    (3366600,[123,178]),
    (4039600,[123,180]),
    (433300,[123,183]),
    (1162400,[123,185]),
    (4474100,[123,186]),
    (1130700,[124,190]),
    (77284400,[125,150]),
    (64100,[125,158]),
    (8124700,[125,185]),
    (20165000,[126,163]),
    (11065800,[126,174]),
    (21803900,[126,175]),
    (16790900,[126,176]),
    (6464300,[126,178]),
    (4200800,[126,179]),
    (3331900,[126,186]),
    (15300,[126,187]),
    (14594900,[128,149]),
    (3132500,[128,153]),
    (18147000,[128,155]),
    (20723600,[128,157]),
    (20900,[128,168]),
    (13995500,[128,174]),
    (23078400,[128,182]),
    (697500,[128,183]),
    (8600,[128,188]),
    (1102700,[128,191]),
    (81600,[130,146]),
    (1839500,[131,146]),
    (43499200,[131,151]),
    (484900,[133,146]),
    (19193500,[135,168]),
    (6765400,[136,151]),
    (2773200,[136,185]),
    (41239200,[137,151]),
    (1107500,[137,160]),
    (55962500,[137,161]),
    (8124700,[137,189]),
    (8124700,[137,190]),
    (9920600,[143,151]),
    (432300,[144,151]),
    (9154900,[145,147]),
    (948600,[146,160]),
    (241500,[146,186]),
    (3600,[146,190]),
    (125900,[146,191]),
    (104530,[146,195]),
    (94771400,[147,155]),
    (16934200,[147,168]),
    (33944800,[147,185]),
    (16311200,[147,186]),
    (7358600,[147,189]),
    (42534800,[148,166]),
    (7508300,[149,190]),
    (238486700,[150,161]),
    (3759400,[150,181]),
    (50097800,[150,184]),
    (120100,[150,187]),
    (222108200,[151,160]),
    (27742800,[151,186]),
    (21130500,[152,161]),
    (29384400,[152,181]),
    (32962500,[153,155]),
    (955700,[153,190]),
    (1907500,[154,189]),
    (1907500,[154,190]),
    (24900,[155,155]),
    (746300,[156,185]),
    (36800,[159,190]),
    (5094800,[161,166]),
    (14009200,[161,170]),
    (32900,[161,191]),
    (33072600,[163,166]),
    (56215900,[163,185]),
    (1587100,[163,190]),
    (5005100,[164,181]),
    (33072600,[164,195]),
    (185407400,[166,168]),
    (5297500,[166,180]),
    (1307400,[166,182]),
    (651900,[166,183]),
    (9409700,[166,184]),
    (225000,[169,194]),
    (29128100,[170,190]),
    (6486000,[181,181]),
    (8339500,[181,184]),
    (36500,[181,187]),
    (313000,[181,191]),
    (36345320,[181,195]),
    (18551300,[182,185]),
    (4169800,[186,186]),
    (7686600,[166,196]),
    (55390900,[166,197]),
    (14670900,[166,198]),
    (418300,[166,199]),
    (48198700,[166,200]),
    (27943200,[166,201]),
    (9658300,[166,202]),
    (13725400,[166,203]),
    (36100,[166,204]),
    (462000,[166,205]),
    (117177700,[152,206]),
    (72035900,[161,206]),
    (9099200,[151,207]),
    (88700,[166,208]),
    (85637300,[166,209]),
    (3890600,[147,210]),
    (131100,[151,211]),
    (20400,[153,212])]⟩

theorem combination_checked : combination.check factors Stage88Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context30.given) : False := by
  have hi := Stage88Coordinates.initial_holds S ht hg
  have hf := Stage88Coordinates.final_holds S ht hg
  have hs := Context30.facts_hold S ht hg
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
    factor212_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage88Weighted
