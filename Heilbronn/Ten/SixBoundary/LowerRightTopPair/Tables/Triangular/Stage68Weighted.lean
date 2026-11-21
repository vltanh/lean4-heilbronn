module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage68Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage68Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 68 of the triangular catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage68Weighted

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

theorem earlier68 (hg : AllHold (SFact.Holds W) Context23.given) :
    AllHold (SFact.Holds W) Context23.given := by
  have he : Context23.given.all (Context23.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage68Areas.bound0 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-5781/50000),[])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage68Areas.bound2 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor1,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor2 : Polynomial := [((657069101/1000000000),[]),
    ((-1),[1,3]),
    ((1),[0,1]),
    ((-1),[0])]
theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage68Areas.bound3 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor2,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor3 : Polynomial := [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4]),
    ((-93/1000),[])]
theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage68Areas.bound4 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor3,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor4 : Polynomial := [((459788072219/1000000000000),[]),
    ((-1),[1]),
    ((1),[0,1]),
    ((-1),[0,4])]
theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage68Areas.bound5 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage68Areas.bound6 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor5,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor6 : Polynomial := [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage68Areas.bound8 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor6,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor7 : Polynomial := [((43176515059/125000000000),[]),
    ((-1),[1,7]),
    ((1),[0,1]),
    ((-1),[0,6])]
theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage68Areas.bound9 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor7,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor8 : Polynomial := [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10]),
    ((-337189/1000000),[])]
theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage68Areas.bound12 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((766062499/1000000000),[]),
    ((-1),[1,11]),
    ((1),[0,1]),
    ((-1),[0,10])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage68Areas.bound13 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12]),
    ((-151189/1000000),[])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage68Areas.bound14 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((580063/1000000),[]),
    ((-1),[1,13]),
    ((1),[0,1]),
    ((-1),[0,12])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage68Areas.bound15 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0]),
    ((-67251/500000),[])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage68Areas.bound16 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((5439055879/8000000000),[]),
    ((-1),[2,3]),
    ((1),[0,2]),
    ((-1),[0])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage68Areas.bound17 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4]),
    ((-279/1000),[])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage68Areas.bound18 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((1240599377/1562500000),[]),
    ((-1),[2]),
    ((1),[0,2]),
    ((-1),[0,4])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage68Areas.bound19 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-279/1000),[])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage68Areas.bound20 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor16,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor17 : Polynomial := [((145447813/200000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage68Areas.bound21 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor17,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor18 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage68Areas.bound22 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-93/1000),[])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage68Areas.bound24 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10]),
    ((-196127/500000),[])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage68Areas.bound26 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((7522422521/8000000000),[]),
    ((-1),[2,11]),
    ((1),[0,2]),
    ((-1),[0,10])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage68Areas.bound27 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((1),[2,13]),
    ((-1),[0,2]),
    ((1),[0,12]),
    ((-103127/500000),[])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage68Areas.bound28 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((175177/250000),[]),
    ((-1),[2,13]),
    ((1),[0,2]),
    ((-1),[0,12])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage68Areas.bound29 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((85819/125000),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage68Areas.bound30 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((-39661734657/250000000000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage68Areas.bound31 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((21803/25000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage68Areas.bound33 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage68Areas.bound34 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((279909/500000),[]),
    ((1),[9]),
    ((-1),[0]),
    ((-1),[3,8]),
    ((1),[0,8])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage68Areas.bound37 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10]),
    ((-297147/1000000),[])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage68Areas.bound38 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12]),
    ((-111147/1000000),[])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage68Areas.bound40 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage68Areas.bound42 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((11379661593/25000000000),[]),
    ((-1),[4,5]),
    ((1),[0,4])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage68Areas.bound43 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6]),
    ((-93/1000),[])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage68Areas.bound44 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8]),
    ((-306273/1000000),[])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage68Areas.bound46 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-5263/15625),[])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage68Areas.bound48 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((8080504253/10000000000),[]),
    ((1),[4,11]),
    ((-1),[0,4]),
    ((-1),[10]),
    ((1),[0,10])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage68Areas.bound49 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-153903/500000),[])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage68Areas.bound50 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((26707/40000),[]),
    ((1),[4,13]),
    ((-1),[0,4]),
    ((-1),[12]),
    ((1),[0,12])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage68Areas.bound51 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage68Areas.bound52 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((1),[5,10]),
    ((-1),[0,10]),
    ((-321981/1000000),[])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage68Areas.bound56 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((21803/25000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage68Areas.bound57 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((1),[5,12]),
    ((-1),[0,12]),
    ((-143333/500000),[])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage68Areas.bound58 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage68Areas.bound60 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage68Areas.bound62 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((535129/1000000),[]),
    ((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage68Areas.bound63 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((-1),[6,13]),
    ((1),[0,6]),
    ((1),[7,12]),
    ((-1),[0,12]),
    ((-93/1000),[])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage68Areas.bound64 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((-1),[10,13]),
    ((1),[0,10]),
    ((1),[11,12]),
    ((-1),[0,12]),
    ((-93/1000),[])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage68Areas.bound70 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((1),[2,3]),
    ((-1),[1,3]),
    ((-93/1000),[])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage68Areas.bound72 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((250060402911/500000000000),[]),
    ((-1),[2,3]),
    ((1),[1,3])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage68Areas.bound73 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((727239/1000000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage68Areas.bound75 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((1),[2,5]),
    ((-1),[1,5]),
    ((-156627/500000),[])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage68Areas.bound76 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-63627/500000),[])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage68Areas.bound78 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((541239/1000000),[]),
    ((-1),[2,7]),
    ((1),[1,7])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage68Areas.bound79 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage68Areas.bound80 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((1),[2,11]),
    ((-1),[1,11]),
    ((-20471/200000),[])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage68Areas.bound82 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((727239/1000000),[]),
    ((-1),[2,11]),
    ((1),[1,11])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage68Areas.bound83 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((1),[2,13]),
    ((-1),[1,13]),
    ((-129589/1000000),[])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage68Areas.bound84 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((82897/100000),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage68Areas.bound86 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((-26659/250000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage68Areas.bound87 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-160341/500000),[])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage68Areas.bound88 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-67341/500000),[])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage68Areas.bound90 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((131839568457/200000000000),[]),
    ((-1),[7]),
    ((1),[1,7]),
    ((1),[3,6]),
    ((-1),[1,3])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage68Areas.bound91 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3]),
    ((-27543/250000),[])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage68Areas.bound94 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((324631365879/500000000000),[]),
    ((-1),[11]),
    ((1),[1,11]),
    ((1),[3,10]),
    ((-1),[1,3])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage68Areas.bound95 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3]),
    ((-93/1000),[])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage68Areas.bound96 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((54521/100000),[]),
    ((-1),[13]),
    ((1),[1,13]),
    ((1),[3,12]),
    ((-1),[1,3])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage68Areas.bound97 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage68Areas.bound98 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1]),
    ((-19179/125000),[])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage68Areas.bound100 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-348787/1000000),[])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage68Areas.bound102 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((223341/250000),[]),
    ((1),[4,11]),
    ((-1),[1,11]),
    ((-1),[10]),
    ((1),[1])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage68Areas.bound103 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((133033/200000),[]),
    ((1),[4,13]),
    ((-1),[1,13]),
    ((-1),[12]),
    ((1),[1])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage68Areas.bound105 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage68Areas.bound106 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5]),
    ((-156627/500000),[])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage68Areas.bound108 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-13857/20000),[])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage68Areas.bound110 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((1),[]),
    ((-1),[1,11]),
    ((-1),[5,10]),
    ((1),[1,5])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage68Areas.bound111 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((1),[1,13]),
    ((1),[5,12]),
    ((-1),[1,5]),
    ((-59329/200000),[])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage68Areas.bound112 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((74591/100000),[]),
    ((-1),[1,13]),
    ((-1),[5,12]),
    ((1),[1,5])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage68Areas.bound113 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7]),
    ((-288979/1000000),[])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage68Areas.bound116 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-93/1000),[])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage68Areas.bound124 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((171613/200000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage68Areas.bound126 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3]),
    ((-4973/31250),[])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage68Areas.bound128 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((103841383349/125000000000),[]),
    ((-1),[5]),
    ((1),[2,5]),
    ((-1),[2,3])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage68Areas.bound129 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage68Areas.bound132 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage68Areas.bound134 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((197591636531/500000000000),[]),
    ((-1),[11]),
    ((1),[2,11]),
    ((1),[3,10]),
    ((-1),[2,3])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage68Areas.bound135 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((1),[13]),
    ((-1),[2,13]),
    ((-1),[3,12]),
    ((1),[2,3]),
    ((-50551/500000),[])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage68Areas.bound136 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((1),[4,5]),
    ((-1),[2,5]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage68Areas.bound138 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((39444813437/62500000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage68Areas.bound139 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((1),[4,7]),
    ((-1),[2,7]),
    ((-1),[6]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage68Areas.bound140 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((558387/1000000),[]),
    ((-1),[4,7]),
    ((1),[2,7]),
    ((1),[6]),
    ((-1),[2])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage68Areas.bound141 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-144727/500000),[])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage68Areas.bound144 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((223341/250000),[]),
    ((1),[4,11]),
    ((-1),[2,11]),
    ((-1),[10]),
    ((1),[2])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage68Areas.bound145 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-51727/500000),[])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage68Areas.bound146 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((311979/500000),[]),
    ((1),[4,13]),
    ((-1),[2,13]),
    ((-1),[12]),
    ((1),[2])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage68Areas.bound147 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage68Areas.bound148 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-5789/15625),[])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage68Areas.bound152 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((1),[]),
    ((-1),[2,11]),
    ((-1),[5,10]),
    ((1),[2,5])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage68Areas.bound153 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((1),[2,13]),
    ((1),[5,12]),
    ((-1),[2,5]),
    ((-19287/125000),[])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage68Areas.bound154 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((685301/1000000),[]),
    ((-1),[2,13]),
    ((-1),[5,12]),
    ((1),[2,5])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage68Areas.bound155 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-332871/1000000),[])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage68Areas.bound158 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((820897/1000000),[]),
    ((1),[6,11]),
    ((-1),[2,11]),
    ((-1),[7,10]),
    ((1),[2,7])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage68Areas.bound159 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage68Areas.bound162 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-93/1000),[])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage68Areas.bound166 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor103,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor104 : Polynomial := [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((907/1000),[])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage68Areas.bound168 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((-405983/1000000),[]),
    ((-1),[4,7]),
    ((1),[3,4]),
    ((1),[7]),
    ((1),[6]),
    ((-1),[3,6])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage68Areas.bound171 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor105,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor106 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage68Areas.bound174 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((380341137577/250000000000),[]),
    ((1),[4,11]),
    ((-1),[3,4]),
    ((-1),[11]),
    ((-1),[10]),
    ((1),[3,10])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage68Areas.bound175 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage68Areas.bound176 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6]),
    ((-93/1000),[])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage68Areas.bound178 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor109,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor110 : Polynomial := [((142171/250000),[]),
    ((1),[7]),
    ((1),[5,6]),
    ((-1),[5]),
    ((-1),[3,6])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage68Areas.bound179 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((317010009147/500000000000),[]),
    ((1),[9]),
    ((1),[5,8]),
    ((-1),[5]),
    ((-1),[3,8])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage68Areas.bound181 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor111,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor112 : Polynomial := [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10]),
    ((-773/2500),[])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage68Areas.bound182 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((583597/1000000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage68Areas.bound183 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor113,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor114 : Polynomial := [((1),[13]),
    ((1),[5,12]),
    ((-1),[5]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor114_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage68Areas.bound184 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((505920981663/1000000000000),[]),
    ((-1),[6,9]),
    ((1),[3,6]),
    ((1),[9]),
    ((1),[7,8]),
    ((-1),[7]),
    ((-1),[3,8])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage68Areas.bound187 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((546217951069/1000000000000),[]),
    ((1),[6,11]),
    ((-1),[3,6]),
    ((-1),[11]),
    ((-1),[7,10]),
    ((1),[7]),
    ((1),[3,10])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage68Areas.bound189 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((-1),[6,13]),
    ((1),[3,6]),
    ((1),[13]),
    ((1),[7,12]),
    ((-1),[7]),
    ((-1),[3,12]),
    ((-24089/250000),[])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage68Areas.bound190 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage68Areas.bound192 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage68Areas.bound196 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6]),
    ((-93/1000),[])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage68Areas.bound198 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage68Areas.bound202 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage68Areas.bound204 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor122,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor123 : Polynomial := [((615859/1000000),[]),
    ((-1),[6,9]),
    ((1),[6]),
    ((1),[4,9]),
    ((1),[7,8]),
    ((-1),[4,7]),
    ((-1),[8])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage68Areas.bound207 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10]),
    ((-9427/62500),[])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage68Areas.bound208 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((19274998323/31250000000),[]),
    ((-1),[6,11]),
    ((1),[6]),
    ((1),[4,11]),
    ((1),[7,10]),
    ((-1),[4,7]),
    ((-1),[10])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage68Areas.bound209 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((19267/40000),[]),
    ((-1),[6,13]),
    ((1),[6]),
    ((1),[4,13]),
    ((1),[7,12]),
    ((-1),[4,7]),
    ((-1),[12])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor126.eval phys := by
  have he := Stage68Areas.bound211 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor126,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor127 : Polynomial := [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10]),
    ((-281541/1000000),[])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor127.eval phys := by
  have he := Stage68Areas.bound212 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor127,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor128 : Polynomial := [((1),[8,13]),
    ((-1),[8]),
    ((-1),[4,13]),
    ((-1),[9,12]),
    ((1),[4,9]),
    ((1),[12]),
    ((-95541/1000000),[])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor128.eval phys := by
  have he := Stage68Areas.bound214 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor128,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor129 : Polynomial := [((267071/500000),[]),
    ((-1),[8,13]),
    ((1),[8]),
    ((1),[4,13]),
    ((1),[9,12]),
    ((-1),[4,9]),
    ((-1),[12])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor129.eval phys := by
  have he := Stage68Areas.bound215 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor129,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor130 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor130.eval phys := by
  have he := Stage68Areas.bound216 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor130,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor131 : Polynomial := [((67073/200000),[]),
    ((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor131.eval phys := by
  have he := Stage68Areas.bound217 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor131,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor132 : Polynomial := [((1),[6,9]),
    ((-1),[5,6]),
    ((-1),[7,8]),
    ((1),[5,8]),
    ((-93/1000),[])]
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor132.eval phys := by
  have he := Stage68Areas.bound218 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor132,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor133 : Polynomial := [((618021/1000000),[]),
    ((-1),[6,11]),
    ((1),[5,6]),
    ((1),[7,10]),
    ((-1),[5,10])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor133.eval phys := by
  have he := Stage68Areas.bound221 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor133,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor134 : Polynomial := [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10]),
    ((-2879/8000),[])]
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor134.eval phys := by
  have he := Stage68Areas.bound224 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor134,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor135 : Polynomial := [((21803/25000),[]),
    ((-1),[8,11]),
    ((1),[5,8]),
    ((1),[9,10]),
    ((-1),[5,10])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor135.eval phys := by
  have he := Stage68Areas.bound225 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor135,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor136 : Polynomial := [((-1),[10,13]),
    ((1),[5,10]),
    ((1),[11,12]),
    ((-1),[5,12]),
    ((-77/625),[])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor136.eval phys := by
  have he := Stage68Areas.bound228 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor136,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor137 : Polynomial := [((358807/1000000),[]),
    ((1),[10,13]),
    ((-1),[5,10]),
    ((-1),[11,12]),
    ((1),[5,12])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor137.eval phys := by
  have he := Stage68Areas.bound229 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor137,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor138 : Polynomial := [((-1),[10,13]),
    ((1),[7,10]),
    ((1),[6,13]),
    ((1),[11,12]),
    ((-1),[6,11]),
    ((-1),[7,12]),
    ((-93/1000),[])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor138.eval phys := by
  have he := Stage68Areas.bound234 S ht (earlier68 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor138,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor139 : Polynomial := [((1),[0]),
    ((-3197/25000),[])]
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor139.eval phys := by
  have he : (((3197/25000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor139,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor140 : Polynomial := [((640649/1000000),[]),
    ((-1),[0])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor140.eval phys := by
  have he : phys 0 ≤ (((640649/1000000) : ℚ) : ℝ) := (hf 0).2
  norm_num [factor140,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor141 : Polynomial := [((1),[1]),
    ((-26659/250000),[])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor141.eval phys := by
  have he : (((26659/250000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor141,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor142 : Polynomial := [((349/1000),[]),
    ((-1),[1])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor142.eval phys := by
  have he : phys 1 ≤ (((349/1000) : ℚ) : ℝ) := (hf 1).2
  norm_num [factor142,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor143 : Polynomial := [((1),[2]),
    ((-135501/250000),[])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor143.eval phys := by
  have he : (((135501/250000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor143,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor144 : Polynomial := [((6671/8000),[]),
    ((-1),[2])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor144.eval phys := by
  have he : phys 2 ≤ (((6671/8000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor144,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor145 : Polynomial := [((1),[3]),
    ((-416403/1000000),[])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor145.eval phys := by
  have he : (((416403/1000000) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor145,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor146 : Polynomial := [((343849/500000),[]),
    ((-1),[3])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor146.eval phys := by
  have he : phys 3 ≤ (((343849/500000) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor146,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor147 : Polynomial := [((1),[4]),
    ((-26659/250000),[])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor147.eval phys := by
  have he : (((26659/250000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor147,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor148 : Polynomial := [((521931/1000000),[]),
    ((-1),[4])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor148.eval phys := by
  have he : phys 4 ≤ (((521931/1000000) : ℚ) : ℝ) := (hf 4).2
  norm_num [factor148,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor149 : Polynomial := [((1),[5]),
    ((-324991/500000),[])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor149.eval phys := by
  have he : (((324991/500000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor149,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor150 : Polynomial := [((1),[]),
    ((-1),[5])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor150.eval phys := by
  have he : phys 5 ≤ (((1) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor150,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor151 : Polynomial := [((1),[6]),
    ((-120273/1000000),[])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor151.eval phys := by
  have he : (((120273/1000000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor151,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor152 : Polynomial := [((60341/125000),[]),
    ((-1),[6])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor152.eval phys := by
  have he : phys 6 ≤ (((60341/125000) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor152,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor153 : Polynomial := [((1),[7]),
    ((-38697/125000),[])]
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor153.eval phys := by
  have he : (((38697/125000) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor153,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor154 : Polynomial := [((744239/1000000),[]),
    ((-1),[7])]
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor154.eval phys := by
  have he : phys 7 ≤ (((744239/1000000) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor154,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor155 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor155.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor155,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor156 : Polynomial := [((1),[9]),
    ((-3197/25000),[])]
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor156.eval phys := by
  have he : (((3197/25000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor156,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor157 : Polynomial := [((1),[10]),
    ((-13857/20000),[])]
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor157.eval phys := by
  have he : (((13857/20000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor157,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor158 : Polynomial := [((1),[]),
    ((-1),[10])]
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor158.eval phys := by
  have he : phys 10 ≤ (((1) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor158,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor159 : Polynomial := [((1),[11]),
    ((-145741/200000),[])]
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor159.eval phys := by
  have he : (((145741/200000) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor159,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor160 : Polynomial := [((1),[]),
    ((-1),[11])]
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor160.eval phys := by
  have he : phys 11 ≤ (((1) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor160,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor161 : Polynomial := [((1),[12]),
    ((-425347/1000000),[])]
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor161.eval phys := by
  have he : (((425347/1000000) : ℚ) : ℝ) ≤ phys 12 := (hf 12).1
  norm_num [factor161,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor162 : Polynomial := [((210161/250000),[]),
    ((-1),[12])]
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor162.eval phys := by
  have he : phys 12 ≤ (((210161/250000) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor162,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor163 : Polynomial := [((1),[13]),
    ((-156151/250000),[])]
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor163.eval phys := by
  have he : (((156151/250000) : ℚ) : ℝ) ≤ phys 13 := (hf 13).1
  norm_num [factor163,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor164 : Polynomial := [((8959/10000),[]),
    ((-1),[13])]
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor164.eval phys := by
  have he : phys 13 ≤ (((8959/10000) : ℚ) : ℝ) := (hf 13).2
  norm_num [factor164,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor165 : Polynomial := Stage68Coordinates.factor0
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor165.eval phys := by
  exact Stage68Coordinates.factor0_nonneg S ht hi hs

def factor166 : Polynomial := Stage68Coordinates.factor1
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor166.eval phys := by
  exact Stage68Coordinates.factor1_nonneg S ht hi hs

def factor167 : Polynomial := Stage68Coordinates.factor2
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor167.eval phys := by
  exact Stage68Coordinates.factor2_nonneg S ht hi hs

def factor168 : Polynomial := Stage68Coordinates.factor3
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor168.eval phys := by
  exact Stage68Coordinates.factor3_nonneg S ht hi hs

def factor169 : Polynomial := Stage68Coordinates.factor4
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor169.eval phys := by
  exact Stage68Coordinates.factor4_nonneg S ht hi hs

def factor170 : Polynomial := Stage68Coordinates.factor5
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor170.eval phys := by
  exact Stage68Coordinates.factor5_nonneg S ht hi hs

def factor171 : Polynomial := Stage68Coordinates.factor6
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor171.eval phys := by
  exact Stage68Coordinates.factor6_nonneg S ht hi hs

def factor172 : Polynomial := Stage68Coordinates.factor7
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor172.eval phys := by
  exact Stage68Coordinates.factor7_nonneg S ht hi hs

def factor173 : Polynomial := Stage68Coordinates.factor8
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor173.eval phys := by
  exact Stage68Coordinates.factor8_nonneg S ht hi hs

def factor174 : Polynomial := Stage68Coordinates.factor9
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor174.eval phys := by
  exact Stage68Coordinates.factor9_nonneg S ht hi hs

def factor175 : Polynomial := Stage68Coordinates.factor10
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor175.eval phys := by
  exact Stage68Coordinates.factor10_nonneg S ht hi hs

def factor176 : Polynomial := Stage68Coordinates.factor11
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor176.eval phys := by
  exact Stage68Coordinates.factor11_nonneg S ht hi hs

def factor177 : Polynomial := Stage68Coordinates.factor12
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor177.eval phys := by
  exact Stage68Coordinates.factor12_nonneg S ht hi hs

def factor178 : Polynomial := Stage68Coordinates.factor13
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor178.eval phys := by
  exact Stage68Coordinates.factor13_nonneg S ht hi hs

def factor179 : Polynomial := Stage68Coordinates.factor14
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor179.eval phys := by
  exact Stage68Coordinates.factor14_nonneg S ht hi hs

def factor180 : Polynomial := Stage68Coordinates.factor15
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor180.eval phys := by
  exact Stage68Coordinates.factor15_nonneg S ht hi hs

def factor181 : Polynomial := Stage68Coordinates.factor16
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor181.eval phys := by
  exact Stage68Coordinates.factor16_nonneg S ht hi hs

def factor182 : Polynomial := Stage68Coordinates.factor17
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor182.eval phys := by
  exact Stage68Coordinates.factor17_nonneg S ht hi hs

def factor183 : Polynomial := Stage68Coordinates.factor18
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor183.eval phys := by
  exact Stage68Coordinates.factor18_nonneg S ht hi hs

def factor184 : Polynomial := Stage68Coordinates.factor19
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor184.eval phys := by
  exact Stage68Coordinates.factor19_nonneg S ht hi hs

def factor185 : Polynomial := Stage68Coordinates.factor20
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor185.eval phys := by
  exact Stage68Coordinates.factor20_nonneg S ht hi hs

def factor186 : Polynomial := Stage68Coordinates.factor21
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor186.eval phys := by
  exact Stage68Coordinates.factor21_nonneg S ht hi hs

def factor187 : Polynomial := Stage68Coordinates.factor22
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor187.eval phys := by
  exact Stage68Coordinates.factor22_nonneg S ht hi hs

def factor188 : Polynomial := Stage68Coordinates.factor23
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor188.eval phys := by
  exact Stage68Coordinates.factor23_nonneg S ht hi hs

def factor189 : Polynomial := Stage68Coordinates.factor24
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor189.eval phys := by
  exact Stage68Coordinates.factor24_nonneg S ht hi hs

def factor190 : Polynomial := Stage68Coordinates.factor25
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor190.eval phys := by
  exact Stage68Coordinates.factor25_nonneg S ht hi hs

def factor191 : Polynomial := Stage68Coordinates.factor26
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor191.eval phys := by
  exact Stage68Coordinates.factor26_nonneg S ht hi hs

def factor192 : Polynomial := Stage68Coordinates.factor27
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor192.eval phys := by
  exact Stage68Coordinates.factor27_nonneg S ht hi hs

def factor193 : Polynomial := Stage68Coordinates.factor28
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor193.eval phys := by
  exact Stage68Coordinates.factor28_nonneg S ht hi hs

def factor194 : Polynomial := Stage68Coordinates.factor29
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor194.eval phys := by
  exact Stage68Coordinates.factor29_nonneg S ht hi hs

def factor195 : Polynomial := Stage68Coordinates.factor30
theorem factor195_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor195.eval phys := by
  exact Stage68Coordinates.factor30_nonneg S ht hi hs

def factor196 : Polynomial := Stage68Coordinates.factor31
theorem factor196_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor196.eval phys := by
  exact Stage68Coordinates.factor31_nonneg S ht hi hs

def factor197 : Polynomial := Stage68Coordinates.factor32
theorem factor197_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor197.eval phys := by
  exact Stage68Coordinates.factor32_nonneg S ht hi hs

def factor198 : Polynomial := Stage68Coordinates.factor33
theorem factor198_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor198.eval phys := by
  exact Stage68Coordinates.factor33_nonneg S ht hi hs

def factor199 : Polynomial := Stage68Coordinates.factor34
theorem factor199_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor199.eval phys := by
  exact Stage68Coordinates.factor34_nonneg S ht hi hs

def factor200 : Polynomial := Stage68Coordinates.factor35
theorem factor200_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor200.eval phys := by
  exact Stage68Coordinates.factor35_nonneg S ht hi hs

def factor201 : Polynomial := Stage68Coordinates.factor36
theorem factor201_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor201.eval phys := by
  exact Stage68Coordinates.factor36_nonneg S ht hi hs

def factor202 : Polynomial := Stage68Coordinates.factor37
theorem factor202_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given)
    (hi : Box.Holds Stage68Coordinates.initial phys) (hf : Box.Holds Stage68Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context23.facts) : 0 ≤ factor202.eval phys := by
  exact Stage68Coordinates.factor37_nonneg S ht hi hs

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
    factor202]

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
    .physical 202], [(798400,[0,113]),
    (89100,[0,141]),
    (345300,[0,160]),
    (901100,[0,182]),
    (22100,[1,46]),
    (41800,[2,117]),
    (22100,[3,33]),
    (1153400,[3,108]),
    (13845300,[3,114]),
    (4960200,[3,160]),
    (816000,[3,182]),
    (834430,[3,191]),
    (132700,[4,176]),
    (22100,[5,38]),
    (1349400,[5,92]),
    (1574100,[5,113]),
    (14192500,[5,126]),
    (2545100,[5,153]),
    (557400,[5,160]),
    (330090,[5,191]),
    (471200,[6,84]),
    (14051500,[6,93]),
    (4108200,[6,98]),
    (21052600,[6,108]),
    (14115000,[6,113]),
    (20639200,[6,114]),
    (106300,[6,128]),
    (3462300,[6,137]),
    (49817100,[6,160]),
    (44019500,[6,163]),
    (1192800,[6,181]),
    (4852970,[6,190]),
    (849200,[7,176]),
    (1114400,[8,97]),
    (397864200,[8,108]),
    (369300,[8,114]),
    (2736900,[8,143]),
    (74300,[8,160]),
    (1634400,[8,177]),
    (1960000,[9,176]),
    (309420400,[10,107]),
    (13107700,[10,113]),
    (1779800,[10,160]),
    (1962300,[10,181]),
    (71281600,[11,106]),
    (12857300,[11,121]),
    (14377000,[11,136]),
    (22100,[12,33]),
    (3173400,[12,72]),
    (82500,[12,118]),
    (260900,[13,138]),
    (22100,[14,46]),
    (18159700,[14,79]),
    (22100,[15,37]),
    (338300,[15,176]),
    (1063800,[16,120]),
    (13219200,[17,121]),
    (3890300,[18,75]),
    (62600,[18,181]),
    (102100,[19,187]),
    (201200,[20,120]),
    (389800,[21,106]),
    (132900,[21,138]),
    (4344300,[21,186]),
    (408600,[22,181]),
    (988000,[23,121]),
    (179100,[24,44]),
    (398080900,[24,79]),
    (201200,[24,121]),
    (22100,[24,138]),
    (2217600,[25,72]),
    (1854200,[25,177]),
    (13664900,[25,187]),
    (139076700,[26,33]),
    (69028400,[26,46]),
    (91992700,[26,47]),
    (139504500,[26,79]),
    (14102800,[26,83]),
    (22807100,[26,95]),
    (77702800,[26,108]),
    (76208500,[26,118]),
    (179100,[27,31]),
    (38949600,[27,70]),
    (442800,[27,84]),
    (17924300,[27,162]),
    (105129500,[27,176]),
    (82500,[28,84]),
    (1206100,[29,39]),
    (82500,[29,102]),
    (7500,[29,114]),
    (36109700,[29,176]),
    (721500,[30,158]),
    (2136600,[30,176]),
    (22100,[31,120]),
    (961400,[31,144]),
    (217800,[31,149]),
    (171300,[31,153]),
    (63200,[31,175]),
    (2197100,[31,176]),
    (1287000,[32,95]),
    (216400,[33,48]),
    (747200,[33,51]),
    (3944400,[33,55]),
    (22100,[33,57]),
    (42296200,[33,60]),
    (3644400,[33,71]),
    (106300,[33,73]),
    (854600,[33,88]),
    (13301400,[33,96]),
    (21231600,[33,112]),
    (864400,[33,119]),
    (2188800,[33,131]),
    (106300,[33,134]),
    (124726900,[33,157]),
    (94366900,[33,162]),
    (1824800,[33,164]),
    (4181500,[33,167]),
    (139439500,[33,168]),
    (135431700,[33,169]),
    (23401300,[33,170]),
    (5161000,[33,172]),
    (675500,[33,179]),
    (4428700,[33,181]),
    (9600,[33,188]),
    (106300,[34,79]),
    (82500,[35,84]),
    (6935900,[35,144]),
    (31514900,[36,72]),
    (1114400,[37,84]),
    (1987600,[37,106]),
    (14377000,[37,119]),
    (285800,[37,139]),
    (1649500,[37,182]),
    (705800,[37,184]),
    (705800,[37,185]),
    (705800,[38,83]),
    (3820500,[39,63]),
    (276200,[39,119]),
    (28300,[39,153]),
    (14904500,[39,158]),
    (4205700,[39,162]),
    (136484900,[39,176]),
    (102100,[39,183]),
    (132900,[40,119]),
    (4752100,[41,95]),
    (1237700,[41,108]),
    (82500,[41,118]),
    (164400,[42,106]),
    (1206900,[42,139]),
    (106300,[43,70]),
    (27397000,[44,67]),
    (17839300,[44,77]),
    (6981400,[44,87]),
    (14925600,[44,94]),
    (3627900,[44,99]),
    (106300,[44,129]),
    (107706300,[44,162]),
    (42767400,[44,166]),
    (1073700,[44,167]),
    (340200,[44,172]),
    (20602100,[44,176]),
    (260900,[44,179]),
    (21634000,[45,108]),
    (260900,[46,49]),
    (42402200,[46,60]),
    (106300,[46,68]),
    (17839300,[46,69]),
    (18553500,[46,91]),
    (166800,[46,106]),
    (21467200,[46,112]),
    (106300,[46,127]),
    (107620400,[46,157]),
    (18560600,[46,167]),
    (70528300,[46,168]),
    (65254800,[46,169]),
    (46112100,[46,170]),
    (58100,[46,172]),
    (16400,[46,188]),
    (147700,[47,49]),
    (381128500,[47,58]),
    (14172800,[47,61]),
    (14377000,[47,65]),
    (14377000,[47,76]),
    (389800,[47,91]),
    (591600,[47,96]),
    (132900,[47,100]),
    (6872200,[47,110]),
    (522700,[47,112]),
    (18300,[47,159]),
    (240700,[47,165]),
    (491100,[47,167]),
    (92007700,[47,168]),
    (96867900,[47,169]),
    (2520400,[47,170]),
    (94204100,[47,171]),
    (591600,[47,177]),
    (45827900,[47,188]),
    (44481600,[48,120]),
    (549500,[48,150]),
    (3173000,[49,95]),
    (1077900,[49,108]),
    (36009400,[50,54]),
    (1545700,[50,72]),
    (56767500,[50,160]),
    (1574100,[51,121]),
    (248000,[51,122]),
    (44569800,[51,158]),
    (10092600,[52,121]),
    (675500,[53,108]),
    (389800,[54,84]),
    (132678400,[54,144]),
    (149800,[54,158]),
    (35548300,[54,170]),
    (389800,[55,118]),
    (84217200,[55,120]),
    (317800,[55,121]),
    (132900,[55,138]),
    (7452300,[56,95]),
    (409800,[56,108]),
    (980900,[57,121]),
    (42541900,[58,95]),
    (549000,[59,79]),
    (690600,[59,106]),
    (277570,[59,191]),
    (889400,[60,108]),
    (17042500,[61,121]),
    (72960800,[61,158]),
    (188900,[62,130]),
    (2604900,[63,72]),
    (389800,[63,83]),
    (484000,[64,108]),
    (389800,[64,118]),
    (4404400,[64,181]),
    (16696700,[65,121]),
    (895500,[66,182]),
    (129700,[67,108]),
    (18092300,[67,119]),
    (157000,[67,120]),
    (109835000,[69,95]),
    (869400,[70,104]),
    (19235600,[70,114]),
    (132900,[70,119]),
    (74330,[70,191]),
    (14377000,[71,119]),
    (1987600,[71,121]),
    (30776100,[72,80]),
    (11080700,[72,84]),
    (276200,[72,86]),
    (1979100,[72,88]),
    (114309000,[72,91]),
    (283200,[72,93]),
    (526000,[72,131]),
    (1761800,[72,144]),
    (93385200,[72,158]),
    (6612200,[72,159]),
    (345400,[72,161]),
    (3857000,[72,164]),
    (435700,[72,169]),
    (4552200,[72,171]),
    (3543300,[72,175]),
    (2604900,[72,181]),
    (16797100,[74,108]),
    (248000,[75,99]),
    (6168100,[75,177]),
    (1600,[77,160]),
    (352500,[77,176]),
    (38144600,[78,143]),
    (1761200,[78,177]),
    (621500,[79,82]),
    (18420600,[79,90]),
    (450700,[79,91]),
    (663700,[79,96]),
    (14179900,[79,105]),
    (28310200,[79,110]),
    (132900,[79,112]),
    (14377000,[79,114]),
    (106300,[79,123]),
    (132900,[79,125]),
    (27422400,[79,151]),
    (459200,[79,167]),
    (246853600,[79,168]),
    (201786800,[79,169]),
    (911500,[79,170]),
    (280200,[79,171]),
    (336600,[79,172]),
    (212900,[79,179]),
    (1012600,[79,181]),
    (40178200,[79,188]),
    (832600,[81,118]),
    (389800,[82,83]),
    (1676700,[82,121]),
    (389800,[83,96]),
    (525300,[83,112]),
    (149800,[83,157]),
    (69013800,[83,159]),
    (14102800,[83,168]),
    (14102800,[83,169]),
    (169148800,[83,170]),
    (69013800,[83,172]),
    (442800,[84,115]),
    (442800,[84,132]),
    (472300,[84,135]),
    (69013800,[84,156]),
    (382000,[84,186]),
    (154500,[85,121]),
    (17347800,[85,181]),
    (48900,[86,176]),
    (1537900,[88,121]),
    (2823600,[88,160]),
    (35385000,[89,158]),
    (675500,[90,108]),
    (885000,[91,95]),
    (2188800,[91,120]),
    (7000,[92,114]),
    (151800,[92,178]),
    (132680,[92,191]),
    (780100,[93,120]),
    (7361600,[95,96]),
    (50395400,[95,157]),
    (3438900,[95,159]),
    (7000,[95,162]),
    (30200,[95,164]),
    (25459700,[95,168]),
    (24454700,[95,169]),
    (13082100,[95,170]),
    (72580000,[95,171]),
    (10534700,[95,177]),
    (3173000,[95,179]),
    (319400,[95,180]),
    (102100,[95,183]),
    (28300,[95,188]),
    (1531200,[96,108]),
    (82500,[96,118]),
    (179100,[97,104]),
    (248000,[97,114]),
    (642500,[97,178]),
    (891900,[97,180]),
    (5380,[97,191]),
    (37956300,[100,176]),
    (408200,[101,144]),
    (773000,[103,120]),
    (408600,[103,182]),
    (204900,[106,119]),
    (197400,[106,147]),
    (539700,[106,183]),
    (92539000,[108,151]),
    (956100,[108,159]),
    (3350200,[108,165]),
    (445700,[108,167]),
    (77756800,[108,168]),
    (76630800,[108,169]),
    (793200,[108,171]),
    (2361100,[108,177]),
    (1077900,[108,179]),
    (387300,[108,180]),
    (121889100,[109,144]),
    (122206600,[111,158]),
    (184900,[112,119]),
    (56755100,[112,176]),
    (122206600,[113,155]),
    (95700,[113,181]),
    (257400,[114,158]),
    (41800,[116,181]),
    (16400,[117,154]),
    (41800,[117,174]),
    (69013800,[118,165]),
    (76290900,[118,168]),
    (76290900,[118,169]),
    (539700,[118,171]),
    (109500,[119,147]),
    (74634300,[119,187]),
    (16165700,[120,144]),
    (92100,[120,175]),
    (2175800,[120,178]),
    (196482800,[121,152]),
    (5400,[121,159]),
    (28600,[121,164]),
    (231100,[121,165]),
    (95036900,[121,167]),
    (3045500,[121,168]),
    (1789900,[121,169]),
    (6100600,[121,170]),
    (1013700,[121,171]),
    (4236600,[121,177]),
    (1358900,[121,179]),
    (118900,[121,188]),
    (352500,[122,180]),
    (47818800,[124,144]),
    (17342100,[125,178]),
    (18300,[130,160]),
    (1053100,[130,174]),
    (75100,[130,176]),
    (1809000,[130,186]),
    (102100,[132,144]),
    (1103500,[133,177]),
    (350100,[136,174]),
    (3840700,[136,186]),
    (94366900,[138,166]),
    (47318800,[138,168]),
    (21002100,[138,173]),
    (57195600,[140,176]),
    (180970,[141,191]),
    (492100,[142,174]),
    (29347500,[143,150]),
    (170567500,[143,181]),
    (40600,[143,185]),
    (175892300,[144,156]),
    (20570500,[145,155]),
    (10241200,[145,160]),
    (6563100,[145,181]),
    (1780500,[145,182]),
    (111342400,[146,158]),
    (54433600,[146,176]),
    (120504800,[148,160]),
    (175900,[150,150]),
    (104762100,[150,176]),
    (2390200,[150,177]),
    (4542800,[152,176]),
    (61200,[153,160]),
    (535300,[153,177]),
    (1084100,[153,178]),
    (105000,[155,174]),
    (169148800,[155,181]),
    (506100,[158,180]),
    (2541000,[158,186]),
    (22181100,[159,176]),
    (1096000,[159,189]),
    (842700,[160,162]),
    (162700,[160,163]),
    (41500,[162,176]),
    (15529800,[164,176]),
    (2325000,[164,182]),
    (157000,[173,189]),
    (76400,[174,182]),
    (836000,[174,186]),
    (2587100,[174,189]),
    (468800,[176,176]),
    (983000,[176,180]),
    (408600,[177,181]),
    (824400,[180,186]),
    (56643200,[181,187]),
    (6768000,[160,192]),
    (173900,[160,193]),
    (795600,[158,194]),
    (296200,[158,195]),
    (889200,[160,196]),
    (52685200,[146,197]),
    (465900,[160,198]),
    (1079100,[158,199]),
    (527500,[158,200]),
    (91379300,[158,201]),
    (251600,[158,202])]⟩

theorem combination_checked : combination.check factors Stage68Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context23.given) : False := by
  have hi := Stage68Coordinates.initial_holds S ht hg
  have hf := Stage68Coordinates.final_holds S ht hg
  have hs := Context23.facts_hold S ht hg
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
    factor202_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage68Weighted
