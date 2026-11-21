module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage108Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage108Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 108 of the triangular catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage108Weighted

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

theorem earlier108 (hg : AllHold (SFact.Holds W) Context39.given) :
    AllHold (SFact.Holds W) Context39.given := by
  have he : Context39.given.all (Context39.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage108Areas.bound0 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((112251464817/250000000000),[]),
    ((1),[0,1]),
    ((-1),[0,2])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage108Areas.bound1 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor1,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor2 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-279/1000),[])]
theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage108Areas.bound2 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor2,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor3 : Polynomial := [((644780933/1000000000),[]),
    ((-1),[1,3]),
    ((1),[0,1]),
    ((-1),[0])]
theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage108Areas.bound3 S ht (earlier108 hg)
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
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage108Areas.bound4 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((22770322187/50000000000),[]),
    ((-1),[1]),
    ((1),[0,1]),
    ((-1),[0,4])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage108Areas.bound5 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor5,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor6 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage108Areas.bound6 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor6,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor7 : Polynomial := [((289749921/1000000000),[]),
    ((-1),[1,5]),
    ((1),[0,1])]
theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage108Areas.bound7 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor7,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor8 : Polynomial := [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage108Areas.bound8 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((711766623/1953125000),[]),
    ((-1),[1,7]),
    ((1),[0,1]),
    ((-1),[0,6])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage108Areas.bound9 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8]),
    ((-279/1000),[])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage108Areas.bound10 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10]),
    ((-129739/1000000),[])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage108Areas.bound12 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12]),
    ((-66573/500000),[])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage108Areas.bound14 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((77275986897/125000000000),[]),
    ((-1),[1,13]),
    ((1),[0,1]),
    ((-1),[0,12])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage108Areas.bound15 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0]),
    ((-279/1000),[])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage108Areas.bound16 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((337639887313/500000000000),[]),
    ((-1),[2,3]),
    ((1),[0,2]),
    ((-1),[0])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage108Areas.bound17 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-31421/100000),[])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage108Areas.bound20 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor16,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor17 : Polynomial := [((345781245981/500000000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage108Areas.bound21 S ht (earlier108 hg)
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
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage108Areas.bound22 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-310349/1000000),[])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage108Areas.bound24 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10]),
    ((-279/1000),[])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage108Areas.bound26 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((1),[2,13]),
    ((-1),[0,2]),
    ((1),[0,12]),
    ((-72103/250000),[])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage108Areas.bound28 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((375041352297/500000000000),[]),
    ((-1),[2,13]),
    ((1),[0,2]),
    ((-1),[0,12])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage108Areas.bound29 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((879477/1000000),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage108Areas.bound30 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((-39536119127/200000000000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage108Areas.bound31 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((830229/1000000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage108Areas.bound33 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage108Areas.bound34 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-23589/250000),[])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage108Areas.bound36 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((556811/1000000),[]),
    ((1),[9]),
    ((-1),[0]),
    ((-1),[3,8]),
    ((1),[0,8])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage108Areas.bound37 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((68268887689/100000000000),[]),
    ((-1),[11]),
    ((1),[0]),
    ((1),[3,10]),
    ((-1),[0,10])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage108Areas.bound39 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((7722939183/12500000000),[]),
    ((-1),[13]),
    ((1),[0]),
    ((1),[3,12]),
    ((-1),[0,12])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage108Areas.bound41 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage108Areas.bound42 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((86319739359/200000000000),[]),
    ((-1),[4,5]),
    ((1),[0,4])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage108Areas.bound43 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6]),
    ((-124311/1000000),[])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage108Areas.bound44 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8]),
    ((-31611/250000),[])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage108Areas.bound46 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((15342484461/20000000000),[]),
    ((1),[4,11]),
    ((-1),[0,4]),
    ((-1),[10]),
    ((1),[0,10])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage108Areas.bound49 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-12821/100000),[])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage108Areas.bound52 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((31597685511/62500000000),[]),
    ((-1),[5,6]),
    ((1),[0,6])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage108Areas.bound53 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((830229/1000000),[]),
    ((-1),[5,8]),
    ((1),[0,8])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage108Areas.bound55 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((830229/1000000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage108Areas.bound57 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((43584531813/62500000000),[]),
    ((-1),[5,12]),
    ((1),[0,12])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage108Areas.bound59 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((1),[6,9]),
    ((-1),[0,6]),
    ((-1),[7,8]),
    ((1),[0,8]),
    ((-93/1000),[])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage108Areas.bound60 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-93/1000),[])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage108Areas.bound62 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((1),[8,13]),
    ((-1),[0,8]),
    ((-1),[9,12]),
    ((1),[0,12]),
    ((-31739/250000),[])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage108Areas.bound68 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((92937/125000),[]),
    ((-1),[8,13]),
    ((1),[0,8]),
    ((1),[9,12]),
    ((-1),[0,12])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage108Areas.bound69 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((1),[2,3]),
    ((-1),[1,3]),
    ((-25023/250000),[])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage108Areas.bound70 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((1),[2]),
    ((-1),[1]),
    ((-279/1000),[])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage108Areas.bound72 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((720961/1000000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage108Areas.bound73 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((1),[2,5]),
    ((-1),[1,5]),
    ((-279/1000),[])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage108Areas.bound74 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage108Areas.bound76 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage108Areas.bound78 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((348041759867/1000000000000),[]),
    ((-1),[2,9]),
    ((1),[1,9])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage108Areas.bound79 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((1),[2,11]),
    ((-1),[1,11]),
    ((-279/1000),[])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage108Areas.bound80 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((322727/500000),[]),
    ((-1),[2,13]),
    ((1),[1,13])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage108Areas.bound83 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((674011/1000000),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage108Areas.bound84 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((-112017/1000000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage108Areas.bound85 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-156323/500000),[])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage108Areas.bound86 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((192960963737/200000000000),[]),
    ((-1),[5]),
    ((1),[1,5]),
    ((-1),[1,3])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage108Areas.bound87 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-93/1000),[])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage108Areas.bound88 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3]),
    ((-93/1000),[])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage108Areas.bound90 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3]),
    ((-83523/250000),[])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage108Areas.bound92 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((68683777573/100000000000),[]),
    ((-1),[11]),
    ((1),[1,11]),
    ((1),[3,10]),
    ((-1),[1,3])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage108Areas.bound93 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3]),
    ((-158523/500000),[])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage108Areas.bound94 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((660887534457/1000000000000),[]),
    ((-1),[13]),
    ((1),[1,13]),
    ((1),[3,12]),
    ((-1),[1,3])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage108Areas.bound95 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage108Areas.bound96 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage108Areas.bound98 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((496927/1000000),[]),
    ((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage108Areas.bound99 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-75391/250000),[])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage108Areas.bound102 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((887983/1000000),[]),
    ((1),[4,11]),
    ((-1),[1,11]),
    ((-1),[10]),
    ((1),[1])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage108Areas.bound103 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1]),
    ((-28891/250000),[])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage108Areas.bound104 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((701983/1000000),[]),
    ((1),[4,13]),
    ((-1),[1,13]),
    ((-1),[12]),
    ((1),[1])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage108Areas.bound105 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage108Areas.bound106 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((128637/250000),[]),
    ((-1),[1,7]),
    ((-1),[5,6]),
    ((1),[1,5])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage108Areas.bound107 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5]),
    ((-279/1000),[])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage108Areas.bound108 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-152689/1000000),[])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage108Areas.bound110 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((1),[1,13]),
    ((1),[5,12]),
    ((-1),[1,5]),
    ((-71673/500000),[])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage108Areas.bound112 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((-1),[6,9]),
    ((1),[1,9]),
    ((1),[7,8]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage108Areas.bound114 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7]),
    ((-93/1000),[])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage108Areas.bound116 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-93/1000),[])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage108Areas.bound118 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((376987/1000000),[]),
    ((-1),[6,13]),
    ((1),[1,13]),
    ((1),[7,12]),
    ((-1),[1,7])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage108Areas.bound119 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9]),
    ((-83523/250000),[])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage108Areas.bound120 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9]),
    ((-7807/25000),[])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage108Areas.bound122 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-93/1000),[])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage108Areas.bound124 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((861723/1000000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage108Areas.bound126 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((-49423353093/200000000000),[]),
    ((1),[2]),
    ((1),[3,4]),
    ((-1),[2,3])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage108Areas.bound127 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage108Areas.bound128 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((1),[7]),
    ((-1),[2,7]),
    ((-1),[3,6]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage108Areas.bound130 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((419711/1000000),[]),
    ((-1),[7]),
    ((1),[2,7]),
    ((1),[3,6]),
    ((-1),[2,3])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage108Areas.bound131 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage108Areas.bound132 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage108Areas.bound134 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((109245877423/250000000000),[]),
    ((-1),[11]),
    ((1),[2,11]),
    ((1),[3,10]),
    ((-1),[2,3])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage108Areas.bound135 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((1),[13]),
    ((-1),[2,13]),
    ((-1),[3,12]),
    ((1),[2,3]),
    ((-98869/1000000),[])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage108Areas.bound136 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((30337131499/62500000000),[]),
    ((-1),[13]),
    ((1),[2,13]),
    ((1),[3,12]),
    ((-1),[2,3])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage108Areas.bound137 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((1),[4,5]),
    ((-1),[2,5]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage108Areas.bound138 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((314617250057/500000000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage108Areas.bound139 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((1),[4,7]),
    ((-1),[2,7]),
    ((-1),[6]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage108Areas.bound140 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((23461/50000),[]),
    ((-1),[4,7]),
    ((1),[2,7]),
    ((1),[6]),
    ((-1),[2])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage108Areas.bound141 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((-1),[4,9]),
    ((1),[2,9]),
    ((1),[8]),
    ((-1),[2]),
    ((-15401/125000),[])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage108Areas.bound142 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((665570934289/1000000000000),[]),
    ((1),[4,9]),
    ((-1),[2,9]),
    ((-1),[8]),
    ((1),[2])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage108Areas.bound143 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-279/1000),[])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage108Areas.bound144 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((887983/1000000),[]),
    ((1),[4,11]),
    ((-1),[2,11]),
    ((-1),[10]),
    ((1),[2])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage108Areas.bound145 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((645693/1000000),[]),
    ((1),[4,13]),
    ((-1),[2,13]),
    ((-1),[12]),
    ((1),[2])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage108Areas.bound147 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage108Areas.bound148 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((179911701247/250000000000),[]),
    ((-1),[2,9]),
    ((-1),[5,8]),
    ((1),[2,5])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage108Areas.bound151 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor103,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor104 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-145689/1000000),[])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage108Areas.bound152 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((1),[]),
    ((-1),[2,11]),
    ((-1),[5,10]),
    ((1),[2,5])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage108Areas.bound153 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor105,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor106 : Polynomial := [((1),[2,13]),
    ((1),[5,12]),
    ((-1),[2,5]),
    ((-3203/31250),[])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage108Areas.bound154 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((-1),[6,9]),
    ((1),[2,9]),
    ((1),[7,8]),
    ((-1),[2,7]),
    ((-124349/1000000),[])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage108Areas.bound156 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-93/1000),[])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage108Areas.bound158 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((88183/200000),[]),
    ((1),[6,13]),
    ((-1),[2,13]),
    ((-1),[7,12]),
    ((1),[2,7])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage108Areas.bound161 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor109,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor110 : Polynomial := [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage108Areas.bound162 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-93/1000),[])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage108Areas.bound166 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor111,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor112 : Polynomial := [((275197809459/500000000000),[]),
    ((-1),[10,13]),
    ((1),[2,13]),
    ((1),[11,12]),
    ((-1),[2,11])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage108Areas.bound167 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((907/1000),[])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage108Areas.bound168 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor113,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor114 : Polynomial := [((-26510124231/50000000000),[]),
    ((-1),[4,5]),
    ((1),[3,4]),
    ((1),[5])]
theorem factor114_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage108Areas.bound169 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((1),[4,7]),
    ((-1),[3,4]),
    ((-1),[7]),
    ((-1),[6]),
    ((860011/1000000),[]),
    ((1),[3,6])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage108Areas.bound170 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((-78053/200000),[]),
    ((-1),[4,7]),
    ((1),[3,4]),
    ((1),[7]),
    ((1),[6]),
    ((-1),[3,6])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage108Areas.bound171 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((907/1000),[]),
    ((1),[3,8])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage108Areas.bound172 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((-431334614207/1000000000000),[]),
    ((-1),[4,9]),
    ((1),[3,4]),
    ((1),[9]),
    ((1),[8]),
    ((-1),[3,8])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage108Areas.bound173 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage108Areas.bound174 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((757991916871/500000000000),[]),
    ((1),[4,11]),
    ((-1),[3,4]),
    ((-1),[11]),
    ((-1),[10]),
    ((1),[3,10])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage108Areas.bound175 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage108Areas.bound176 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((20781/15625),[]),
    ((1),[4,13]),
    ((-1),[3,4]),
    ((-1),[13]),
    ((-1),[12]),
    ((1),[3,12])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage108Areas.bound177 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor122,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor123 : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6]),
    ((-63323/500000),[])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage108Areas.bound178 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((-1),[9]),
    ((-1),[5,8]),
    ((1),[5]),
    ((1),[3,8]),
    ((-93/1000),[])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage108Areas.bound180 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10]),
    ((-133221/1000000),[])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage108Areas.bound182 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((290537/500000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor126.eval phys := by
  have he := Stage108Areas.bound183 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor126,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor127 : Polynomial := [((1),[13]),
    ((1),[5,12]),
    ((-1),[5]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor127.eval phys := by
  have he := Stage108Areas.bound184 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor127,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor128 : Polynomial := [((3431647779/7812500000),[]),
    ((-1),[13]),
    ((-1),[5,12]),
    ((1),[5]),
    ((1),[3,12])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor128.eval phys := by
  have he := Stage108Areas.bound185 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor128,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor129 : Polynomial := [((1),[6,9]),
    ((-1),[3,6]),
    ((-1),[9]),
    ((-1),[7,8]),
    ((1),[7]),
    ((1),[3,8]),
    ((-46591/500000),[])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor129.eval phys := by
  have he := Stage108Areas.bound186 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor129,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor130 : Polynomial := [((400599344383/1000000000000),[]),
    ((-1),[6,9]),
    ((1),[3,6]),
    ((1),[9]),
    ((1),[7,8]),
    ((-1),[7]),
    ((-1),[3,8])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor130.eval phys := by
  have he := Stage108Areas.bound187 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor130,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor131 : Polynomial := [((-1),[6,13]),
    ((1),[3,6]),
    ((1),[13]),
    ((1),[7,12]),
    ((-1),[7]),
    ((-1),[3,12]),
    ((-65523/500000),[])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor131.eval phys := by
  have he := Stage108Areas.bound190 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor131,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor132 : Polynomial := [((469323/1000000),[]),
    ((1),[6,13]),
    ((-1),[3,6]),
    ((-1),[13]),
    ((-1),[7,12]),
    ((1),[7]),
    ((1),[3,12])]
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor132.eval phys := by
  have he := Stage108Areas.bound191 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor132,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor133 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor133.eval phys := by
  have he := Stage108Areas.bound192 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor133,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor134 : Polynomial := [((-1),[8,13]),
    ((1),[3,8]),
    ((1),[13]),
    ((1),[9,12]),
    ((-1),[9]),
    ((-1),[3,12]),
    ((-93023/1000000),[])]
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor134.eval phys := by
  have he := Stage108Areas.bound194 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor134,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor135 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor135.eval phys := by
  have he := Stage108Areas.bound196 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor135,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor136 : Polynomial := [((5156/15625),[]),
    ((-1),[10,13]),
    ((1),[3,10]),
    ((1),[13]),
    ((1),[11,12]),
    ((-1),[11]),
    ((-1),[3,12])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor136.eval phys := by
  have he := Stage108Areas.bound197 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor136,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor137 : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6]),
    ((-93/1000),[])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor137.eval phys := by
  have he := Stage108Areas.bound198 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor137,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor138 : Polynomial := [((57521/125000),[]),
    ((1),[4,7]),
    ((1),[5,6]),
    ((-1),[4,5]),
    ((-1),[6])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor138.eval phys := by
  have he := Stage108Areas.bound199 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor138,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor139 : Polynomial := [((15513002881/25000000000),[]),
    ((1),[4,9]),
    ((1),[5,8]),
    ((-1),[4,5]),
    ((-1),[8])]
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor139.eval phys := by
  have he := Stage108Areas.bound201 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor139,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor140 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor140.eval phys := by
  have he := Stage108Areas.bound202 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor140,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor141 : Polynomial := [((340083430537/1000000000000),[]),
    ((1),[4,11]),
    ((1),[5,10]),
    ((-1),[4,5]),
    ((-1),[10])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor141.eval phys := by
  have he := Stage108Areas.bound203 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor141,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor142 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor142.eval phys := by
  have he := Stage108Areas.bound204 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor142,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor143 : Polynomial := [((1),[6,9]),
    ((-1),[6]),
    ((-1),[4,9]),
    ((-1),[7,8]),
    ((1),[4,7]),
    ((1),[8]),
    ((-125019/1000000),[])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor143.eval phys := by
  have he := Stage108Areas.bound206 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor143,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor144 : Polynomial := [((298571/500000),[]),
    ((-1),[6,9]),
    ((1),[6]),
    ((1),[4,9]),
    ((1),[7,8]),
    ((-1),[4,7]),
    ((-1),[8])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor144.eval phys := by
  have he := Stage108Areas.bound207 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor144,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor145 : Polynomial := [((265689/500000),[]),
    ((-1),[6,13]),
    ((1),[6]),
    ((1),[4,13]),
    ((1),[7,12]),
    ((-1),[4,7]),
    ((-1),[12])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor145.eval phys := by
  have he := Stage108Areas.bound211 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor145,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor146 : Polynomial := [((386719260449/500000000000),[]),
    ((-1),[8,11]),
    ((1),[8]),
    ((1),[4,11]),
    ((1),[9,10]),
    ((-1),[4,9]),
    ((-1),[10])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor146.eval phys := by
  have he := Stage108Areas.bound213 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor146,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor147 : Polynomial := [((1),[8,13]),
    ((-1),[8]),
    ((-1),[4,13]),
    ((-1),[9,12]),
    ((1),[4,9]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor147.eval phys := by
  have he := Stage108Areas.bound214 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor147,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor148 : Polynomial := [((69587/125000),[]),
    ((-1),[8,13]),
    ((1),[8]),
    ((1),[4,13]),
    ((1),[9,12]),
    ((-1),[4,9]),
    ((-1),[12])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor148.eval phys := by
  have he := Stage108Areas.bound215 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor148,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor149 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor149.eval phys := by
  have he := Stage108Areas.bound216 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor149,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor150 : Polynomial := [((5156/15625),[]),
    ((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor150.eval phys := by
  have he := Stage108Areas.bound217 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor150,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor151 : Polynomial := [((650001/1000000),[]),
    ((-1),[6,9]),
    ((1),[5,6]),
    ((1),[7,8]),
    ((-1),[5,8])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor151.eval phys := by
  have he := Stage108Areas.bound219 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor151,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor152 : Polynomial := [((1),[6,11]),
    ((-1),[5,6]),
    ((-1),[7,10]),
    ((1),[5,10]),
    ((-10741/100000),[])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor152.eval phys := by
  have he := Stage108Areas.bound220 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor152,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor153 : Polynomial := [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10]),
    ((-2453/20000),[])]
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor153.eval phys := by
  have he := Stage108Areas.bound224 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor153,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor154 : Polynomial := [((518737/1000000),[]),
    ((-1),[8,13]),
    ((1),[7,8]),
    ((1),[6,13]),
    ((1),[9,12]),
    ((-1),[6,9]),
    ((-1),[7,12])]
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor154.eval phys := by
  have he := Stage108Areas.bound231 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor154,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor155 : Polynomial := [((1),[10,13]),
    ((-1),[7,10]),
    ((-1),[6,13]),
    ((-1),[11,12]),
    ((1),[6,11]),
    ((1),[7,12]),
    ((-93/1000),[])]
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor155.eval phys := by
  have he := Stage108Areas.bound232 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor155,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor156 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-93/1000),[])]
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor156.eval phys := by
  have he := Stage108Areas.bound234 S ht (earlier108 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor156,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor157 : Polynomial := [((1),[0]),
    ((-169771/1000000),[])]
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor157.eval phys := by
  have he : (((169771/1000000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor157,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor158 : Polynomial := [((1),[1]),
    ((-112017/1000000),[])]
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor158.eval phys := by
  have he : (((112017/1000000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor158,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor159 : Polynomial := [((349/1000),[]),
    ((-1),[1])]
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor159.eval phys := by
  have he : phys 1 ≤ (((349/1000) : ℚ) : ℝ) := (hf 1).2
  norm_num [factor159,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor160 : Polynomial := [((1),[2]),
    ((-135501/250000),[])]
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor160.eval phys := by
  have he : (((135501/250000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor160,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor161 : Polynomial := [((416489/500000),[]),
    ((-1),[2])]
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor161.eval phys := by
  have he : phys 2 ≤ (((416489/500000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor161,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor162 : Polynomial := [((1),[3]),
    ((-209463/500000),[])]
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor162.eval phys := by
  have he : (((209463/500000) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor162,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor163 : Polynomial := [((137161/200000),[]),
    ((-1),[3])]
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor163.eval phys := by
  have he : phys 3 ≤ (((137161/200000) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor163,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor164 : Polynomial := [((1),[4]),
    ((-112017/1000000),[])]
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor164.eval phys := by
  have he : (((112017/1000000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor164,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor165 : Polynomial := [((103971/200000),[]),
    ((-1),[4])]
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor165.eval phys := by
  have he : phys 4 ≤ (((103971/200000) : ℚ) : ℝ) := (hf 4).2
  norm_num [factor165,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor166 : Polynomial := [((1),[5]),
    ((-325341/500000),[])]
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor166.eval phys := by
  have he : (((325341/500000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor166,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor167 : Polynomial := [((1),[]),
    ((-1),[5])]
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor167.eval phys := by
  have he : phys 5 ≤ (((1) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor167,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor168 : Polynomial := [((1),[6]),
    ((-280547/1000000),[])]
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor168.eval phys := by
  have he : (((280547/1000000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor168,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor169 : Polynomial := [((38059/62500),[]),
    ((-1),[6])]
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor169.eval phys := by
  have he : phys 6 ≤ (((38059/62500) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor169,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor170 : Polynomial := [((1),[7]),
    ((-39327/250000),[])]
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor170.eval phys := by
  have he : (((39327/250000) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor170,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor171 : Polynomial := [((981/2000),[]),
    ((-1),[7])]
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor171.eval phys := by
  have he : phys 7 ≤ (((981/2000) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor171,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor172 : Polynomial := [((1),[8]),
    ((-190939/250000),[])]
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor172.eval phys := by
  have he : (((190939/250000) : ℚ) : ℝ) ≤ phys 8 := (hf 8).1
  norm_num [factor172,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor173 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor173.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor173,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor174 : Polynomial := [((1),[9]),
    ((-64497/500000),[])]
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor174.eval phys := by
  have he : (((64497/500000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor174,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor175 : Polynomial := [((482747/1000000),[]),
    ((-1),[9])]
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor175.eval phys := by
  have he : phys 9 ≤ (((482747/1000000) : ℚ) : ℝ) := (hf 9).2
  norm_num [factor175,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor176 : Polynomial := [((1),[10]),
    ((-296081/500000),[])]
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor176.eval phys := by
  have he : (((296081/500000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor176,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor177 : Polynomial := [((1),[]),
    ((-1),[10])]
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor177.eval phys := by
  have he : phys 10 ≤ (((1) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor177,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor178 : Polynomial := [((1),[11]),
    ((-733121/1000000),[])]
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor178.eval phys := by
  have he : (((733121/1000000) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor178,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor179 : Polynomial := [((1),[]),
    ((-1),[11])]
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor179.eval phys := by
  have he : phys 11 ≤ (((1) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor179,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor180 : Polynomial := [((1),[12]),
    ((-27007/62500),[])]
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor180.eval phys := by
  have he : (((27007/62500) : ℚ) : ℝ) ≤ phys 12 := (hf 12).1
  norm_num [factor180,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor181 : Polynomial := [((52497/62500),[]),
    ((-1),[12])]
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor181.eval phys := by
  have he : phys 12 ≤ (((52497/62500) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor181,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor182 : Polynomial := [((1),[13]),
    ((-628389/1000000),[])]
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor182.eval phys := by
  have he : (((628389/1000000) : ℚ) : ℝ) ≤ phys 13 := (hf 13).1
  norm_num [factor182,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor183 : Polynomial := [((895269/1000000),[]),
    ((-1),[13])]
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor183.eval phys := by
  have he : phys 13 ≤ (((895269/1000000) : ℚ) : ℝ) := (hf 13).2
  norm_num [factor183,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor184 : Polynomial := Stage108Coordinates.factor0
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor184.eval phys := by
  exact Stage108Coordinates.factor0_nonneg S ht hi hs

def factor185 : Polynomial := Stage108Coordinates.factor1
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor185.eval phys := by
  exact Stage108Coordinates.factor1_nonneg S ht hi hs

def factor186 : Polynomial := Stage108Coordinates.factor2
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor186.eval phys := by
  exact Stage108Coordinates.factor2_nonneg S ht hi hs

def factor187 : Polynomial := Stage108Coordinates.factor3
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor187.eval phys := by
  exact Stage108Coordinates.factor3_nonneg S ht hi hs

def factor188 : Polynomial := Stage108Coordinates.factor4
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor188.eval phys := by
  exact Stage108Coordinates.factor4_nonneg S ht hi hs

def factor189 : Polynomial := Stage108Coordinates.factor5
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor189.eval phys := by
  exact Stage108Coordinates.factor5_nonneg S ht hi hs

def factor190 : Polynomial := Stage108Coordinates.factor6
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor190.eval phys := by
  exact Stage108Coordinates.factor6_nonneg S ht hi hs

def factor191 : Polynomial := Stage108Coordinates.factor7
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor191.eval phys := by
  exact Stage108Coordinates.factor7_nonneg S ht hi hs

def factor192 : Polynomial := Stage108Coordinates.factor8
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor192.eval phys := by
  exact Stage108Coordinates.factor8_nonneg S ht hi hs

def factor193 : Polynomial := Stage108Coordinates.factor9
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor193.eval phys := by
  exact Stage108Coordinates.factor9_nonneg S ht hi hs

def factor194 : Polynomial := Stage108Coordinates.factor10
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor194.eval phys := by
  exact Stage108Coordinates.factor10_nonneg S ht hi hs

def factor195 : Polynomial := Stage108Coordinates.factor11
theorem factor195_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor195.eval phys := by
  exact Stage108Coordinates.factor11_nonneg S ht hi hs

def factor196 : Polynomial := Stage108Coordinates.factor12
theorem factor196_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor196.eval phys := by
  exact Stage108Coordinates.factor12_nonneg S ht hi hs

def factor197 : Polynomial := Stage108Coordinates.factor13
theorem factor197_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor197.eval phys := by
  exact Stage108Coordinates.factor13_nonneg S ht hi hs

def factor198 : Polynomial := Stage108Coordinates.factor14
theorem factor198_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor198.eval phys := by
  exact Stage108Coordinates.factor14_nonneg S ht hi hs

def factor199 : Polynomial := Stage108Coordinates.factor15
theorem factor199_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor199.eval phys := by
  exact Stage108Coordinates.factor15_nonneg S ht hi hs

def factor200 : Polynomial := Stage108Coordinates.factor16
theorem factor200_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor200.eval phys := by
  exact Stage108Coordinates.factor16_nonneg S ht hi hs

def factor201 : Polynomial := Stage108Coordinates.factor17
theorem factor201_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor201.eval phys := by
  exact Stage108Coordinates.factor17_nonneg S ht hi hs

def factor202 : Polynomial := Stage108Coordinates.factor18
theorem factor202_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor202.eval phys := by
  exact Stage108Coordinates.factor18_nonneg S ht hi hs

def factor203 : Polynomial := Stage108Coordinates.factor19
theorem factor203_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor203.eval phys := by
  exact Stage108Coordinates.factor19_nonneg S ht hi hs

def factor204 : Polynomial := Stage108Coordinates.factor20
theorem factor204_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor204.eval phys := by
  exact Stage108Coordinates.factor20_nonneg S ht hi hs

def factor205 : Polynomial := Stage108Coordinates.factor21
theorem factor205_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor205.eval phys := by
  exact Stage108Coordinates.factor21_nonneg S ht hi hs

def factor206 : Polynomial := Stage108Coordinates.factor22
theorem factor206_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor206.eval phys := by
  exact Stage108Coordinates.factor22_nonneg S ht hi hs

def factor207 : Polynomial := Stage108Coordinates.factor23
theorem factor207_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor207.eval phys := by
  exact Stage108Coordinates.factor23_nonneg S ht hi hs

def factor208 : Polynomial := Stage108Coordinates.factor24
theorem factor208_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor208.eval phys := by
  exact Stage108Coordinates.factor24_nonneg S ht hi hs

def factor209 : Polynomial := Stage108Coordinates.factor25
theorem factor209_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor209.eval phys := by
  exact Stage108Coordinates.factor25_nonneg S ht hi hs

def factor210 : Polynomial := Stage108Coordinates.factor26
theorem factor210_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor210.eval phys := by
  exact Stage108Coordinates.factor26_nonneg S ht hi hs

def factor211 : Polynomial := Stage108Coordinates.factor27
theorem factor211_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor211.eval phys := by
  exact Stage108Coordinates.factor27_nonneg S ht hi hs

def factor212 : Polynomial := Stage108Coordinates.factor28
theorem factor212_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor212.eval phys := by
  exact Stage108Coordinates.factor28_nonneg S ht hi hs

def factor213 : Polynomial := Stage108Coordinates.factor29
theorem factor213_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor213.eval phys := by
  exact Stage108Coordinates.factor29_nonneg S ht hi hs

def factor214 : Polynomial := Stage108Coordinates.factor30
theorem factor214_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor214.eval phys := by
  exact Stage108Coordinates.factor30_nonneg S ht hi hs

def factor215 : Polynomial := Stage108Coordinates.factor31
theorem factor215_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor215.eval phys := by
  exact Stage108Coordinates.factor31_nonneg S ht hi hs

def factor216 : Polynomial := Stage108Coordinates.factor32
theorem factor216_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor216.eval phys := by
  exact Stage108Coordinates.factor32_nonneg S ht hi hs

def factor217 : Polynomial := Stage108Coordinates.factor33
theorem factor217_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor217.eval phys := by
  exact Stage108Coordinates.factor33_nonneg S ht hi hs

def factor218 : Polynomial := Stage108Coordinates.factor34
theorem factor218_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor218.eval phys := by
  exact Stage108Coordinates.factor34_nonneg S ht hi hs

def factor219 : Polynomial := Stage108Coordinates.factor35
theorem factor219_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor219.eval phys := by
  exact Stage108Coordinates.factor35_nonneg S ht hi hs

def factor220 : Polynomial := Stage108Coordinates.factor36
theorem factor220_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor220.eval phys := by
  exact Stage108Coordinates.factor36_nonneg S ht hi hs

def factor221 : Polynomial := Stage108Coordinates.factor37
theorem factor221_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor221.eval phys := by
  exact Stage108Coordinates.factor37_nonneg S ht hi hs

def factor222 : Polynomial := Stage108Coordinates.factor38
theorem factor222_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor222.eval phys := by
  exact Stage108Coordinates.factor38_nonneg S ht hi hs

def factor223 : Polynomial := Stage108Coordinates.factor39
theorem factor223_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor223.eval phys := by
  exact Stage108Coordinates.factor39_nonneg S ht hi hs

def factor224 : Polynomial := Stage108Coordinates.factor40
theorem factor224_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor224.eval phys := by
  exact Stage108Coordinates.factor40_nonneg S ht hi hs

def factor225 : Polynomial := Stage108Coordinates.factor41
theorem factor225_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor225.eval phys := by
  exact Stage108Coordinates.factor41_nonneg S ht hi hs

def factor226 : Polynomial := Stage108Coordinates.factor42
theorem factor226_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor226.eval phys := by
  exact Stage108Coordinates.factor42_nonneg S ht hi hs

def factor227 : Polynomial := Stage108Coordinates.factor43
theorem factor227_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor227.eval phys := by
  exact Stage108Coordinates.factor43_nonneg S ht hi hs

def factor228 : Polynomial := Stage108Coordinates.factor44
theorem factor228_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor228.eval phys := by
  exact Stage108Coordinates.factor44_nonneg S ht hi hs

def factor229 : Polynomial := Stage108Coordinates.factor45
theorem factor229_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor229.eval phys := by
  exact Stage108Coordinates.factor45_nonneg S ht hi hs

def factor230 : Polynomial := Stage108Coordinates.factor46
theorem factor230_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor230.eval phys := by
  exact Stage108Coordinates.factor46_nonneg S ht hi hs

def factor231 : Polynomial := Stage108Coordinates.factor47
theorem factor231_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor231.eval phys := by
  exact Stage108Coordinates.factor47_nonneg S ht hi hs

def factor232 : Polynomial := Stage108Coordinates.factor48
theorem factor232_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given)
    (hi : Box.Holds Stage108Coordinates.initial phys) (hf : Box.Holds Stage108Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context39.facts) : 0 ≤ factor232.eval phys := by
  exact Stage108Coordinates.factor48_nonneg S ht hi hs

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
    factor232]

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
    .physical 232], [(2326100,[0,129]),
    (1410400,[0,158]),
    (4000,[0,183]),
    (19909300,[1,88]),
    (1394800,[2,63]),
    (16134400,[2,77]),
    (2727700,[2,90]),
    (7904400,[2,129]),
    (9963900,[2,164]),
    (85724200,[2,173]),
    (5200,[2,183]),
    (870500,[2,195]),
    (2736800,[3,58]),
    (93100,[4,183]),
    (1636100,[5,179]),
    (109800,[5,206]),
    (1354900,[6,49]),
    (2425300,[6,54]),
    (2365100,[6,60]),
    (759100,[6,83]),
    (767200,[6,91]),
    (109800,[6,97]),
    (7650000,[6,115]),
    (2365100,[6,120]),
    (58057000,[6,123]),
    (678300,[6,131]),
    (62881300,[6,163]),
    (58057000,[6,167]),
    (53986900,[6,172]),
    (109800,[6,175]),
    (58057000,[6,197]),
    (14526800,[6,200]),
    (28088800,[6,203]),
    (50700,[7,121]),
    (1258100,[7,155]),
    (26649700,[8,49]),
    (1475000,[8,78]),
    (17188100,[8,90]),
    (847400,[8,92]),
    (26759500,[8,129]),
    (23873000,[8,158]),
    (64278400,[8,162]),
    (1654000,[8,176]),
    (3692400,[8,202]),
    (66402100,[8,210]),
    (22992600,[9,58]),
    (18203900,[9,88]),
    (1804900,[10,49]),
    (1747400,[10,90]),
    (13300,[10,119]),
    (2402500,[10,121]),
    (2351800,[10,149]),
    (3609900,[10,155]),
    (65795200,[10,160]),
    (16693000,[11,58]),
    (22568200,[11,102]),
    (802500,[12,102]),
    (50700,[13,88]),
    (8637500,[14,77]),
    (4905800,[14,102]),
    (39000,[14,149]),
    (52400,[14,155]),
    (155700,[14,195]),
    (1837300,[15,107]),
    (267600,[15,110]),
    (101987500,[15,161]),
    (4020700,[15,177]),
    (1510400,[15,205]),
    (30960600,[16,77]),
    (7884600,[16,161]),
    (71503000,[17,58]),
    (13424900,[17,88]),
    (8200,[17,140]),
    (32700,[17,142]),
    (105581100,[18,25]),
    (50700,[18,30]),
    (50700,[18,38]),
    (50700,[18,43]),
    (4379500,[18,51]),
    (55387400,[18,56]),
    (7295400,[18,73]),
    (17934900,[18,74]),
    (810000,[18,75]),
    (25315100,[18,76]),
    (5355600,[18,85]),
    (2365100,[18,100]),
    (2458100,[18,104]),
    (1500,[18,106]),
    (13300,[18,112]),
    (86200500,[18,117]),
    (94500,[18,123]),
    (5532600,[18,124]),
    (267600,[18,133]),
    (1444400,[18,151]),
    (1349900,[18,152]),
    (267600,[18,153]),
    (41171800,[18,167]),
    (65195800,[18,171]),
    (1578300,[18,177]),
    (39000,[18,180]),
    (18900,[18,182]),
    (10471800,[18,185]),
    (105631800,[18,188]),
    (35271400,[18,190]),
    (1970900,[18,191]),
    (109800,[18,204]),
    (381500,[18,205]),
    (890100,[19,78]),
    (109800,[19,95]),
    (96841700,[19,161]),
    (59033400,[19,169]),
    (4148400,[19,179]),
    (2900400,[20,102]),
    (32700,[20,142]),
    (9000,[21,102]),
    (2727700,[21,133]),
    (108100,[22,140]),
    (32700,[23,140]),
    (32700,[24,149]),
    (7726800,[25,41]),
    (87331000,[25,212]),
    (1349900,[26,77]),
    (85092800,[26,98]),
    (1166800,[26,117]),
    (50700,[26,147]),
    (46366200,[26,160]),
    (59033400,[26,173]),
    (39000,[26,180]),
    (1721500,[26,195]),
    (1142100,[26,197]),
    (1244800,[27,155]),
    (1206300,[27,197]),
    (5505300,[28,58]),
    (3341700,[29,102]),
    (2727700,[30,133]),
    (7540200,[31,49]),
    (109800,[31,76]),
    (2365100,[31,77]),
    (32700,[31,142]),
    (691500,[31,166]),
    (109800,[31,174]),
    (116400,[31,197]),
    (7785700,[32,88]),
    (1167100,[33,58]),
    (78524700,[33,88]),
    (2365100,[34,77]),
    (1167100,[35,58]),
    (26397500,[36,161]),
    (78528700,[36,205]),
    (77050700,[36,206]),
    (65817600,[37,88]),
    (2759500,[39,58]),
    (2995300,[39,88]),
    (75500,[40,140]),
    (7293400,[41,55]),
    (940900,[41,63]),
    (26649700,[41,66]),
    (2365100,[41,68]),
    (50700,[41,70]),
    (3485700,[41,89]),
    (96019600,[41,94]),
    (26649700,[41,96]),
    (1206300,[41,105]),
    (50700,[41,112]),
    (1206300,[41,125]),
    (1475000,[41,132]),
    (37400,[41,135]),
    (1206300,[41,170]),
    (3161100,[41,178]),
    (1462900,[41,185]),
    (67405500,[41,187]),
    (7726800,[41,188]),
    (8933000,[41,189]),
    (39897800,[41,190]),
    (96019600,[41,199]),
    (1030300,[42,58]),
    (1555100,[44,58]),
    (26300,[45,142]),
    (70900,[46,155]),
    (1019800,[47,135]),
    (7785700,[48,206]),
    (1089900,[49,55]),
    (782400,[49,164]),
    (16600400,[49,167]),
    (172900,[49,183]),
    (105149900,[49,204]),
    (381500,[49,206]),
    (1804900,[50,58]),
    (267600,[50,89]),
    (8041200,[50,161]),
    (1804900,[50,201]),
    (3429000,[50,208]),
    (127200,[51,149]),
    (971200,[52,142]),
    (2727700,[53,133]),
    (19105000,[54,102]),
    (46077000,[54,133]),
    (4651300,[54,140]),
    (23148600,[54,155]),
    (1128200,[55,57]),
    (1340900,[55,58]),
    (160400,[55,111]),
    (6234000,[55,113]),
    (4151600,[55,119]),
    (551200,[55,127]),
    (45744100,[55,135]),
    (1726600,[55,137]),
    (86130300,[55,156]),
    (5183200,[55,163]),
    (3906100,[55,167]),
    (20678700,[55,183]),
    (2307500,[56,88]),
    (52669100,[56,102]),
    (142300,[56,155]),
    (57700,[57,82]),
    (3662200,[58,64]),
    (1276900,[58,66]),
    (1417700,[58,70]),
    (2497600,[58,85]),
    (10751700,[58,97]),
    (6096400,[58,104]),
    (989100,[58,106]),
    (15300,[58,107]),
    (2507700,[58,122]),
    (486400,[58,128]),
    (88602500,[58,146]),
    (82095200,[58,148]),
    (1349900,[58,154]),
    (20996800,[58,161]),
    (25959000,[58,166]),
    (71424900,[58,171]),
    (1462900,[58,174]),
    (7523100,[58,176]),
    (71605200,[58,178]),
    (106500,[58,181]),
    (416200,[58,183]),
    (40179900,[58,189]),
    (4251300,[58,194]),
    (1487400,[58,195]),
    (1617600,[58,201]),
    (3429000,[58,203]),
    (43082900,[59,121]),
    (176292300,[59,149]),
    (22732400,[59,155]),
    (1630400,[60,195]),
    (96489900,[61,147]),
    (4695900,[61,201]),
    (1349900,[62,77]),
    (42205600,[62,119]),
    (6098300,[62,140]),
    (40355200,[63,133]),
    (70000,[63,201]),
    (52300,[64,77]),
    (7412700,[64,135]),
    (7675900,[64,205]),
    (47600,[65,82]),
    (114944700,[65,133]),
    (496000,[65,140]),
    (109400,[65,149]),
    (39690500,[65,179]),
    (381500,[65,206]),
    (2286200,[67,102]),
    (1009800,[68,113]),
    (5719600,[68,127]),
    (112065000,[69,133]),
    (117000,[69,195]),
    (905200,[71,77]),
    (3987400,[71,121]),
    (2782200,[71,149]),
    (125100,[71,155]),
    (103779500,[71,179]),
    (9983400,[72,88]),
    (5387900,[74,102]),
    (4842400,[74,121]),
    (1349900,[75,77]),
    (109800,[76,116]),
    (172986600,[76,119]),
    (5937000,[76,121]),
    (2718900,[76,149]),
    (49804700,[76,160]),
    (80439300,[76,179]),
    (748800,[77,93]),
    (799300,[77,97]),
    (1215700,[77,107]),
    (119517100,[77,118]),
    (1030300,[77,123]),
    (58657900,[77,148]),
    (3193700,[77,160]),
    (2592300,[77,164]),
    (119035100,[77,166]),
    (137416600,[77,171]),
    (1614300,[77,175]),
    (694900,[77,183]),
    (6756000,[77,186]),
    (633900,[77,197]),
    (3163700,[77,198]),
    (106707900,[77,204]),
    (259300,[78,107]),
    (57308000,[78,119]),
    (160400,[78,197]),
    (1200200,[79,88]),
    (125100,[79,102]),
    (43937400,[80,121]),
    (9469600,[81,119]),
    (60937500,[82,117]),
    (25192800,[82,144]),
    (20196900,[82,162]),
    (124500,[82,202]),
    (3780900,[84,88]),
    (6272000,[85,88]),
    (134200,[86,155]),
    (457500,[87,140]),
    (4107800,[88,96]),
    (326900,[88,98]),
    (267600,[88,104]),
    (3677900,[88,116]),
    (326900,[88,118]),
    (147600,[88,150]),
    (2727700,[88,152]),
    (109785100,[88,170]),
    (4148400,[88,178]),
    (11751400,[88,188]),
    (11420900,[88,189]),
    (33443000,[88,190]),
    (7785700,[88,191]),
    (18868000,[88,192]),
    (10428500,[88,201]),
    (7785700,[88,202]),
    (326900,[88,206]),
    (81330400,[88,209]),
    (5423000,[89,195]),
    (1727500,[93,95]),
    (785700,[93,113]),
    (901700,[93,121]),
    (108100,[93,127]),
    (932700,[94,179]),
    (10700800,[94,206]),
    (20400,[95,111]),
    (605300,[95,119]),
    (1121200,[95,121]),
    (2789600,[95,127]),
    (6100800,[95,135]),
    (18711000,[95,167]),
    (178700,[95,183]),
    (4742700,[96,133]),
    (2136100,[99,142]),
    (2814900,[101,102]),
    (2841200,[102,112]),
    (4065000,[102,126]),
    (109800,[102,130]),
    (3152800,[102,136]),
    (57517500,[102,167]),
    (65991700,[102,171]),
    (18868000,[102,172]),
    (1096500,[102,174]),
    (11069400,[102,177]),
    (14960200,[102,178]),
    (121500,[102,180]),
    (3285200,[102,184]),
    (2781200,[102,187]),
    (78253800,[102,188]),
    (12066000,[102,193]),
    (20989100,[102,195]),
    (18578100,[102,200]),
    (82185500,[103,158]),
    (75500,[104,142]),
    (4702800,[105,200]),
    (274700,[107,149]),
    (1987100,[108,142]),
    (5094300,[109,140]),
    (75500,[113,140]),
    (8415100,[113,158]),
    (725300,[113,164]),
    (89650500,[113,177]),
    (93597600,[114,149]),
    (683200,[114,155]),
    (2994100,[116,134]),
    (1230600,[116,142]),
    (2994100,[117,155]),
    (18868000,[117,197]),
    (92395900,[119,142]),
    (4289800,[119,161]),
    (10821000,[119,162]),
    (19685100,[119,166]),
    (2993200,[119,195]),
    (8847800,[119,197]),
    (877300,[121,125]),
    (94531900,[121,141]),
    (1394800,[121,157]),
    (3547900,[121,166]),
    (179800,[121,168]),
    (2282300,[121,204]),
    (414700,[121,210]),
    (2663500,[126,183]),
    (50009100,[127,164]),
    (172500,[127,195]),
    (109800,[129,137]),
    (1215700,[129,155]),
    (1757400,[131,140]),
    (2209000,[132,201]),
    (58657900,[133,145]),
    (20000400,[133,167]),
    (108322200,[133,171]),
    (2282300,[133,183]),
    (4742700,[133,187]),
    (4742700,[133,190]),
    (79654800,[135,143]),
    (50157400,[135,164]),
    (30200,[135,195]),
    (2169300,[135,197]),
    (2288400,[137,158]),
    (6648600,[138,179]),
    (381500,[138,206]),
    (3704500,[139,179]),
    (436000,[140,160]),
    (2578700,[140,168]),
    (118806300,[140,171]),
    (19002600,[140,175]),
    (50298500,[140,181]),
    (210255500,[140,183]),
    (2493500,[140,196]),
    (785700,[140,197]),
    (499700,[140,200]),
    (997800,[140,204]),
    (724200,[142,157]),
    (523900,[142,163]),
    (166200,[142,169]),
    (50298500,[142,176]),
    (211959500,[142,178]),
    (77500,[142,194]),
    (113200,[142,196]),
    (3800,[142,200]),
    (137518900,[142,210]),
    (2282300,[147,162]),
    (2212300,[149,157]),
    (20942800,[149,162]),
    (212485100,[149,166]),
    (1377800,[149,197]),
    (1406100,[149,201]),
    (2282300,[149,204]),
    (138111500,[149,210]),
    (986900,[155,157]),
    (2613000,[155,162]),
    (2056600,[155,165]),
    (30200,[155,196]),
    (2073100,[155,202]),
    (137416600,[155,210]),
    (48612400,[157,173]),
    (89631700,[158,175]),
    (846100,[158,195]),
    (16927200,[159,179]),
    (112354500,[160,206]),
    (59212100,[161,174]),
    (153187700,[161,186]),
    (24633700,[162,173]),
    (2851600,[162,195]),
    (241100,[162,206]),
    (52988600,[165,179]),
    (639400,[165,195]),
    (19780100,[166,173]),
    (81197400,[167,195]),
    (433500,[167,197]),
    (1535200,[167,206]),
    (4843300,[168,179]),
    (13510500,[171,195]),
    (115738300,[173,201]),
    (18255700,[176,201]),
    (18873000,[176,212]),
    (5302100,[177,195]),
    (25481800,[177,200]),
    (1260300,[179,193]),
    (4539100,[179,202]),
    (2471900,[179,207]),
    (3292000,[179,210]),
    (33950000,[179,211]),
    (160400,[180,197]),
    (26000,[180,212]),
    (4625600,[183,195]),
    (12000,[183,197]),
    (7184000,[187,212]),
    (87331000,[188,212]),
    (87331000,[189,212]),
    (93115000,[190,212]),
    (7650000,[191,212]),
    (4258400,[193,195]),
    (118300,[193,200]),
    (47500,[193,206]),
    (269200,[195,196]),
    (93461500,[195,204]),
    (414500,[195,208]),
    (170,[195,213]),
    (4800500,[197,202]),
    (5098200,[197,206]),
    (1173900,[198,206]),
    (1263300,[200,200]),
    (413900,[200,208]),
    (549700,[201,201]),
    (1089900,[201,202]),
    (819000,[202,202]),
    (1096000,[203,212]),
    (326900,[205,205]),
    (326900,[205,206]),
    (10620100,[179,214]),
    (14602100,[179,215]),
    (555000,[179,216]),
    (12530100,[179,217]),
    (4600,[170,218]),
    (3178500,[179,219]),
    (1586300,[179,220]),
    (18443800,[173,221]),
    (675800,[179,222]),
    (1179200,[170,223]),
    (11326400,[179,224]),
    (905600,[163,225]),
    (6700,[183,225]),
    (122300,[179,226]),
    (600,[164,227]),
    (982700,[179,228]),
    (6700,[179,229]),
    (707900,[157,230]),
    (2001700,[162,230]),
    (134327100,[170,230]),
    (2231000,[179,231]),
    (26182400,[179,232])]⟩

theorem combination_checked : combination.check factors Stage108Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context39.given) : False := by
  have hi := Stage108Coordinates.initial_holds S ht hg
  have hf := Stage108Coordinates.final_holds S ht hg
  have hs := Context39.facts_hold S ht hg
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
    factor232_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage108Weighted
