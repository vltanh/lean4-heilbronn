module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage113Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage113Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 113 of the triangular catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage113Weighted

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

theorem earlier113 (hg : AllHold (SFact.Holds W) Context40.given) :
    AllHold (SFact.Holds W) Context40.given := by
  have he : Context40.given.all (Context40.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((113909675117/250000000000),[]),
    ((1),[0,1]),
    ((-1),[0,2])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage113Areas.bound1 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-279/1000),[])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage113Areas.bound2 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor1,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor2 : Polynomial := [((650770133/1000000000),[]),
    ((-1),[1,3]),
    ((1),[0,1]),
    ((-1),[0])]
theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage113Areas.bound3 S ht (earlier113 hg)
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
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage113Areas.bound4 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor3,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor4 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage113Areas.bound6 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((289749921/1000000000),[]),
    ((-1),[1,5]),
    ((1),[0,1])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage113Areas.bound7 S ht (earlier113 hg)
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
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage113Areas.bound8 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor6,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor7 : Polynomial := [((18550022377/50000000000),[]),
    ((-1),[1,7]),
    ((1),[0,1]),
    ((-1),[0,6])]
theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage113Areas.bound9 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor7,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor8 : Polynomial := [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8]),
    ((-279/1000),[])]
theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage113Areas.bound10 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((615270470903/1000000000000),[]),
    ((-1),[1,9]),
    ((1),[0,1]),
    ((-1),[0,8])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage113Areas.bound11 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((190106047/250000000),[]),
    ((-1),[1,11]),
    ((1),[0,1]),
    ((-1),[0,10])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage113Areas.bound13 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0]),
    ((-304917/1000000),[])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage113Areas.bound16 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((338408188513/500000000000),[]),
    ((-1),[2,3]),
    ((1),[0,2]),
    ((-1),[0])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage113Areas.bound17 S ht (earlier113 hg)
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
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage113Areas.bound18 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((779818795167/1000000000000),[]),
    ((-1),[2]),
    ((1),[0,2]),
    ((-1),[0,4])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage113Areas.bound19 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-153273/500000),[])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage113Areas.bound20 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((345781245981/500000000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage113Areas.bound21 S ht (earlier113 hg)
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
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage113Areas.bound22 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor17,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor18 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-77503/250000),[])]
theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage113Areas.bound24 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((137774695259/250000000000),[]),
    ((-1),[2,9]),
    ((1),[0,2]),
    ((-1),[0,8])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage113Areas.bound25 S ht (earlier113 hg)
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
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage113Areas.bound26 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((117316737467/125000000000),[]),
    ((-1),[2,11]),
    ((1),[0,2]),
    ((-1),[0,10])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage113Areas.bound27 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((1),[2,13]),
    ((-1),[0,2]),
    ((1),[0,12]),
    ((-283671/1000000),[])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage113Areas.bound28 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((-39536119127/200000000000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage113Areas.bound31 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((830229/1000000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage113Areas.bound33 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage113Areas.bound34 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage113Areas.bound36 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10]),
    ((-127199/1000000),[])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage113Areas.bound38 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((68268887689/100000000000),[]),
    ((-1),[11]),
    ((1),[0]),
    ((1),[3,10]),
    ((-1),[0,10])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage113Areas.bound39 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((7722939183/12500000000),[]),
    ((-1),[13]),
    ((1),[0]),
    ((1),[3,12]),
    ((-1),[0,12])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage113Areas.bound41 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage113Areas.bound42 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((86319739359/200000000000),[]),
    ((-1),[4,5]),
    ((1),[0,4])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage113Areas.bound43 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6]),
    ((-93/1000),[])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage113Areas.bound44 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((170285425467/200000000000),[]),
    ((1),[4,9]),
    ((-1),[0,4]),
    ((-1),[8]),
    ((1),[0,8])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage113Areas.bound47 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-93/1000),[])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage113Areas.bound48 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((15342484461/20000000000),[]),
    ((1),[4,11]),
    ((-1),[0,4]),
    ((-1),[10]),
    ((1),[0,10])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage113Areas.bound49 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-93/1000),[])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage113Areas.bound50 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-60273/500000),[])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage113Areas.bound52 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((830229/1000000),[]),
    ((-1),[5,8]),
    ((1),[0,8])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage113Areas.bound55 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((1),[5,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage113Areas.bound56 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((830229/1000000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage113Areas.bound57 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((1),[6,9]),
    ((-1),[0,6]),
    ((-1),[7,8]),
    ((1),[0,8]),
    ((-93/1000),[])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage113Areas.bound60 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((22977/40000),[]),
    ((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage113Areas.bound63 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((1),[2,3]),
    ((-1),[1,3]),
    ((-93/1000),[])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage113Areas.bound70 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((98887731721/200000000000),[]),
    ((-1),[2,3]),
    ((1),[1,3])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage113Areas.bound71 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((720961/1000000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage113Areas.bound73 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage113Areas.bound76 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((360591/1000000),[]),
    ((-1),[2,7]),
    ((1),[1,7])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage113Areas.bound77 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage113Areas.bound78 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((348041759867/1000000000000),[]),
    ((-1),[2,9]),
    ((1),[1,9])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage113Areas.bound79 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((1),[2,11]),
    ((-1),[1,11]),
    ((-93/1000),[])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage113Areas.bound80 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((720961/1000000),[]),
    ((-1),[2,11]),
    ((1),[1,11])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage113Areas.bound81 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((170991/250000),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage113Areas.bound84 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((-112017/1000000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage113Areas.bound85 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-7803/25000),[])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage113Areas.bound86 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((192960963737/200000000000),[]),
    ((-1),[5]),
    ((1),[1,5]),
    ((-1),[1,3])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage113Areas.bound87 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-93/1000),[])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage113Areas.bound88 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((399743/1000000),[]),
    ((-1),[7]),
    ((1),[1,7]),
    ((1),[3,6]),
    ((-1),[1,3])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage113Areas.bound89 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3]),
    ((-93/1000),[])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage113Areas.bound90 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((494438702213/1000000000000),[]),
    ((1),[9]),
    ((-1),[1,9]),
    ((-1),[3,8]),
    ((1),[1,3])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage113Areas.bound91 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3]),
    ((-3041/31250),[])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage113Areas.bound92 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage113Areas.bound96 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((103971/200000),[]),
    ((-1),[4,5]),
    ((1),[1,5]),
    ((-1),[1])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage113Areas.bound97 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage113Areas.bound98 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((496927/1000000),[]),
    ((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage113Areas.bound99 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((887983/1000000),[]),
    ((1),[4,9]),
    ((-1),[1,9]),
    ((-1),[8]),
    ((1),[1])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage113Areas.bound101 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-13641/40000),[])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage113Areas.bound102 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((887983/1000000),[]),
    ((1),[4,11]),
    ((-1),[1,11]),
    ((-1),[10]),
    ((1),[1])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage113Areas.bound103 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage113Areas.bound106 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5]),
    ((-279/1000),[])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage113Areas.bound108 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((942058870699/1000000000000),[]),
    ((-1),[1,9]),
    ((-1),[5,8]),
    ((1),[1,5])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage113Areas.bound109 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-15629/50000),[])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage113Areas.bound110 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((1),[]),
    ((-1),[1,11]),
    ((-1),[5,10]),
    ((1),[1,5])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage113Areas.bound111 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((-1),[6,9]),
    ((1),[1,9]),
    ((1),[7,8]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage113Areas.bound114 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((195959/500000),[]),
    ((1),[6,9]),
    ((-1),[1,9]),
    ((-1),[7,8]),
    ((1),[1,7])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage113Areas.bound115 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage113Areas.bound116 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9]),
    ((-93/1000),[])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage113Areas.bound118 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((82604717587/100000000000),[]),
    ((-1),[8,11]),
    ((1),[1,11]),
    ((1),[9,10]),
    ((-1),[1,9])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage113Areas.bound119 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((859723/1000000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage113Areas.bound122 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3]),
    ((-24697/250000),[])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage113Areas.bound124 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((41485252661/50000000000),[]),
    ((-1),[5]),
    ((1),[2,5]),
    ((-1),[2,3])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage113Areas.bound125 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((1),[7]),
    ((-1),[2,7]),
    ((-1),[3,6]),
    ((1),[2,3]),
    ((-118917/1000000),[])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage113Areas.bound126 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((108173/250000),[]),
    ((-1),[7]),
    ((1),[2,7]),
    ((1),[3,6]),
    ((-1),[2,3])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage113Areas.bound127 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage113Areas.bound128 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((63754302689/250000000000),[]),
    ((1),[9]),
    ((-1),[2,9]),
    ((-1),[3,8]),
    ((1),[2,3])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage113Areas.bound129 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage113Areas.bound130 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((109245877423/250000000000),[]),
    ((-1),[11]),
    ((1),[2,11]),
    ((1),[3,10]),
    ((-1),[2,3])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage113Areas.bound131 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((1),[4,5]),
    ((-1),[2,5]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage113Areas.bound134 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((314617250057/500000000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage113Areas.bound135 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((31207/62500),[]),
    ((-1),[4,7]),
    ((1),[2,7]),
    ((1),[6]),
    ((-1),[2])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage113Areas.bound137 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((-1),[4,9]),
    ((1),[2,9]),
    ((1),[8]),
    ((-1),[2]),
    ((-102589/1000000),[])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage113Areas.bound138 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((665570934289/1000000000000),[]),
    ((1),[4,9]),
    ((-1),[2,9]),
    ((-1),[8]),
    ((1),[2])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage113Areas.bound139 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-79911/500000),[])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage113Areas.bound140 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((887983/1000000),[]),
    ((1),[4,11]),
    ((-1),[2,11]),
    ((-1),[10]),
    ((1),[2])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage113Areas.bound141 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage113Areas.bound142 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((682902031503/1000000000000),[]),
    ((1),[4,13]),
    ((-1),[2,13]),
    ((-1),[12]),
    ((1),[2])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage113Areas.bound143 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage113Areas.bound144 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((1),[2,9]),
    ((1),[5,8]),
    ((-1),[2,5]),
    ((-100439/1000000),[])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage113Areas.bound146 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((179911701247/250000000000),[]),
    ((-1),[2,9]),
    ((-1),[5,8]),
    ((1),[2,5])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage113Areas.bound147 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-48049/500000),[])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage113Areas.bound148 S ht (earlier113 hg)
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
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage113Areas.bound149 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((-1),[6,9]),
    ((1),[2,9]),
    ((1),[7,8]),
    ((-1),[2,7]),
    ((-31003/250000),[])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage113Areas.bound152 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((365099/1000000),[]),
    ((1),[6,9]),
    ((-1),[2,9]),
    ((-1),[7,8]),
    ((1),[2,7])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage113Areas.bound153 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-93/1000),[])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage113Areas.bound154 S ht (earlier113 hg)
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
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage113Areas.bound158 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((57884956781/125000000000),[]),
    ((-1),[8,13]),
    ((1),[2,13]),
    ((1),[9,12]),
    ((-1),[2,9])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage113Areas.bound161 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor105,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor106 : Polynomial := [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((907/1000),[])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage113Areas.bound162 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((-26510124231/50000000000),[]),
    ((-1),[4,5]),
    ((1),[3,4]),
    ((1),[5])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage113Areas.bound163 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((1),[4,7]),
    ((-1),[3,4]),
    ((-1),[7]),
    ((-1),[6]),
    ((217491/250000),[]),
    ((1),[3,6])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage113Areas.bound164 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((-327237/1000000),[]),
    ((-1),[4,7]),
    ((1),[3,4]),
    ((1),[7]),
    ((1),[6]),
    ((-1),[3,6])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage113Areas.bound165 S ht (earlier113 hg)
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
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage113Areas.bound166 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((-431334614207/1000000000000),[]),
    ((-1),[4,9]),
    ((1),[3,4]),
    ((1),[9]),
    ((1),[8]),
    ((-1),[3,8])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage113Areas.bound167 S ht (earlier113 hg)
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
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage113Areas.bound168 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((757991916871/500000000000),[]),
    ((1),[4,11]),
    ((-1),[3,4]),
    ((-1),[11]),
    ((-1),[10]),
    ((1),[3,10])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage113Areas.bound169 S ht (earlier113 hg)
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
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage113Areas.bound170 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((20781/15625),[]),
    ((1),[4,13]),
    ((-1),[3,4]),
    ((-1),[13]),
    ((-1),[12]),
    ((1),[3,12])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage113Areas.bound171 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6]),
    ((-3153/25000),[])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage113Areas.bound172 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((715707/1000000),[]),
    ((1),[7]),
    ((1),[5,6]),
    ((-1),[5]),
    ((-1),[3,6])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage113Areas.bound173 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((-1),[9]),
    ((-1),[5,8]),
    ((1),[5]),
    ((1),[3,8]),
    ((-93/1000),[])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage113Areas.bound174 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((290537/500000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage113Areas.bound177 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((1),[13]),
    ((1),[5,12]),
    ((-1),[5]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage113Areas.bound178 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((3431647779/7812500000),[]),
    ((-1),[13]),
    ((-1),[5,12]),
    ((1),[5]),
    ((1),[3,12])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage113Areas.bound179 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((1),[6,9]),
    ((-1),[3,6]),
    ((-1),[9]),
    ((-1),[7,8]),
    ((1),[7]),
    ((1),[3,8]),
    ((-93/1000),[])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage113Areas.bound180 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor122,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor123 : Polynomial := [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10]),
    ((-5963/50000),[])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage113Areas.bound182 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((555121/1000000),[]),
    ((1),[6,11]),
    ((-1),[3,6]),
    ((-1),[11]),
    ((-1),[7,10]),
    ((1),[7]),
    ((1),[3,10])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage113Areas.bound183 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((257371/500000),[]),
    ((1),[6,13]),
    ((-1),[3,6]),
    ((-1),[13]),
    ((-1),[7,12]),
    ((1),[7]),
    ((1),[3,12])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage113Areas.bound185 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor126.eval phys := by
  have he := Stage113Areas.bound186 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor126,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor127 : Polynomial := [((-1),[8,13]),
    ((1),[3,8]),
    ((1),[13]),
    ((1),[9,12]),
    ((-1),[9]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor127.eval phys := by
  have he := Stage113Areas.bound188 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor127,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor128 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor128.eval phys := by
  have he := Stage113Areas.bound190 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor128,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor129 : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6]),
    ((-93/1000),[])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor129.eval phys := by
  have he := Stage113Areas.bound192 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor129,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor130 : Polynomial := [((223291/500000),[]),
    ((1),[4,7]),
    ((1),[5,6]),
    ((-1),[4,5]),
    ((-1),[6])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor130.eval phys := by
  have he := Stage113Areas.bound193 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor130,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor131 : Polynomial := [((-1),[4,9]),
    ((-1),[5,8]),
    ((1),[4,5]),
    ((1),[8]),
    ((-93/1000),[])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor131.eval phys := by
  have he := Stage113Areas.bound194 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor131,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor132 : Polynomial := [((15513002881/25000000000),[]),
    ((1),[4,9]),
    ((1),[5,8]),
    ((-1),[4,5]),
    ((-1),[8])]
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor132.eval phys := by
  have he := Stage113Areas.bound195 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor132,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor133 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor133.eval phys := by
  have he := Stage113Areas.bound196 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor133,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor134 : Polynomial := [((340083430537/1000000000000),[]),
    ((1),[4,11]),
    ((1),[5,10]),
    ((-1),[4,5]),
    ((-1),[10])]
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor134.eval phys := by
  have he := Stage113Areas.bound197 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor134,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor135 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor135.eval phys := by
  have he := Stage113Areas.bound198 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor135,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor136 : Polynomial := [((304999480251/1000000000000),[]),
    ((1),[4,13]),
    ((1),[5,12]),
    ((-1),[4,5]),
    ((-1),[12])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor136.eval phys := by
  have he := Stage113Areas.bound199 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor136,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor137 : Polynomial := [((338191/500000),[]),
    ((-1),[6,9]),
    ((1),[6]),
    ((1),[4,9]),
    ((1),[7,8]),
    ((-1),[4,7]),
    ((-1),[8])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor137.eval phys := by
  have he := Stage113Areas.bound201 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor137,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor138 : Polynomial := [((14143/25000),[]),
    ((-1),[6,13]),
    ((1),[6]),
    ((1),[4,13]),
    ((1),[7,12]),
    ((-1),[4,7]),
    ((-1),[12])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor138.eval phys := by
  have he := Stage113Areas.bound205 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor138,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor139 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor139.eval phys := by
  have he := Stage113Areas.bound210 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor139,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor140 : Polynomial := [((1),[6,9]),
    ((-1),[5,6]),
    ((-1),[7,8]),
    ((1),[5,8]),
    ((-93/1000),[])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor140.eval phys := by
  have he := Stage113Areas.bound212 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor140,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor141 : Polynomial := [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10]),
    ((-93/1000),[])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor141.eval phys := by
  have he := Stage113Areas.bound218 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor141,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor142 : Polynomial := [((10668435609/15625000000),[]),
    ((-1),[8,13]),
    ((1),[5,8]),
    ((1),[9,12]),
    ((-1),[5,12])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor142.eval phys := by
  have he := Stage113Areas.bound221 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor142,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor143 : Polynomial := [((1),[8,11]),
    ((-1),[7,8]),
    ((-1),[6,11]),
    ((-1),[9,10]),
    ((1),[6,9]),
    ((1),[7,10]),
    ((-107269/1000000),[])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor143.eval phys := by
  have he := Stage113Areas.bound222 S ht (earlier113 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor143,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor144 : Polynomial := [((157997/250000),[]),
    ((-1),[0])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor144.eval phys := by
  have he : phys 0 ≤ (((157997/250000) : ℚ) : ℝ) := (hf 0).2
  norm_num [factor144,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor145 : Polynomial := [((1),[1]),
    ((-112017/1000000),[])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor145.eval phys := by
  have he : (((112017/1000000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor145,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor146 : Polynomial := [((349/1000),[]),
    ((-1),[1])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor146.eval phys := by
  have he : phys 1 ≤ (((349/1000) : ℚ) : ℝ) := (hf 1).2
  norm_num [factor146,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor147 : Polynomial := [((1),[2]),
    ((-135501/250000),[])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor147.eval phys := by
  have he : (((135501/250000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor147,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor148 : Polynomial := [((416489/500000),[]),
    ((-1),[2])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor148.eval phys := by
  have he : phys 2 ≤ (((416489/500000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor148,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor149 : Polynomial := [((1),[3]),
    ((-209463/500000),[])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor149.eval phys := by
  have he : (((209463/500000) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor149,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor150 : Polynomial := [((137161/200000),[]),
    ((-1),[3])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor150.eval phys := by
  have he : phys 3 ≤ (((137161/200000) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor150,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor151 : Polynomial := [((1),[4]),
    ((-112017/1000000),[])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor151.eval phys := by
  have he : (((112017/1000000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor151,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor152 : Polynomial := [((103971/200000),[]),
    ((-1),[4])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor152.eval phys := by
  have he : phys 4 ≤ (((103971/200000) : ℚ) : ℝ) := (hf 4).2
  norm_num [factor152,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor153 : Polynomial := [((1),[5]),
    ((-325341/500000),[])]
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor153.eval phys := by
  have he : (((325341/500000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor153,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor154 : Polynomial := [((1),[]),
    ((-1),[5])]
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor154.eval phys := by
  have he : phys 5 ≤ (((1) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor154,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor155 : Polynomial := [((1),[6]),
    ((-205017/1000000),[])]
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor155.eval phys := by
  have he : (((205017/1000000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor155,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor156 : Polynomial := [((38059/62500),[]),
    ((-1),[6])]
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor156.eval phys := by
  have he : phys 6 ≤ (((38059/62500) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor156,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor157 : Polynomial := [((1),[7]),
    ((-39327/250000),[])]
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor157.eval phys := by
  have he : (((39327/250000) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor157,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor158 : Polynomial := [((63549/125000),[]),
    ((-1),[7])]
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor158.eval phys := by
  have he : phys 7 ≤ (((63549/125000) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor158,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor159 : Polynomial := [((1),[8]),
    ((-190939/250000),[])]
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor159.eval phys := by
  have he : (((190939/250000) : ℚ) : ℝ) ≤ phys 8 := (hf 8).1
  norm_num [factor159,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor160 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor160.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor160,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor161 : Polynomial := [((1),[9]),
    ((-64497/500000),[])]
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor161.eval phys := by
  have he : (((64497/500000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor161,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor162 : Polynomial := [((482747/1000000),[]),
    ((-1),[9])]
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor162.eval phys := by
  have he : phys 9 ≤ (((482747/1000000) : ℚ) : ℝ) := (hf 9).2
  norm_num [factor162,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor163 : Polynomial := [((1),[10]),
    ((-296081/500000),[])]
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor163.eval phys := by
  have he : (((296081/500000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor163,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor164 : Polynomial := [((1),[]),
    ((-1),[10])]
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor164.eval phys := by
  have he : phys 10 ≤ (((1) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor164,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor165 : Polynomial := [((1),[11]),
    ((-733121/1000000),[])]
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor165.eval phys := by
  have he : (((733121/1000000) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor165,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor166 : Polynomial := [((1),[]),
    ((-1),[11])]
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor166.eval phys := by
  have he : phys 11 ≤ (((1) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor166,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor167 : Polynomial := [((1),[12]),
    ((-27007/62500),[])]
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor167.eval phys := by
  have he : (((27007/62500) : ℚ) : ℝ) ≤ phys 12 := (hf 12).1
  norm_num [factor167,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor168 : Polynomial := [((52497/62500),[]),
    ((-1),[12])]
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor168.eval phys := by
  have he : phys 12 ≤ (((52497/62500) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor168,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor169 : Polynomial := Stage113Coordinates.factor0
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor169.eval phys := by
  exact Stage113Coordinates.factor0_nonneg S ht hi hs

def factor170 : Polynomial := Stage113Coordinates.factor1
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor170.eval phys := by
  exact Stage113Coordinates.factor1_nonneg S ht hi hs

def factor171 : Polynomial := Stage113Coordinates.factor2
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor171.eval phys := by
  exact Stage113Coordinates.factor2_nonneg S ht hi hs

def factor172 : Polynomial := Stage113Coordinates.factor3
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor172.eval phys := by
  exact Stage113Coordinates.factor3_nonneg S ht hi hs

def factor173 : Polynomial := Stage113Coordinates.factor4
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor173.eval phys := by
  exact Stage113Coordinates.factor4_nonneg S ht hi hs

def factor174 : Polynomial := Stage113Coordinates.factor5
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor174.eval phys := by
  exact Stage113Coordinates.factor5_nonneg S ht hi hs

def factor175 : Polynomial := Stage113Coordinates.factor6
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor175.eval phys := by
  exact Stage113Coordinates.factor6_nonneg S ht hi hs

def factor176 : Polynomial := Stage113Coordinates.factor7
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor176.eval phys := by
  exact Stage113Coordinates.factor7_nonneg S ht hi hs

def factor177 : Polynomial := Stage113Coordinates.factor8
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor177.eval phys := by
  exact Stage113Coordinates.factor8_nonneg S ht hi hs

def factor178 : Polynomial := Stage113Coordinates.factor9
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor178.eval phys := by
  exact Stage113Coordinates.factor9_nonneg S ht hi hs

def factor179 : Polynomial := Stage113Coordinates.factor10
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor179.eval phys := by
  exact Stage113Coordinates.factor10_nonneg S ht hi hs

def factor180 : Polynomial := Stage113Coordinates.factor11
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor180.eval phys := by
  exact Stage113Coordinates.factor11_nonneg S ht hi hs

def factor181 : Polynomial := Stage113Coordinates.factor12
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor181.eval phys := by
  exact Stage113Coordinates.factor12_nonneg S ht hi hs

def factor182 : Polynomial := Stage113Coordinates.factor13
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor182.eval phys := by
  exact Stage113Coordinates.factor13_nonneg S ht hi hs

def factor183 : Polynomial := Stage113Coordinates.factor14
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor183.eval phys := by
  exact Stage113Coordinates.factor14_nonneg S ht hi hs

def factor184 : Polynomial := Stage113Coordinates.factor15
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor184.eval phys := by
  exact Stage113Coordinates.factor15_nonneg S ht hi hs

def factor185 : Polynomial := Stage113Coordinates.factor16
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor185.eval phys := by
  exact Stage113Coordinates.factor16_nonneg S ht hi hs

def factor186 : Polynomial := Stage113Coordinates.factor17
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor186.eval phys := by
  exact Stage113Coordinates.factor17_nonneg S ht hi hs

def factor187 : Polynomial := Stage113Coordinates.factor18
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor187.eval phys := by
  exact Stage113Coordinates.factor18_nonneg S ht hi hs

def factor188 : Polynomial := Stage113Coordinates.factor19
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor188.eval phys := by
  exact Stage113Coordinates.factor19_nonneg S ht hi hs

def factor189 : Polynomial := Stage113Coordinates.factor20
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor189.eval phys := by
  exact Stage113Coordinates.factor20_nonneg S ht hi hs

def factor190 : Polynomial := Stage113Coordinates.factor21
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor190.eval phys := by
  exact Stage113Coordinates.factor21_nonneg S ht hi hs

def factor191 : Polynomial := Stage113Coordinates.factor22
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor191.eval phys := by
  exact Stage113Coordinates.factor22_nonneg S ht hi hs

def factor192 : Polynomial := Stage113Coordinates.factor23
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor192.eval phys := by
  exact Stage113Coordinates.factor23_nonneg S ht hi hs

def factor193 : Polynomial := Stage113Coordinates.factor24
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor193.eval phys := by
  exact Stage113Coordinates.factor24_nonneg S ht hi hs

def factor194 : Polynomial := Stage113Coordinates.factor25
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor194.eval phys := by
  exact Stage113Coordinates.factor25_nonneg S ht hi hs

def factor195 : Polynomial := Stage113Coordinates.factor26
theorem factor195_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor195.eval phys := by
  exact Stage113Coordinates.factor26_nonneg S ht hi hs

def factor196 : Polynomial := Stage113Coordinates.factor27
theorem factor196_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor196.eval phys := by
  exact Stage113Coordinates.factor27_nonneg S ht hi hs

def factor197 : Polynomial := Stage113Coordinates.factor28
theorem factor197_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor197.eval phys := by
  exact Stage113Coordinates.factor28_nonneg S ht hi hs

def factor198 : Polynomial := Stage113Coordinates.factor29
theorem factor198_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor198.eval phys := by
  exact Stage113Coordinates.factor29_nonneg S ht hi hs

def factor199 : Polynomial := Stage113Coordinates.factor30
theorem factor199_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor199.eval phys := by
  exact Stage113Coordinates.factor30_nonneg S ht hi hs

def factor200 : Polynomial := Stage113Coordinates.factor31
theorem factor200_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor200.eval phys := by
  exact Stage113Coordinates.factor31_nonneg S ht hi hs

def factor201 : Polynomial := Stage113Coordinates.factor32
theorem factor201_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor201.eval phys := by
  exact Stage113Coordinates.factor32_nonneg S ht hi hs

def factor202 : Polynomial := Stage113Coordinates.factor33
theorem factor202_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor202.eval phys := by
  exact Stage113Coordinates.factor33_nonneg S ht hi hs

def factor203 : Polynomial := Stage113Coordinates.factor34
theorem factor203_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor203.eval phys := by
  exact Stage113Coordinates.factor34_nonneg S ht hi hs

def factor204 : Polynomial := Stage113Coordinates.factor35
theorem factor204_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor204.eval phys := by
  exact Stage113Coordinates.factor35_nonneg S ht hi hs

def factor205 : Polynomial := Stage113Coordinates.factor36
theorem factor205_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor205.eval phys := by
  exact Stage113Coordinates.factor36_nonneg S ht hi hs

def factor206 : Polynomial := Stage113Coordinates.factor37
theorem factor206_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor206.eval phys := by
  exact Stage113Coordinates.factor37_nonneg S ht hi hs

def factor207 : Polynomial := Stage113Coordinates.factor38
theorem factor207_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor207.eval phys := by
  exact Stage113Coordinates.factor38_nonneg S ht hi hs

def factor208 : Polynomial := Stage113Coordinates.factor39
theorem factor208_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor208.eval phys := by
  exact Stage113Coordinates.factor39_nonneg S ht hi hs

def factor209 : Polynomial := Stage113Coordinates.factor40
theorem factor209_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor209.eval phys := by
  exact Stage113Coordinates.factor40_nonneg S ht hi hs

def factor210 : Polynomial := Stage113Coordinates.factor41
theorem factor210_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor210.eval phys := by
  exact Stage113Coordinates.factor41_nonneg S ht hi hs

def factor211 : Polynomial := Stage113Coordinates.factor42
theorem factor211_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given)
    (hi : Box.Holds Stage113Coordinates.initial phys) (hf : Box.Holds Stage113Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context40.facts) : 0 ≤ factor211.eval phys := by
  exact Stage113Coordinates.factor42_nonneg S ht hi hs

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
    factor211]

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
    .physical 211], [(201300,[0,83]),
    (16709900,[1,17]),
    (76400,[1,46]),
    (67136300,[1,147]),
    (37000,[2,191]),
    (16671600,[3,41]),
    (42500,[3,75]),
    (102300,[4,5]),
    (713500,[4,58]),
    (365200,[4,102]),
    (51600,[4,122]),
    (71400,[5,180]),
    (35800,[6,15]),
    (1200,[6,26]),
    (25200,[6,46]),
    (593800,[6,48]),
    (80400,[6,65]),
    (204600,[6,70]),
    (1738200,[6,98]),
    (17976900,[6,102]),
    (115300,[6,110]),
    (50400,[6,122]),
    (42500,[6,126]),
    (57845600,[6,147]),
    (57624600,[6,160]),
    (43000,[6,166]),
    (373400,[6,183]),
    (898700,[7,83]),
    (1200,[8,17]),
    (229400,[8,112]),
    (78400,[9,96]),
    (31400,[9,185]),
    (16659800,[10,18]),
    (86300,[10,96]),
    (176190600,[10,101]),
    (1320700,[11,75]),
    (175945800,[11,96]),
    (7690600,[11,180]),
    (37000,[12,12]),
    (131700,[12,100]),
    (160676100,[12,104]),
    (1799500,[12,164]),
    (141000,[12,185]),
    (305700,[12,188]),
    (314700,[12,190]),
    (217500,[13,83]),
    (18513300,[13,96]),
    (195700,[14,48]),
    (925200,[15,58]),
    (58756600,[15,63]),
    (176374000,[15,82]),
    (165400,[15,110]),
    (404900,[15,116]),
    (7100,[15,140]),
    (64200,[15,171]),
    (1022600,[15,185]),
    (19078200,[15,188]),
    (1601300,[15,191]),
    (6725500,[15,193]),
    (1893880,[15,197]),
    (4600,[16,133]),
    (590200,[17,20]),
    (125365700,[17,24]),
    (16696800,[17,40]),
    (449000,[17,49]),
    (16351100,[17,51]),
    (16579900,[17,58]),
    (17976100,[17,64]),
    (1982700,[17,69]),
    (193297800,[17,76]),
    (159493400,[17,79]),
    (312100,[17,93]),
    (16189900,[17,99]),
    (119700100,[17,118]),
    (18002100,[17,137]),
    (284200,[17,141]),
    (35193500,[17,160]),
    (94400,[17,163]),
    (1382800,[17,170]),
    (18460400,[17,172]),
    (142075600,[17,173]),
    (86220000,[17,174]),
    (76297900,[17,175]),
    (57200,[17,176]),
    (18644000,[17,184]),
    (10956400,[17,189]),
    (459100,[17,190]),
    (627200,[18,21]),
    (192223900,[18,75]),
    (160297500,[18,85]),
    (312100,[18,112]),
    (10507600,[18,168]),
    (70000,[18,186]),
    (23600,[18,194]),
    (11302800,[19,155]),
    (54100,[19,166]),
    (626000,[20,41]),
    (61900,[20,75]),
    (159970400,[20,83]),
    (42500,[21,48]),
    (271900,[21,56]),
    (629700,[21,161]),
    (4600,[22,112]),
    (16671600,[23,41]),
    (54153100,[24,75]),
    (567800,[24,126]),
    (9462000,[24,196]),
    (125500,[25,58]),
    (26000,[25,63]),
    (17696700,[25,91]),
    (119866100,[25,98]),
    (4600,[25,106]),
    (709200,[25,110]),
    (25200,[25,122]),
    (10300300,[25,147]),
    (148175000,[25,160]),
    (11283300,[25,162]),
    (328300,[25,182]),
    (413000,[25,183]),
    (86392100,[26,147]),
    (687600,[27,83]),
    (181000,[28,41]),
    (229400,[28,63]),
    (61900,[28,75]),
    (103800,[29,133]),
    (10089600,[29,160]),
    (4600,[30,128]),
    (112999000,[30,139]),
    (1276800,[30,150]),
    (70900,[30,179]),
    (42700,[30,186]),
    (784000,[30,190]),
    (1051200,[31,83]),
    (126200,[31,96]),
    (103800,[31,133]),
    (141000,[31,166]),
    (17050800,[32,83]),
    (271900,[33,75]),
    (43800,[34,191]),
    (112999000,[35,135]),
    (112895200,[36,133]),
    (116709700,[37,83]),
    (44198700,[37,188]),
    (1617800,[37,190]),
    (702300,[37,191]),
    (981900,[38,75]),
    (4600,[39,114]),
    (16842000,[40,41]),
    (61900,[40,126]),
    (176362700,[41,50]),
    (1790300,[41,53]),
    (1942800,[41,54]),
    (18027300,[41,64]),
    (541400,[41,67]),
    (101074100,[41,79]),
    (36532500,[41,88]),
    (18002100,[41,89]),
    (16842000,[41,99]),
    (25200,[41,109]),
    (281900,[41,165]),
    (11279900,[41,170]),
    (106338300,[41,172]),
    (16851400,[41,173]),
    (16849100,[41,174]),
    (94783700,[41,175]),
    (31400,[41,176]),
    (36532500,[41,184]),
    (208100,[41,186]),
    (61900,[42,126]),
    (398600,[43,96]),
    (29600,[43,180]),
    (333300,[43,191]),
    (100700,[44,63]),
    (17240300,[45,112]),
    (19834500,[45,126]),
    (16457100,[45,166]),
    (141500,[46,131]),
    (49600,[46,145]),
    (235200,[47,126]),
    (105900,[48,56]),
    (713500,[48,72]),
    (57556400,[48,156]),
    (121800,[48,164]),
    (14500,[48,180]),
    (105900,[48,186]),
    (10478700,[48,194]),
    (59400,[49,63]),
    (116900,[50,96]),
    (134700,[52,133]),
    (127900,[53,106]),
    (181700,[53,112]),
    (175900,[53,122]),
    (1352500,[53,150]),
    (51600,[54,83]),
    (277700,[54,126]),
    (154800,[55,145]),
    (25200,[56,56]),
    (26000,[56,63]),
    (511200,[56,83]),
    (511000,[56,100]),
    (95500,[56,133]),
    (50900,[56,164]),
    (259200,[56,182]),
    (166000,[57,112]),
    (85402500,[58,147]),
    (155000,[58,154]),
    (347000,[59,96]),
    (472600,[60,83]),
    (27700,[61,112]),
    (346800,[62,166]),
    (26000,[63,68]),
    (524700,[63,118]),
    (601800,[63,119]),
    (10365300,[63,149]),
    (105500,[63,166]),
    (255400,[63,178]),
    (3600,[63,180]),
    (378700,[63,182]),
    (6900,[63,185]),
    (24200,[63,188]),
    (483300,[63,189]),
    (456800,[63,191]),
    (247700,[63,192]),
    (718200,[65,75]),
    (295400,[65,96]),
    (570900,[66,83]),
    (152000,[66,191]),
    (373900,[68,126]),
    (155000,[68,191]),
    (4700,[69,75]),
    (61900,[71,126]),
    (48400,[73,112]),
    (26000,[74,96]),
    (5511500,[74,166]),
    (16900,[74,180]),
    (27700,[75,88]),
    (829900,[75,90]),
    (177200,[75,97]),
    (61900,[75,104]),
    (117500,[75,110]),
    (58100,[75,160]),
    (70100,[75,170]),
    (839400,[75,172]),
    (55263800,[75,173]),
    (55331200,[75,174]),
    (750500,[75,175]),
    (700,[75,176]),
    (32600,[75,182]),
    (11476800,[75,189]),
    (320100,[77,96]),
    (426400,[78,96]),
    (33000,[78,114]),
    (202836800,[78,126]),
    (14000,[78,133]),
    (675200,[78,180]),
    (45300,[79,83]),
    (86700,[79,96]),
    (320100,[79,126]),
    (423900,[79,133]),
    (33000,[79,139]),
    (29023900,[79,180]),
    (40000,[80,100]),
    (46400,[80,129]),
    (28829300,[80,145]),
    (10130200,[80,155]),
    (885600,[81,180]),
    (45400,[82,112]),
    (109600,[82,185]),
    (800000,[83,99]),
    (175200,[83,103]),
    (1085400,[83,107]),
    (28174700,[83,112]),
    (669400,[83,123]),
    (172693700,[83,128]),
    (13761700,[83,146]),
    (475800,[83,152]),
    (220063500,[83,163]),
    (204200,[83,165]),
    (10507600,[83,167]),
    (932500,[83,171]),
    (11051200,[83,173]),
    (70256300,[83,175]),
    (595000,[83,186]),
    (624100,[84,96]),
    (29726300,[85,114]),
    (127900,[85,120]),
    (127900,[85,135]),
    (306700,[86,122]),
    (202580900,[86,127]),
    (112630200,[86,160]),
    (70000,[86,186]),
    (662600,[87,180]),
    (29887200,[90,128]),
    (234900,[91,182]),
    (23800,[92,160]),
    (21800,[92,191]),
    (33000,[93,135]),
    (33000,[94,133]),
    (202580900,[95,126]),
    (785400,[96,113]),
    (382100,[96,119]),
    (478600,[96,132]),
    (26000,[96,137]),
    (67624800,[96,159]),
    (31137400,[96,163]),
    (43166000,[96,173]),
    (12674100,[96,178]),
    (685600,[96,181]),
    (371800,[96,184]),
    (426600,[96,185]),
    (461300,[97,180]),
    (429600,[98,182]),
    (615000,[100,106]),
    (10766800,[100,150]),
    (487900,[101,112]),
    (31036200,[101,164]),
    (61500,[103,180]),
    (29849600,[105,112]),
    (615000,[106,129]),
    (17395400,[106,151]),
    (30835200,[106,155]),
    (18057100,[106,164]),
    (212461300,[107,139]),
    (90944600,[107,166]),
    (233000,[108,133]),
    (1800,[108,180]),
    (210500,[108,191]),
    (1026900,[110,182]),
    (246400,[110,186]),
    (186641000,[111,128]),
    (505900,[112,116]),
    (4600,[112,121]),
    (186678600,[112,127]),
    (608100,[112,129]),
    (212494300,[112,135]),
    (77889600,[112,142]),
    (10874900,[112,148]),
    (1101200,[112,149]),
    (96401100,[112,153]),
    (31084800,[112,155]),
    (614400,[112,171]),
    (18028000,[112,180]),
    (507900,[112,182]),
    (395900,[112,188]),
    (870400,[112,189]),
    (413600,[112,190]),
    (130359300,[114,134]),
    (77889600,[114,141]),
    (10507600,[114,148]),
    (13669600,[115,126]),
    (81902000,[115,133]),
    (834600,[116,180]),
    (746200,[117,126]),
    (77889600,[118,139]),
    (129200,[121,133]),
    (800000,[122,133]),
    (28100,[122,151]),
    (30800,[122,154]),
    (62800,[123,185]),
    (21015000,[124,160]),
    (277700,[125,126]),
    (277700,[126,138]),
    (168815000,[126,148]),
    (1200500,[126,154]),
    (31036200,[126,156]),
    (11476800,[126,157]),
    (10116000,[126,168]),
    (20234000,[126,175]),
    (740200,[126,177]),
    (21800,[126,187]),
    (10116000,[127,163]),
    (77889600,[128,131]),
    (9698000,[128,159]),
    (11187000,[129,150]),
    (552700,[129,190]),
    (382100,[130,133]),
    (177000,[130,191]),
    (40900,[131,154]),
    (1418500,[132,166]),
    (129200,[133,136]),
    (708800,[133,145]),
    (10517200,[133,147]),
    (84695600,[133,150]),
    (31094000,[133,156]),
    (1830200,[133,162]),
    (105400,[133,179]),
    (18042700,[133,181]),
    (86400,[133,191]),
    (10507600,[135,147]),
    (418000,[135,160]),
    (418000,[139,160]),
    (4600,[139,171]),
    (21800,[143,180]),
    (10824400,[144,180]),
    (34900,[145,160]),
    (62100,[145,180]),
    (43400,[145,185]),
    (13067300,[146,178]),
    (195544700,[147,162]),
    (116777900,[148,166]),
    (91890400,[148,171]),
    (108061000,[148,178]),
    (25898200,[149,160]),
    (232100,[149,166]),
    (197210200,[150,164]),
    (89218800,[150,180]),
    (325400,[150,182]),
    (123000,[150,191]),
    (19800,[151,180]),
    (26900,[151,185]),
    (79426300,[152,166]),
    (834400,[153,160]),
    (110900,[153,166]),
    (30000,[154,162]),
    (53648400,[154,180]),
    (341600,[154,182]),
    (9000,[154,189]),
    (700,[155,166]),
    (12200,[155,180]),
    (16344100,[158,180]),
    (20600,[158,185]),
    (287300,[159,180]),
    (97300,[160,166]),
    (84548900,[160,182]),
    (84857400,[160,186]),
    (349100,[160,187]),
    (25915700,[162,180]),
    (459100,[162,195]),
    (4200,[164,180]),
    (43000,[164,196]),
    (75031700,[165,180]),
    (30400,[166,171]),
    (124500,[166,189]),
    (1172000,[166,190]),
    (799500,[166,191]),
    (400,[166,194]),
    (40326000,[169,196]),
    (6000,[171,171]),
    (18208000,[172,196]),
    (9462000,[173,196]),
    (9462000,[174,196]),
    (59175000,[175,196]),
    (120400,[178,187]),
    (19100,[182,190]),
    (532500,[182,191]),
    (43200,[185,192]),
    (685100,[186,186]),
    (713000,[188,196]),
    (5000,[191,193]),
    (22400,[154,198]),
    (361200,[166,199]),
    (249000,[166,200]),
    (40600,[154,201]),
    (431400,[160,202]),
    (26100,[154,203]),
    (408600,[160,204]),
    (22807700,[160,205]),
    (228400,[166,206]),
    (167822600,[160,207]),
    (11551100,[166,208]),
    (325200,[166,209]),
    (10681500,[166,210]),
    (1549700,[166,211])]⟩

theorem combination_checked : combination.check factors Stage113Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context40.given) : False := by
  have hi := Stage113Coordinates.initial_holds S ht hg
  have hf := Stage113Coordinates.final_holds S ht hg
  have hs := Context40.facts_hold S ht hg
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
    factor211_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage113Weighted
