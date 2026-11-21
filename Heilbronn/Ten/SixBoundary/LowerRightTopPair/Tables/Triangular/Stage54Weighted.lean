module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage54Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage54Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 54 of the triangular catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage54Weighted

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

theorem earlier54 (hg : AllHold (SFact.Holds W) Context16.given) :
    AllHold (SFact.Holds W) Context16.given := by
  have he : Context16.given.all (Context16.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage54Areas.bound0 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-26083/250000),[])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage54Areas.bound2 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor1,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor2 : Polynomial := [((235423/500000),[]),
    ((-1),[1,3]),
    ((1),[0,1]),
    ((-1),[0])]
theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage54Areas.bound3 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor2,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor3 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage54Areas.bound6 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor3,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor4 : Polynomial := [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage54Areas.bound8 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10]),
    ((-279/1000),[])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage54Areas.bound12 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor5,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor6 : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0]),
    ((-110577/1000000),[])]
theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage54Areas.bound16 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor6,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor7 : Polynomial := [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4]),
    ((-1661/5000),[])]
theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage54Areas.bound18 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor7,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor8 : Polynomial := [((765140572583/1000000000000),[]),
    ((-1),[2]),
    ((1),[0,2]),
    ((-1),[0,4])]
theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage54Areas.bound19 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((17809637461/25000000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage54Areas.bound21 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10]),
    ((-2957/10000),[])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage54Areas.bound26 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((89238519787/100000000000),[]),
    ((-1),[2,11]),
    ((1),[0,2]),
    ((-1),[0,10])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage54Areas.bound27 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((1),[2,13]),
    ((-1),[0,2]),
    ((1),[0,12]),
    ((-284339/1000000),[])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage54Areas.bound28 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((730224995039/1000000000000),[]),
    ((-1),[2,13]),
    ((1),[0,2]),
    ((-1),[0,12])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage54Areas.bound29 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((120847/200000),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage54Areas.bound30 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((-160686207363/1000000000000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage54Areas.bound31 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((216139/250000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage54Areas.bound33 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor16,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor17 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage54Areas.bound34 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor17,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor18 : Polynomial := [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10]),
    ((-343339/1000000),[])]
theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage54Areas.bound38 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((640447135687/1000000000000),[]),
    ((-1),[11]),
    ((1),[0]),
    ((1),[3,10]),
    ((-1),[0,10])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage54Areas.bound39 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((321778909007/500000000000),[]),
    ((-1),[13]),
    ((1),[0]),
    ((1),[3,12]),
    ((-1),[0,12])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage54Areas.bound41 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage54Areas.bound42 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((38795345047/100000000000),[]),
    ((1),[4,7]),
    ((-1),[0,4]),
    ((-1),[6]),
    ((1),[0,6])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage54Areas.bound45 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((870189/1000000),[]),
    ((1),[4,9]),
    ((-1),[0,4]),
    ((-1),[8]),
    ((1),[0,8])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage54Areas.bound47 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-85571/250000),[])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage54Areas.bound48 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((802545417609/1000000000000),[]),
    ((1),[4,11]),
    ((-1),[0,4]),
    ((-1),[10]),
    ((1),[0,10])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage54Areas.bound49 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-39071/250000),[])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage54Areas.bound50 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-32389/200000),[])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage54Areas.bound52 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((25332139217/62500000000),[]),
    ((-1),[5,6]),
    ((1),[0,6])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage54Areas.bound53 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((216139/250000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage54Areas.bound57 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((1),[5,12]),
    ((-1),[0,12]),
    ((-25317/125000),[])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage54Areas.bound58 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((109691/200000),[]),
    ((-1),[5,12]),
    ((1),[0,12])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage54Areas.bound59 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-93/1000),[])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage54Areas.bound62 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((89867937839/250000000000),[]),
    ((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage54Areas.bound63 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-93/1000),[])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage54Areas.bound64 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10]),
    ((-175693/500000),[])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage54Areas.bound66 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((870189/1000000),[]),
    ((-1),[8,11]),
    ((1),[0,8]),
    ((1),[9,10]),
    ((-1),[0,10])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage54Areas.bound67 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((227183/500000),[]),
    ((-1),[10,13]),
    ((1),[0,10]),
    ((1),[11,12]),
    ((-1),[0,12])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage54Areas.bound71 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((716421/1000000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage54Areas.bound75 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((712385400507/1000000000000),[]),
    ((-1),[2,5]),
    ((1),[1,5])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage54Areas.bound77 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-25687/200000),[])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage54Areas.bound78 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage54Areas.bound80 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((1),[2,11]),
    ((-1),[1,11]),
    ((-14979/100000),[])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage54Areas.bound82 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((716421/1000000),[]),
    ((-1),[2,11]),
    ((1),[1,11])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage54Areas.bound83 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((599247/1000000),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage54Areas.bound86 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((-107569/1000000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage54Areas.bound87 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-51267/125000),[])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage54Areas.bound88 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((958204561149/1000000000000),[]),
    ((-1),[5]),
    ((1),[1,5]),
    ((-1),[1,3])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage54Areas.bound89 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-93/1000),[])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage54Areas.bound90 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((471540014487/1000000000000),[]),
    ((1),[9]),
    ((-1),[1,9]),
    ((-1),[3,8]),
    ((1),[1,3])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage54Areas.bound93 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3]),
    ((-30307/200000),[])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage54Areas.bound94 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((6036247917/10000000000),[]),
    ((-1),[11]),
    ((1),[1,11]),
    ((1),[3,10]),
    ((-1),[1,3])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage54Areas.bound95 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3]),
    ((-324483/1000000),[])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage54Areas.bound96 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((666481594659/1000000000000),[]),
    ((-1),[13]),
    ((1),[1,13]),
    ((1),[3,12]),
    ((-1),[1,3])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage54Areas.bound97 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage54Areas.bound98 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((370422518747/1000000000000),[]),
    ((-1),[4,5]),
    ((1),[1,5]),
    ((-1),[1])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage54Areas.bound99 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1]),
    ((-431633/1000000),[])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage54Areas.bound102 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((892431/1000000),[]),
    ((1),[4,9]),
    ((-1),[1,9]),
    ((-1),[8]),
    ((1),[1])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage54Areas.bound103 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-13857/20000),[])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage54Areas.bound104 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((892431/1000000),[]),
    ((1),[4,11]),
    ((-1),[1,11]),
    ((-1),[10]),
    ((1),[1])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage54Areas.bound105 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1]),
    ((-6107/31250),[])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage54Areas.bound106 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((99471/200000),[]),
    ((1),[4,13]),
    ((-1),[1,13]),
    ((-1),[12]),
    ((1),[1])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage54Areas.bound107 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-32329/200000),[])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage54Areas.bound108 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((102998997849/250000000000),[]),
    ((-1),[1,7]),
    ((-1),[5,6]),
    ((1),[1,5])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage54Areas.bound109 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5]),
    ((-390217/1000000),[])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage54Areas.bound110 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-13857/20000),[])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage54Areas.bound112 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((498117175383/500000000000),[]),
    ((-1),[1,11]),
    ((-1),[5,10]),
    ((1),[1,5])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage54Areas.bound113 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((1),[1,13]),
    ((1),[5,12]),
    ((-1),[1,5]),
    ((-256863/1000000),[])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage54Areas.bound114 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((601159/1000000),[]),
    ((-1),[1,13]),
    ((-1),[5,12]),
    ((1),[1,5])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage54Areas.bound115 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((51234550839/125000000000),[]),
    ((1),[6,9]),
    ((-1),[1,9]),
    ((-1),[7,8]),
    ((1),[1,7])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage54Areas.bound117 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage54Areas.bound118 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-93/1000),[])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage54Areas.bound120 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9]),
    ((-43637/250000),[])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage54Areas.bound122 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((379014284641/500000000000),[]),
    ((-1),[8,13]),
    ((1),[1,13]),
    ((1),[9,12]),
    ((-1),[1,9])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage54Areas.bound125 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-75519/250000),[])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage54Areas.bound126 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((273201/500000),[]),
    ((-1),[10,13]),
    ((1),[1,13]),
    ((1),[11,12]),
    ((-1),[1,11])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage54Areas.bound127 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((169093/200000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage54Areas.bound128 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((-69956545709/250000000000),[]),
    ((1),[2]),
    ((1),[3,4]),
    ((-1),[2,3])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage54Areas.bound129 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((394393072781/500000000000),[]),
    ((-1),[5]),
    ((1),[2,5]),
    ((-1),[2,3])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage54Areas.bound131 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage54Areas.bound134 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage54Areas.bound136 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((154869276157/500000000000),[]),
    ((-1),[11]),
    ((1),[2,11]),
    ((1),[3,10]),
    ((-1),[2,3])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage54Areas.bound137 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((9395250177/20000000000),[]),
    ((-1),[13]),
    ((1),[2,13]),
    ((1),[3,12]),
    ((-1),[2,3])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage54Areas.bound139 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((1),[4,5]),
    ((-1),[2,5]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage54Areas.bound140 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((503880323259/1000000000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage54Areas.bound141 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((1),[4,7]),
    ((-1),[2,7]),
    ((-1),[6]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage54Areas.bound142 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((357032324709/1000000000000),[]),
    ((-1),[4,7]),
    ((1),[2,7]),
    ((1),[6]),
    ((-1),[2])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage54Areas.bound143 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((-1),[4,9]),
    ((1),[2,9]),
    ((1),[8]),
    ((-1),[2]),
    ((-14043/125000),[])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage54Areas.bound144 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((599529988729/1000000000000),[]),
    ((1),[4,9]),
    ((-1),[2,9]),
    ((-1),[8]),
    ((1),[2])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage54Areas.bound145 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-78641/250000),[])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage54Areas.bound146 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((892431/1000000),[]),
    ((1),[4,11]),
    ((-1),[2,11]),
    ((-1),[10]),
    ((1),[2])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage54Areas.bound147 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage54Areas.bound148 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((18341/40000),[]),
    ((1),[4,13]),
    ((-1),[2,13]),
    ((-1),[12]),
    ((1),[2])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage54Areas.bound149 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage54Areas.bound150 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((1),[2,9]),
    ((1),[5,8]),
    ((-1),[2,5]),
    ((-26899/250000),[])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage54Areas.bound152 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-188943/500000),[])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage54Areas.bound154 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((99900853567/100000000000),[]),
    ((-1),[2,11]),
    ((-1),[5,10]),
    ((1),[2,5])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage54Areas.bound155 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((1),[2,13]),
    ((1),[5,12]),
    ((-1),[2,5]),
    ((-78161/500000),[])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage54Areas.bound156 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((17721/31250),[]),
    ((-1),[2,13]),
    ((-1),[5,12]),
    ((1),[2,5])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage54Areas.bound157 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((-1),[6,9]),
    ((1),[2,9]),
    ((1),[7,8]),
    ((-1),[2,7]),
    ((-95143/1000000),[])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage54Areas.bound158 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-1097/10000),[])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage54Areas.bound160 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((567033/1000000),[]),
    ((1),[6,11]),
    ((-1),[2,11]),
    ((-1),[7,10]),
    ((1),[2,7])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage54Areas.bound161 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((-1),[6,13]),
    ((1),[2,13]),
    ((1),[7,12]),
    ((-1),[2,7]),
    ((-98339/1000000),[])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage54Areas.bound162 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage54Areas.bound164 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor103,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor104 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-32141/250000),[])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage54Areas.bound168 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((55514017391/100000000000),[]),
    ((-1),[10,13]),
    ((1),[2,13]),
    ((1),[11,12]),
    ((-1),[2,11])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage54Areas.bound169 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor105,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor106 : Polynomial := [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((905967/1000000),[])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage54Areas.bound170 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((-119777790521/200000000000),[]),
    ((-1),[4,5]),
    ((1),[3,4]),
    ((1),[5])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage54Areas.bound171 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((-479109/1000000),[]),
    ((-1),[4,7]),
    ((1),[3,4]),
    ((1),[7]),
    ((1),[6]),
    ((-1),[3,6])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage54Areas.bound173 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((-94031832709/200000000000),[]),
    ((-1),[4,9]),
    ((1),[3,4]),
    ((1),[9]),
    ((1),[8]),
    ((-1),[3,8])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage54Areas.bound175 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor109,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor110 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-326261/250000),[]),
    ((-1),[3,10])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage54Areas.bound176 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage54Areas.bound178 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor111,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor112 : Polynomial := [((146429258739/250000000000),[]),
    ((1),[9]),
    ((1),[5,8]),
    ((-1),[5]),
    ((-1),[3,8])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage54Areas.bound183 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10]),
    ((-320749/1000000),[])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage54Areas.bound184 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor113,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor114 : Polynomial := [((291581/500000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor114_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage54Areas.bound185 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((1),[13]),
    ((1),[5,12]),
    ((-1),[5]),
    ((-1),[3,12]),
    ((-21741/200000),[])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage54Areas.bound186 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((78403/250000),[]),
    ((-1),[13]),
    ((-1),[5,12]),
    ((1),[5]),
    ((1),[3,12])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage54Areas.bound187 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10]),
    ((-157339/1000000),[])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage54Areas.bound190 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((414501791841/1000000000000),[]),
    ((1),[6,11]),
    ((-1),[3,6]),
    ((-1),[11]),
    ((-1),[7,10]),
    ((1),[7]),
    ((1),[3,10])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage54Areas.bound191 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage54Areas.bound194 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((32750966401/200000000000),[]),
    ((1),[8,11]),
    ((-1),[3,8]),
    ((-1),[11]),
    ((-1),[9,10]),
    ((1),[9]),
    ((1),[3,10])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage54Areas.bound195 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-29761/250000),[])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage54Areas.bound198 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage54Areas.bound204 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor122,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor123 : Polynomial := [((288244571757/1000000000000),[]),
    ((1),[4,11]),
    ((1),[5,10]),
    ((-1),[4,5]),
    ((-1),[10])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage54Areas.bound205 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage54Areas.bound206 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((45409/200000),[]),
    ((1),[4,13]),
    ((1),[5,12]),
    ((-1),[4,5]),
    ((-1),[12])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage54Areas.bound207 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((121240322289/250000000000),[]),
    ((-1),[6,9]),
    ((1),[6]),
    ((1),[4,9]),
    ((1),[7,8]),
    ((-1),[4,7]),
    ((-1),[8])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor126.eval phys := by
  have he := Stage54Areas.bound209 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor126,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor127 : Polynomial := [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10]),
    ((-39837/125000),[])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor127.eval phys := by
  have he := Stage54Areas.bound210 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor127,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor128 : Polynomial := [((610643234457/1000000000000),[]),
    ((-1),[6,11]),
    ((1),[6]),
    ((1),[4,11]),
    ((1),[7,10]),
    ((-1),[4,7]),
    ((-1),[10])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor128.eval phys := by
  have he := Stage54Areas.bound211 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor128,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor129 : Polynomial := [((1),[6,13]),
    ((-1),[6]),
    ((-1),[4,13]),
    ((-1),[7,12]),
    ((1),[4,7]),
    ((1),[12]),
    ((-5481/50000),[])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor129.eval phys := by
  have he := Stage54Areas.bound212 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor129,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor130 : Polynomial := [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10]),
    ((-323603/1000000),[])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor130.eval phys := by
  have he := Stage54Areas.bound214 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor130,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor131 : Polynomial := [((776583639459/1000000000000),[]),
    ((-1),[8,11]),
    ((1),[8]),
    ((1),[4,11]),
    ((1),[9,10]),
    ((-1),[4,9]),
    ((-1),[10])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor131.eval phys := by
  have he := Stage54Areas.bound215 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor131,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor132 : Polynomial := [((1),[8,13]),
    ((-1),[8]),
    ((-1),[4,13]),
    ((-1),[9,12]),
    ((1),[4,9]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor132.eval phys := by
  have he := Stage54Areas.bound216 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor132,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor133 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor133.eval phys := by
  have he := Stage54Areas.bound218 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor133,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor134 : Polynomial := [((144655033221/500000000000),[]),
    ((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12])]
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor134.eval phys := by
  have he := Stage54Areas.bound219 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor134,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor135 : Polynomial := [((1),[6,9]),
    ((-1),[5,6]),
    ((-1),[7,8]),
    ((1),[5,8]),
    ((-93/1000),[])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor135.eval phys := by
  have he := Stage54Areas.bound220 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor135,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor136 : Polynomial := [((1),[6,13]),
    ((-1),[5,6]),
    ((-1),[7,12]),
    ((1),[5,12]),
    ((-6103/40000),[])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor136.eval phys := by
  have he := Stage54Areas.bound224 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor136,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor137 : Polynomial := [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10]),
    ((-3891/10000),[])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor137.eval phys := by
  have he := Stage54Areas.bound226 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor137,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor138 : Polynomial := [((870189/1000000),[]),
    ((-1),[8,11]),
    ((1),[5,8]),
    ((1),[9,10]),
    ((-1),[5,10])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor138.eval phys := by
  have he := Stage54Areas.bound227 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor138,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor139 : Polynomial := [((1),[8,13]),
    ((-1),[5,8]),
    ((-1),[9,12]),
    ((1),[5,12]),
    ((-158497/1000000),[])]
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor139.eval phys := by
  have he := Stage54Areas.bound228 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor139,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor140 : Polynomial := [((15271/31250),[]),
    ((-1),[8,13]),
    ((1),[5,8]),
    ((1),[9,12]),
    ((-1),[5,12])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor140.eval phys := by
  have he := Stage54Areas.bound229 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor140,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor141 : Polynomial := [((-1),[10,13]),
    ((1),[5,10]),
    ((1),[11,12]),
    ((-1),[5,12]),
    ((-93/1000),[])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor141.eval phys := by
  have he := Stage54Areas.bound230 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor141,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor142 : Polynomial := [((1),[8,11]),
    ((-1),[7,8]),
    ((-1),[6,11]),
    ((-1),[9,10]),
    ((1),[6,9]),
    ((1),[7,10]),
    ((-82693/500000),[])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor142.eval phys := by
  have he := Stage54Areas.bound232 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor142,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor143 : Polynomial := [((1),[10,13]),
    ((-1),[7,10]),
    ((-1),[6,13]),
    ((-1),[11,12]),
    ((1),[6,11]),
    ((1),[7,12]),
    ((-29019/250000),[])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor143.eval phys := by
  have he := Stage54Areas.bound236 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor143,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor144 : Polynomial := [((173363277931/500000000000),[]),
    ((-1),[10,13]),
    ((1),[7,10]),
    ((1),[6,13]),
    ((1),[11,12]),
    ((-1),[6,11]),
    ((-1),[7,12])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor144.eval phys := by
  have he := Stage54Areas.bound237 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor144,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor145 : Polynomial := [((241209/500000),[]),
    ((-1),[10,13]),
    ((1),[9,10]),
    ((1),[8,13]),
    ((1),[11,12]),
    ((-1),[8,11]),
    ((-1),[9,12])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor145.eval phys := by
  have he := Stage54Areas.bound239 S ht (earlier54 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor145,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor146 : Polynomial := [((1),[0]),
    ((-129811/1000000),[])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor146.eval phys := by
  have he : (((129811/1000000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor146,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor147 : Polynomial := [((1),[1]),
    ((-107569/1000000),[])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor147.eval phys := by
  have he : (((107569/1000000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor147,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor148 : Polynomial := [((1),[2]),
    ((-305761/500000),[])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor148.eval phys := by
  have he : (((305761/500000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor148,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor149 : Polynomial := [((82399/100000),[]),
    ((-1),[2])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor149.eval phys := by
  have he : phys 2 ≤ (((82399/100000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor149,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor150 : Polynomial := [((1),[3]),
    ((-208419/500000),[])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor150.eval phys := by
  have he : (((208419/500000) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor150,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor151 : Polynomial := [((164547/250000),[]),
    ((-1),[3])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor151.eval phys := by
  have he : phys 3 ≤ (((164547/250000) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor151,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor152 : Polynomial := [((1),[4]),
    ((-107569/1000000),[])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor152.eval phys := by
  have he : (((107569/1000000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor152,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor153 : Polynomial := [((370643/1000000),[]),
    ((-1),[4])]
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor153.eval phys := by
  have he : phys 4 ≤ (((370643/1000000) : ℚ) : ℝ) := (hf 4).2
  norm_num [factor153,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor154 : Polynomial := [((1),[5]),
    ((-706103/1000000),[])]
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor154.eval phys := by
  have he : (((706103/1000000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor154,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor155 : Polynomial := [((994367/1000000),[]),
    ((-1),[5])]
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor155.eval phys := by
  have he : phys 5 ≤ (((994367/1000000) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor155,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor156 : Polynomial := [((1),[6]),
    ((-80953/250000),[])]
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor156.eval phys := by
  have he : (((80953/250000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor156,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor157 : Polynomial := [((117203/250000),[]),
    ((-1),[6])]
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor157.eval phys := by
  have he : phys 6 ≤ (((117203/250000) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor157,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor158 : Polynomial := [((1),[7]),
    ((-315753/1000000),[])]
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor158.eval phys := by
  have he : (((315753/1000000) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor158,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor159 : Polynomial := [((98147/200000),[]),
    ((-1),[7])]
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor159.eval phys := by
  have he : phys 7 ≤ (((98147/200000) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor159,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor160 : Polynomial := [((1),[8]),
    ((-207359/250000),[])]
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor160.eval phys := by
  have he : (((207359/250000) : ℚ) : ℝ) ≤ phys 8 := (hf 8).1
  norm_num [factor160,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor161 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor161.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor161,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor162 : Polynomial := [((1),[9]),
    ((-129811/1000000),[])]
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor162.eval phys := by
  have he : (((129811/1000000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor162,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor163 : Polynomial := [((1),[10]),
    ((-800419/1000000),[])]
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor163.eval phys := by
  have he : (((800419/1000000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor163,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor164 : Polynomial := [((1),[]),
    ((-1),[10])]
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor164.eval phys := by
  have he : phys 10 ≤ (((1) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor164,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor165 : Polynomial := [((1),[11]),
    ((-15173/20000),[])]
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor165.eval phys := by
  have he : (((15173/20000) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor165,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor166 : Polynomial := [((1),[]),
    ((-1),[11])]
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor166.eval phys := by
  have he : phys 11 ≤ (((1) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor166,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor167 : Polynomial := [((1),[12]),
    ((-213259/500000),[])]
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor167.eval phys := by
  have he : (((213259/500000) : ℚ) : ℝ) ≤ phys 12 := (hf 12).1
  norm_num [factor167,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor168 : Polynomial := [((763149/1000000),[]),
    ((-1),[12])]
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor168.eval phys := by
  have he : phys 12 ≤ (((763149/1000000) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor168,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor169 : Polynomial := [((1),[13]),
    ((-337909/500000),[])]
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor169.eval phys := by
  have he : (((337909/500000) : ℚ) : ℝ) ≤ phys 13 := (hf 13).1
  norm_num [factor169,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor170 : Polynomial := [((895791/1000000),[]),
    ((-1),[13])]
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor170.eval phys := by
  have he : phys 13 ≤ (((895791/1000000) : ℚ) : ℝ) := (hf 13).2
  norm_num [factor170,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor171 : Polynomial := Stage54Coordinates.factor0
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor171.eval phys := by
  exact Stage54Coordinates.factor0_nonneg S ht hi hs

def factor172 : Polynomial := Stage54Coordinates.factor1
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor172.eval phys := by
  exact Stage54Coordinates.factor1_nonneg S ht hi hs

def factor173 : Polynomial := Stage54Coordinates.factor2
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor173.eval phys := by
  exact Stage54Coordinates.factor2_nonneg S ht hi hs

def factor174 : Polynomial := Stage54Coordinates.factor3
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor174.eval phys := by
  exact Stage54Coordinates.factor3_nonneg S ht hi hs

def factor175 : Polynomial := Stage54Coordinates.factor4
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor175.eval phys := by
  exact Stage54Coordinates.factor4_nonneg S ht hi hs

def factor176 : Polynomial := Stage54Coordinates.factor5
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor176.eval phys := by
  exact Stage54Coordinates.factor5_nonneg S ht hi hs

def factor177 : Polynomial := Stage54Coordinates.factor6
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor177.eval phys := by
  exact Stage54Coordinates.factor6_nonneg S ht hi hs

def factor178 : Polynomial := Stage54Coordinates.factor7
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor178.eval phys := by
  exact Stage54Coordinates.factor7_nonneg S ht hi hs

def factor179 : Polynomial := Stage54Coordinates.factor8
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor179.eval phys := by
  exact Stage54Coordinates.factor8_nonneg S ht hi hs

def factor180 : Polynomial := Stage54Coordinates.factor9
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor180.eval phys := by
  exact Stage54Coordinates.factor9_nonneg S ht hi hs

def factor181 : Polynomial := Stage54Coordinates.factor10
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor181.eval phys := by
  exact Stage54Coordinates.factor10_nonneg S ht hi hs

def factor182 : Polynomial := Stage54Coordinates.factor11
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor182.eval phys := by
  exact Stage54Coordinates.factor11_nonneg S ht hi hs

def factor183 : Polynomial := Stage54Coordinates.factor12
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor183.eval phys := by
  exact Stage54Coordinates.factor12_nonneg S ht hi hs

def factor184 : Polynomial := Stage54Coordinates.factor13
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor184.eval phys := by
  exact Stage54Coordinates.factor13_nonneg S ht hi hs

def factor185 : Polynomial := Stage54Coordinates.factor14
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor185.eval phys := by
  exact Stage54Coordinates.factor14_nonneg S ht hi hs

def factor186 : Polynomial := Stage54Coordinates.factor15
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor186.eval phys := by
  exact Stage54Coordinates.factor15_nonneg S ht hi hs

def factor187 : Polynomial := Stage54Coordinates.factor16
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor187.eval phys := by
  exact Stage54Coordinates.factor16_nonneg S ht hi hs

def factor188 : Polynomial := Stage54Coordinates.factor17
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor188.eval phys := by
  exact Stage54Coordinates.factor17_nonneg S ht hi hs

def factor189 : Polynomial := Stage54Coordinates.factor18
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor189.eval phys := by
  exact Stage54Coordinates.factor18_nonneg S ht hi hs

def factor190 : Polynomial := Stage54Coordinates.factor19
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor190.eval phys := by
  exact Stage54Coordinates.factor19_nonneg S ht hi hs

def factor191 : Polynomial := Stage54Coordinates.factor20
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor191.eval phys := by
  exact Stage54Coordinates.factor20_nonneg S ht hi hs

def factor192 : Polynomial := Stage54Coordinates.factor21
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor192.eval phys := by
  exact Stage54Coordinates.factor21_nonneg S ht hi hs

def factor193 : Polynomial := Stage54Coordinates.factor22
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor193.eval phys := by
  exact Stage54Coordinates.factor22_nonneg S ht hi hs

def factor194 : Polynomial := Stage54Coordinates.factor23
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor194.eval phys := by
  exact Stage54Coordinates.factor23_nonneg S ht hi hs

def factor195 : Polynomial := Stage54Coordinates.factor24
theorem factor195_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor195.eval phys := by
  exact Stage54Coordinates.factor24_nonneg S ht hi hs

def factor196 : Polynomial := Stage54Coordinates.factor25
theorem factor196_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor196.eval phys := by
  exact Stage54Coordinates.factor25_nonneg S ht hi hs

def factor197 : Polynomial := Stage54Coordinates.factor26
theorem factor197_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor197.eval phys := by
  exact Stage54Coordinates.factor26_nonneg S ht hi hs

def factor198 : Polynomial := Stage54Coordinates.factor27
theorem factor198_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor198.eval phys := by
  exact Stage54Coordinates.factor27_nonneg S ht hi hs

def factor199 : Polynomial := Stage54Coordinates.factor28
theorem factor199_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor199.eval phys := by
  exact Stage54Coordinates.factor28_nonneg S ht hi hs

def factor200 : Polynomial := Stage54Coordinates.factor29
theorem factor200_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor200.eval phys := by
  exact Stage54Coordinates.factor29_nonneg S ht hi hs

def factor201 : Polynomial := Stage54Coordinates.factor30
theorem factor201_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor201.eval phys := by
  exact Stage54Coordinates.factor30_nonneg S ht hi hs

def factor202 : Polynomial := Stage54Coordinates.factor31
theorem factor202_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor202.eval phys := by
  exact Stage54Coordinates.factor31_nonneg S ht hi hs

def factor203 : Polynomial := Stage54Coordinates.factor32
theorem factor203_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor203.eval phys := by
  exact Stage54Coordinates.factor32_nonneg S ht hi hs

def factor204 : Polynomial := Stage54Coordinates.factor33
theorem factor204_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor204.eval phys := by
  exact Stage54Coordinates.factor33_nonneg S ht hi hs

def factor205 : Polynomial := Stage54Coordinates.factor34
theorem factor205_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor205.eval phys := by
  exact Stage54Coordinates.factor34_nonneg S ht hi hs

def factor206 : Polynomial := Stage54Coordinates.factor35
theorem factor206_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor206.eval phys := by
  exact Stage54Coordinates.factor35_nonneg S ht hi hs

def factor207 : Polynomial := Stage54Coordinates.factor36
theorem factor207_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor207.eval phys := by
  exact Stage54Coordinates.factor36_nonneg S ht hi hs

def factor208 : Polynomial := Stage54Coordinates.factor37
theorem factor208_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor208.eval phys := by
  exact Stage54Coordinates.factor37_nonneg S ht hi hs

def factor209 : Polynomial := Stage54Coordinates.factor38
theorem factor209_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor209.eval phys := by
  exact Stage54Coordinates.factor38_nonneg S ht hi hs

def factor210 : Polynomial := Stage54Coordinates.factor39
theorem factor210_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor210.eval phys := by
  exact Stage54Coordinates.factor39_nonneg S ht hi hs

def factor211 : Polynomial := Stage54Coordinates.factor40
theorem factor211_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor211.eval phys := by
  exact Stage54Coordinates.factor40_nonneg S ht hi hs

def factor212 : Polynomial := Stage54Coordinates.factor41
theorem factor212_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor212.eval phys := by
  exact Stage54Coordinates.factor41_nonneg S ht hi hs

def factor213 : Polynomial := Stage54Coordinates.factor42
theorem factor213_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor213.eval phys := by
  exact Stage54Coordinates.factor42_nonneg S ht hi hs

def factor214 : Polynomial := Stage54Coordinates.factor43
theorem factor214_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor214.eval phys := by
  exact Stage54Coordinates.factor43_nonneg S ht hi hs

def factor215 : Polynomial := Stage54Coordinates.factor44
theorem factor215_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor215.eval phys := by
  exact Stage54Coordinates.factor44_nonneg S ht hi hs

def factor216 : Polynomial := Stage54Coordinates.factor45
theorem factor216_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor216.eval phys := by
  exact Stage54Coordinates.factor45_nonneg S ht hi hs

def factor217 : Polynomial := Stage54Coordinates.factor46
theorem factor217_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor217.eval phys := by
  exact Stage54Coordinates.factor46_nonneg S ht hi hs

def factor218 : Polynomial := Stage54Coordinates.factor47
theorem factor218_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor218.eval phys := by
  exact Stage54Coordinates.factor47_nonneg S ht hi hs

def factor219 : Polynomial := Stage54Coordinates.factor48
theorem factor219_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor219.eval phys := by
  exact Stage54Coordinates.factor48_nonneg S ht hi hs

def factor220 : Polynomial := Stage54Coordinates.factor49
theorem factor220_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor220.eval phys := by
  exact Stage54Coordinates.factor49_nonneg S ht hi hs

def factor221 : Polynomial := Stage54Coordinates.factor50
theorem factor221_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given)
    (hi : Box.Holds Stage54Coordinates.initial phys) (hf : Box.Holds Stage54Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor221.eval phys := by
  exact Stage54Coordinates.factor50_nonneg S ht hi hs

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
    factor221]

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
    .physical 221], [(16900,[0,142]),
    (29300,[0,165]),
    (761000,[1,4]),
    (121100,[1,70]),
    (2000,[1,187]),
    (40000,[2,119]),
    (448000,[3,34]),
    (230000,[3,81]),
    (38846500,[3,104]),
    (23000,[3,120]),
    (168800,[3,121]),
    (464400,[3,127]),
    (23000,[4,6]),
    (272000,[4,15]),
    (52000,[4,25]),
    (114000,[4,33]),
    (526000,[4,46]),
    (114000,[4,48]),
    (7000,[4,49]),
    (96000,[4,50]),
    (26000,[4,52]),
    (8000,[4,57]),
    (526000,[4,63]),
    (26000,[4,75]),
    (19000,[4,88]),
    (297000,[4,91]),
    (35000,[4,95]),
    (586000,[4,100]),
    (39829000,[4,105]),
    (49000,[4,111]),
    (49000,[4,115]),
    (20000,[4,120]),
    (39000,[4,123]),
    (127340000,[4,124]),
    (127680000,[4,125]),
    (2000,[4,132]),
    (60000,[4,136]),
    (6000,[4,137]),
    (412000,[4,144]),
    (3000,[4,161]),
    (15880000,[4,163]),
    (53000,[4,165]),
    (24940000,[4,169]),
    (804000,[4,173]),
    (1124000,[4,174]),
    (126000,[4,175]),
    (877000,[4,177]),
    (2114000,[4,178]),
    (146000,[4,183]),
    (2202000,[4,185]),
    (171000,[4,186]),
    (20000,[4,187]),
    (7000,[5,34]),
    (75400,[5,38]),
    (44400,[5,49]),
    (4400,[5,76]),
    (180400,[5,93]),
    (19000,[5,99]),
    (1600,[5,113]),
    (101200,[5,129]),
    (5600,[5,135]),
    (34400,[5,180]),
    (18000,[5,187]),
    (25456000,[5,189]),
    (47700,[6,111]),
    (2400,[7,17]),
    (304100,[8,162]),
    (17000,[9,119]),
    (1278700,[10,71]),
    (282600,[11,162]),
    (131400,[12,70]),
    (7100,[13,32]),
    (47000,[13,124]),
    (33900,[14,181]),
    (6200,[15,26]),
    (14000,[15,187]),
    (21000,[16,119]),
    (18700,[16,141]),
    (114000,[17,27]),
    (69400,[17,37]),
    (114000,[17,40]),
    (48300,[17,42]),
    (50600,[17,54]),
    (15200,[17,59]),
    (3900,[17,64]),
    (731900,[17,67]),
    (10900,[17,72]),
    (71900,[17,75]),
    (49000,[17,83]),
    (35500,[17,131]),
    (6019500,[17,167]),
    (20317600,[17,176]),
    (39300,[17,181]),
    (23700,[18,41]),
    (1600,[18,138]),
    (4700,[18,164]),
    (944300,[18,181]),
    (57300,[19,161]),
    (6500,[20,114]),
    (45000,[20,185]),
    (228000,[21,27]),
    (94000,[21,34]),
    (35700,[21,78]),
    (27000,[21,81]),
    (93500,[21,115]),
    (112200,[21,151]),
    (142300,[21,155]),
    (522000,[22,147]),
    (6300,[23,147]),
    (111100,[24,71]),
    (29100,[24,79]),
    (214700,[24,93]),
    (29100,[25,41]),
    (600,[25,82]),
    (329000,[27,53]),
    (472000,[27,71]),
    (149000,[27,80]),
    (141000,[27,90]),
    (38690000,[27,105]),
    (122000,[27,111]),
    (108000,[27,141]),
    (6372000,[27,164]),
    (87000,[27,166]),
    (676000,[27,170]),
    (3984000,[27,181]),
    (231000,[27,185]),
    (1450800,[27,194]),
    (943000,[28,124]),
    (5600,[29,41]),
    (2000,[30,99]),
    (17600,[30,108]),
    (2200,[31,41]),
    (80600,[32,68]),
    (1178400,[32,168]),
    (1900,[33,79]),
    (2000,[33,119]),
    (1112000,[34,70]),
    (472000,[34,93]),
    (50000,[34,124]),
    (297000,[34,147]),
    (2200,[35,71]),
    (1700,[36,38]),
    (24948600,[37,158]),
    (7700,[38,41]),
    (253316700,[38,74]),
    (242000,[38,119]),
    (234869500,[38,166]),
    (57000,[38,187]),
    (56900,[39,74]),
    (23000,[39,119]),
    (105975000,[39,143]),
    (107000,[40,53]),
    (640000,[40,70]),
    (22000,[40,111]),
    (197000,[40,115]),
    (320000,[40,124]),
    (1190000,[40,133]),
    (134085000,[40,141]),
    (472000,[40,144]),
    (10000,[40,185]),
    (55200,[41,43]),
    (114400,[41,50]),
    (106000,[41,76]),
    (400700,[41,80]),
    (33600,[41,117]),
    (15000,[41,120]),
    (540009000,[41,124]),
    (540036000,[41,125]),
    (200,[41,128]),
    (26200,[41,134]),
    (110900,[41,174]),
    (10900,[41,177]),
    (26200,[41,183]),
    (27200,[43,74]),
    (177300,[43,93]),
    (109700,[44,141]),
    (78500,[45,55]),
    (772000,[45,74]),
    (131600,[45,111]),
    (264000,[45,113]),
    (450100,[47,74]),
    (114200,[48,93]),
    (20600,[50,70]),
    (418600,[50,79]),
    (24000,[51,119]),
    (10900,[52,70]),
    (112900,[52,93]),
    (108507000,[52,124]),
    (6453600,[53,156]),
    (86600,[53,185]),
    (200,[56,93]),
    (35500,[57,118]),
    (429800,[58,93]),
    (2900,[58,141]),
    (245700,[58,150]),
    (107313800,[59,115]),
    (986500,[60,114]),
    (23700,[60,128]),
    (283500,[60,170]),
    (140200,[61,85]),
    (151200,[61,93]),
    (95294700,[62,105]),
    (24100,[62,145]),
    (108663700,[65,111]),
    (3100,[65,188]),
    (184100,[66,181]),
    (216100,[67,185]),
    (14800,[69,74]),
    (15000,[69,119]),
    (46000,[70,81]),
    (254094900,[70,91]),
    (240828800,[70,97]),
    (1112000,[70,102]),
    (24300,[70,105]),
    (107851000,[70,125]),
    (35500,[70,132]),
    (24300,[70,137]),
    (5600,[70,139]),
    (6200400,[70,167]),
    (131886600,[70,169]),
    (254807700,[70,173]),
    (262215100,[70,176]),
    (342800,[70,177]),
    (14800,[71,72]),
    (383000,[71,81]),
    (254756100,[71,89]),
    (239801100,[71,95]),
    (382600,[71,110]),
    (33300,[71,113]),
    (903895000,[71,124]),
    (1012401000,[71,125]),
    (24100,[71,137]),
    (4427000,[71,163]),
    (131317900,[71,165]),
    (254485000,[71,173]),
    (25699300,[71,174]),
    (981200,[71,175]),
    (260674100,[71,176]),
    (382600,[71,183]),
    (114400,[73,185]),
    (253868300,[74,85]),
    (105726900,[74,93]),
    (108286700,[74,106]),
    (28900,[74,122]),
    (6510200,[74,147]),
    (106020400,[75,158]),
    (1763200,[75,164]),
    (588000,[76,119]),
    (42400,[76,141]),
    (19542000,[76,162]),
    (19543200,[76,166]),
    (88309000,[77,124]),
    (42400,[78,141]),
    (567000,[79,81]),
    (132300,[79,110]),
    (20200,[79,113]),
    (216607000,[79,124]),
    (803468000,[79,125]),
    (238808900,[79,130]),
    (2672300,[79,137]),
    (3460100,[79,163]),
    (164782500,[79,165]),
    (54700,[79,173]),
    (673600,[79,174]),
    (149600,[79,176]),
    (626600,[79,177]),
    (184898500,[79,178]),
    (34000,[80,99]),
    (44000,[80,138]),
    (162777600,[80,162]),
    (41000,[81,93]),
    (179000,[81,111]),
    (20000,[81,119]),
    (498120000,[81,124]),
    (183596000,[81,150]),
    (1105000,[81,185]),
    (1005000,[81,186]),
    (1000500,[82,164]),
    (88666000,[84,124]),
    (237500,[85,122]),
    (549600,[85,155]),
    (858300,[86,141]),
    (238809000,[87,119]),
    (287600,[89,93]),
    (25900,[89,141]),
    (2000,[90,99]),
    (497252300,[91,141]),
    (216500,[91,166]),
    (131600,[92,122]),
    (22300,[93,110]),
    (4000,[93,120]),
    (1198343000,[93,124]),
    (1785546000,[93,125]),
    (150600,[93,169]),
    (200800,[93,173]),
    (1125100,[93,177]),
    (41300,[93,178]),
    (2672000,[94,119]),
    (109800,[95,111]),
    (45600,[96,141]),
    (7300,[96,170]),
    (93500,[98,122]),
    (497205000,[98,124]),
    (497252300,[98,133]),
    (10000,[99,119]),
    (586710000,[99,124]),
    (26000,[99,141]),
    (1000,[99,147]),
    (32000,[99,151]),
    (641000,[99,152]),
    (3479000,[99,164]),
    (23000,[100,119]),
    (9700,[100,166]),
    (118700,[100,181]),
    (24300,[101,141]),
    (6200,[101,162]),
    (238808900,[103,109]),
    (2672300,[103,112]),
    (19677000,[107,124]),
    (99700,[109,164]),
    (555000,[110,187]),
    (1728966000,[111,124]),
    (1837473000,[111,125]),
    (204307000,[111,163]),
    (105400,[111,171]),
    (335000,[111,173]),
    (139700,[111,174]),
    (566800,[111,175]),
    (131600,[111,183]),
    (153000,[111,187]),
    (17900,[111,192]),
    (100974400,[112,164]),
    (19888000,[113,124]),
    (38842500,[113,152]),
    (2668600,[113,181]),
    (22800,[114,114]),
    (104700700,[114,161]),
    (138400,[114,170]),
    (45134650,[114,194]),
    (9000,[115,152]),
    (146000,[116,187]),
    (700,[117,164]),
    (742700,[117,181]),
    (2385030000,[119,124]),
    (1798320000,[119,125]),
    (14000,[119,170]),
    (184693000,[119,171]),
    (832000,[119,173]),
    (52000,[119,175]),
    (357000,[119,185]),
    (293000,[119,186]),
    (1000,[119,191]),
    (21000,[119,192]),
    (7000,[121,187]),
    (105500400,[122,168]),
    (98229300,[123,167]),
    (108340000,[124,124]),
    (164000,[124,129]),
    (586057000,[124,135]),
    (586057000,[124,137]),
    (651000,[124,142]),
    (108296000,[124,144]),
    (99000,[124,157]),
    (862000,[124,166]),
    (965000,[124,169]),
    (397000,[124,172]),
    (592000,[124,173]),
    (335000,[124,174]),
    (31000,[124,178]),
    (1244000,[124,182]),
    (514000,[124,184]),
    (153000,[124,188]),
    (97000,[124,192]),
    (605548000,[125,141]),
    (17900,[126,185]),
    (538600,[128,167]),
    (505400,[128,170]),
    (103200,[128,181]),
    (19679100,[131,151]),
    (13600,[132,150]),
    (114400,[132,185]),
    (200,[138,149]),
    (384000,[138,184]),
    (1000,[138,190]),
    (1510400,[140,164]),
    (45142600,[141,164]),
    (10300,[141,165]),
    (178900,[141,175]),
    (768700,[141,176]),
    (204256700,[141,177]),
    (49300,[141,186]),
    (7000,[141,187]),
    (8448500,[141,191]),
    (257200,[141,192]),
    (13153500,[146,164]),
    (703000,[146,187]),
    (136800,[147,185]),
    (341400,[147,186]),
    (217926500,[148,155]),
    (799700,[148,185]),
    (231353500,[149,162]),
    (20119000,[149,170]),
    (168621400,[150,161]),
    (325600,[151,181]),
    (166423000,[152,155]),
    (9076400,[153,162]),
    (217000,[154,187]),
    (60664300,[155,181]),
    (10799400,[156,170]),
    (12494200,[156,185]),
    (75352400,[158,181]),
    (1000,[159,187]),
    (142000,[163,188]),
    (1065100,[164,170]),
    (83654100,[164,180]),
    (43040900,[165,181]),
    (35600,[166,179]),
    (72600,[166,190]),
    (793400,[167,185]),
    (103800,[170,170]),
    (955000,[181,193]),
    (26200,[182,188]),
    (27000,[184,187]),
    (325300,[193,194]),
    (318000,[147,195]),
    (409400,[147,196]),
    (15000,[162,197]),
    (23434000,[147,198]),
    (134600,[162,199]),
    (1700,[166,199]),
    (20000,[162,200]),
    (67717000,[164,200]),
    (436000,[147,201]),
    (2000,[160,201]),
    (5533000,[164,201]),
    (41000,[164,202]),
    (33000,[166,202]),
    (1215000,[164,203]),
    (2000,[162,204]),
    (701000,[164,204]),
    (510000,[166,204]),
    (488400,[162,205]),
    (36200,[166,206]),
    (6000,[152,207]),
    (369500,[164,208]),
    (10000,[162,209]),
    (50000,[166,209]),
    (911400,[166,210]),
    (18000,[162,211]),
    (63000,[166,211]),
    (644000,[148,212]),
    (419100,[166,213]),
    (139500,[158,214]),
    (1245700,[162,215]),
    (635000,[152,216]),
    (1298500,[162,217]),
    (399500,[154,218]),
    (7600,[162,218]),
    (300,[146,219]),
    (3407000,[164,220]),
    (28000,[166,220]),
    (58000,[148,221])]⟩

theorem combination_checked : combination.check factors Stage54Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context16.given) : False := by
  have hi := Stage54Coordinates.initial_holds S ht hg
  have hf := Stage54Coordinates.final_holds S ht hg
  have hs := Context16.facts_hold S ht hg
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
    factor221_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage54Weighted
