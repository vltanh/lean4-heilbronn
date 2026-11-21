module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage81Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage81Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 81 of the triangular catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage81Weighted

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

theorem earlier81 (hg : AllHold (SFact.Holds W) Context27.given) :
    AllHold (SFact.Holds W) Context27.given := by
  have he : Context27.given.all (Context27.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage81Areas.bound0 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-50521/500000),[])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage81Areas.bound2 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor1,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor2 : Polynomial := [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4]),
    ((-279/1000),[])]
theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage81Areas.bound4 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor2,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor3 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage81Areas.bound6 S ht (earlier81 hg)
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
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage81Areas.bound8 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((64713/250000),[]),
    ((-1),[1,7]),
    ((1),[0,1]),
    ((-1),[0,6])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage81Areas.bound9 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor5,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor6 : Polynomial := [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10]),
    ((-200173/1000000),[])]
theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage81Areas.bound12 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor6,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor7 : Polynomial := [((355171379/500000000),[]),
    ((-1),[1,11]),
    ((1),[0,1]),
    ((-1),[0,10])]
theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage81Areas.bound13 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor7,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor8 : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0]),
    ((-39581/250000),[])]
theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage81Areas.bound16 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((6018040851/10000000000),[]),
    ((-1),[2,3]),
    ((1),[0,2]),
    ((-1),[0])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage81Areas.bound17 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4]),
    ((-74447/250000),[])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage81Areas.bound18 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((96047998623/125000000000),[]),
    ((-1),[2]),
    ((1),[0,2]),
    ((-1),[0,4])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage81Areas.bound19 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-143239/500000),[])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage81Areas.bound20 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((34948624513/50000000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage81Areas.bound21 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((427667/1000000),[]),
    ((-1),[2,7]),
    ((1),[0,2]),
    ((-1),[0,6])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage81Areas.bound23 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-93/1000),[])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage81Areas.bound24 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((91379026279/100000000000),[]),
    ((-1),[2,11]),
    ((1),[0,2]),
    ((-1),[0,10])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage81Areas.bound27 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor16,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor17 : Polynomial := [((658253/1000000),[]),
    ((-1),[2,13]),
    ((1),[0,2]),
    ((-1),[0,12])]
theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage81Areas.bound29 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor17,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor18 : Polynomial := [((-6630931/31250000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage81Areas.bound31 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((216737/250000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage81Areas.bound33 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-9819/100000),[])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage81Areas.bound34 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((239993/500000),[]),
    ((1),[9]),
    ((-1),[0]),
    ((-1),[3,8]),
    ((1),[0,8])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage81Areas.bound37 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((2547412821/3906250000),[]),
    ((-1),[11]),
    ((1),[0]),
    ((1),[3,10]),
    ((-1),[0,10])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage81Areas.bound39 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12]),
    ((-21491/125000),[])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage81Areas.bound40 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((44197/100000),[]),
    ((-1),[13]),
    ((1),[0]),
    ((1),[3,12]),
    ((-1),[0,12])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage81Areas.bound41 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((113068875319/250000000000),[]),
    ((-1),[4,5]),
    ((1),[0,4])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage81Areas.bound43 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6]),
    ((-93/1000),[])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage81Areas.bound44 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8]),
    ((-326297/1000000),[])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage81Areas.bound46 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((216737/250000),[]),
    ((1),[4,9]),
    ((-1),[0,4]),
    ((-1),[8]),
    ((1),[0,8])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage81Areas.bound47 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-68183/200000),[])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage81Areas.bound48 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((67984781/100000000),[]),
    ((1),[4,11]),
    ((-1),[0,4]),
    ((-1),[10]),
    ((1),[0,10])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage81Areas.bound49 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-340629/1000000),[])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage81Areas.bound50 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage81Areas.bound52 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((1),[5,8]),
    ((-1),[0,8]),
    ((-144373/500000),[])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage81Areas.bound54 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((216737/250000),[]),
    ((-1),[5,8]),
    ((1),[0,8])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage81Areas.bound55 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((1),[5,10]),
    ((-1),[0,10]),
    ((-142667/500000),[])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage81Areas.bound56 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((216737/250000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage81Areas.bound57 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((182181/250000),[]),
    ((-1),[5,12]),
    ((1),[0,12])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage81Areas.bound59 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage81Areas.bound62 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((-1),[6,13]),
    ((1),[0,6]),
    ((1),[7,12]),
    ((-1),[0,12]),
    ((-23531/250000),[])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage81Areas.bound64 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10]),
    ((-424803/1000000),[])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage81Areas.bound66 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((216737/250000),[]),
    ((-1),[8,11]),
    ((1),[0,8]),
    ((1),[9,10]),
    ((-1),[0,10])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage81Areas.bound67 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((305751/500000),[]),
    ((-1),[8,13]),
    ((1),[0,8]),
    ((1),[9,12]),
    ((-1),[0,12])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage81Areas.bound69 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((-1),[10,13]),
    ((1),[0,10]),
    ((1),[11,12]),
    ((-1),[0,12]),
    ((-93/1000),[])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage81Areas.bound70 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((1),[2,3]),
    ((-1),[1,3]),
    ((-164303/1000000),[])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage81Areas.bound72 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((214248504987/500000000000),[]),
    ((-1),[2,3]),
    ((1),[1,3])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage81Areas.bound73 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((698973/1000000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage81Areas.bound75 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((1),[2,5]),
    ((-1),[1,5]),
    ((-85131/250000),[])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage81Areas.bound76 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((698973/1000000),[]),
    ((-1),[2,5]),
    ((1),[1,5])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage81Areas.bound77 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((487829/1000000),[]),
    ((-1),[2,7]),
    ((1),[1,7])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage81Areas.bound79 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage81Areas.bound80 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((1),[2,11]),
    ((-1),[1,11]),
    ((-6547/15625),[])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage81Areas.bound82 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((698973/1000000),[]),
    ((-1),[2,11]),
    ((1),[1,11])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage81Areas.bound83 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((1),[2,13]),
    ((-1),[1,13]),
    ((-14563/62500),[])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage81Areas.bound84 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((512973/1000000),[]),
    ((-1),[2,13]),
    ((1),[1,13])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage81Areas.bound85 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((385139/500000),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage81Areas.bound86 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((-111769411/625000000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage81Areas.bound87 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-66889/200000),[])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage81Areas.bound88 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((59905613271/62500000000),[]),
    ((-1),[5]),
    ((1),[1,5]),
    ((-1),[1,3])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage81Areas.bound89 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3]),
    ((-14957/125000),[])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage81Areas.bound92 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((26781058863/62500000000),[]),
    ((1),[9]),
    ((-1),[1,9]),
    ((-1),[3,8]),
    ((1),[1,3])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage81Areas.bound93 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3]),
    ((-77383/250000),[])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage81Areas.bound94 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((6218559153/10000000000),[]),
    ((-1),[11]),
    ((1),[1,11]),
    ((1),[3,10]),
    ((-1),[1,3])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage81Areas.bound95 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((434517/1000000),[]),
    ((-1),[13]),
    ((1),[1,13]),
    ((1),[3,12]),
    ((-1),[1,3])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage81Areas.bound97 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-279/1000),[])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage81Areas.bound98 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage81Areas.bound100 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1]),
    ((-23717/125000),[])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage81Areas.bound102 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-247451/1000000),[])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage81Areas.bound104 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((23584897877/31250000000),[]),
    ((1),[4,11]),
    ((-1),[1,11]),
    ((-1),[10]),
    ((1),[1])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage81Areas.bound105 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1]),
    ((-81111/500000),[])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage81Areas.bound106 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-82323/250000),[])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage81Areas.bound112 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((1),[1,13]),
    ((1),[5,12]),
    ((-1),[1,5]),
    ((-155907/500000),[])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage81Areas.bound114 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7]),
    ((-68479/500000),[])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage81Areas.bound118 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((-1),[6,13]),
    ((1),[1,13]),
    ((1),[7,12]),
    ((-1),[1,7]),
    ((-62207/500000),[])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage81Areas.bound120 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9]),
    ((-190993/500000),[])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage81Areas.bound122 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((201559686217/250000000000),[]),
    ((-1),[8,11]),
    ((1),[1,11]),
    ((1),[9,10]),
    ((-1),[1,9])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage81Areas.bound123 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((579321/1000000),[]),
    ((-1),[8,13]),
    ((1),[1,13]),
    ((1),[9,12]),
    ((-1),[1,9])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage81Areas.bound125 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((-1),[10,13]),
    ((1),[1,13]),
    ((1),[11,12]),
    ((-1),[1,11]),
    ((-93/1000),[])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage81Areas.bound126 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((817187/1000000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage81Areas.bound128 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((-47596569231/125000000000),[]),
    ((1),[2]),
    ((1),[3,4]),
    ((-1),[2,3])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage81Areas.bound129 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3]),
    ((-168021/1000000),[])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage81Areas.bound130 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((98783131019/125000000000),[]),
    ((-1),[5]),
    ((1),[2,5]),
    ((-1),[2,3])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage81Areas.bound131 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage81Areas.bound134 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-53269/500000),[])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage81Areas.bound136 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((1),[13]),
    ((-1),[2,13]),
    ((-1),[3,12]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage81Areas.bound138 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((35141/100000),[]),
    ((-1),[13]),
    ((1),[2,13]),
    ((1),[3,12]),
    ((-1),[2,3])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage81Areas.bound139 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((307474446297/500000000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage81Areas.bound141 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((499423/1000000),[]),
    ((-1),[4,7]),
    ((1),[2,7]),
    ((1),[6]),
    ((-1),[2])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage81Areas.bound143 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((-1),[4,9]),
    ((1),[2,9]),
    ((1),[8]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage81Areas.bound144 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((7072779749/12500000000),[]),
    ((1),[4,9]),
    ((-1),[2,9]),
    ((-1),[8]),
    ((1),[2])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage81Areas.bound145 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-155217/500000),[])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage81Areas.bound146 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((721/1000),[]),
    ((1),[4,11]),
    ((-1),[2,11]),
    ((-1),[10]),
    ((1),[2])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage81Areas.bound147 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage81Areas.bound150 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((1),[2,9]),
    ((1),[5,8]),
    ((-1),[2,5]),
    ((-110373/1000000),[])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage81Areas.bound152 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-97729/250000),[])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage81Areas.bound154 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((1),[]),
    ((-1),[2,11]),
    ((-1),[5,10]),
    ((1),[2,5])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage81Areas.bound155 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-181899/500000),[])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage81Areas.bound160 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((131717/250000),[]),
    ((1),[6,13]),
    ((-1),[2,13]),
    ((-1),[7,12]),
    ((1),[2,7])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage81Areas.bound163 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9]),
    ((-114063/1000000),[])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage81Areas.bound164 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((107337176733/250000000000),[]),
    ((-1),[8,11]),
    ((1),[2,11]),
    ((1),[9,10]),
    ((-1),[2,9])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage81Areas.bound165 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9]),
    ((-12391/125000),[])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage81Areas.bound166 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-93/1000),[])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage81Areas.bound168 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((-538936235341/1000000000000),[]),
    ((-1),[4,5]),
    ((1),[3,4]),
    ((1),[5])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage81Areas.bound171 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((1),[4,7]),
    ((-1),[3,4]),
    ((-1),[7]),
    ((-1),[6]),
    ((831329/1000000),[]),
    ((1),[3,6])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage81Areas.bound172 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor103,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor104 : Polynomial := [((-286935569429/500000000000),[]),
    ((-1),[4,9]),
    ((1),[3,4]),
    ((1),[9]),
    ((1),[8]),
    ((-1),[3,8])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage81Areas.bound175 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage81Areas.bound176 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor105,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor106 : Polynomial := [((14205593/10000000),[]),
    ((1),[4,11]),
    ((-1),[3,4]),
    ((-1),[11]),
    ((-1),[10]),
    ((1),[3,10])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage81Areas.bound177 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage81Areas.bound178 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((280022477571/500000000000),[]),
    ((1),[9]),
    ((1),[5,8]),
    ((-1),[5]),
    ((-1),[3,8])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage81Areas.bound183 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10]),
    ((-11273/40000),[])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage81Areas.bound184 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor109,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor110 : Polynomial := [((5833/10000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage81Areas.bound185 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10]),
    ((-151193/500000),[])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage81Areas.bound190 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor111,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor112 : Polynomial := [((17/32),[]),
    ((1),[6,11]),
    ((-1),[3,6]),
    ((-1),[11]),
    ((-1),[7,10]),
    ((1),[7]),
    ((1),[3,10])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage81Areas.bound191 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage81Areas.bound194 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor113,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor114 : Polynomial := [((49136329381/250000000000),[]),
    ((1),[8,11]),
    ((-1),[3,8]),
    ((-1),[11]),
    ((-1),[9,10]),
    ((1),[9]),
    ((1),[3,10])]
theorem factor114_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage81Areas.bound195 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage81Areas.bound198 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((121807847767/200000000000),[]),
    ((1),[4,9]),
    ((1),[5,8]),
    ((-1),[4,5]),
    ((-1),[8])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage81Areas.bound203 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage81Areas.bound204 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((58216201/200000000),[]),
    ((1),[4,11]),
    ((1),[5,10]),
    ((-1),[4,5]),
    ((-1),[10])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage81Areas.bound205 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10]),
    ((-30983/200000),[])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage81Areas.bound210 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((61731/125000),[]),
    ((-1),[6,11]),
    ((1),[6]),
    ((1),[4,11]),
    ((1),[7,10]),
    ((-1),[4,7]),
    ((-1),[10])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage81Areas.bound211 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((1),[6,13]),
    ((-1),[6]),
    ((-1),[4,13]),
    ((-1),[7,12]),
    ((1),[4,7]),
    ((1),[12]),
    ((-30701/200000),[])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage81Areas.bound212 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10]),
    ((-62171/200000),[])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage81Areas.bound214 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor122,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor123 : Polynomial := [((156267377/250000000),[]),
    ((-1),[8,11]),
    ((1),[8]),
    ((1),[4,11]),
    ((1),[9,10]),
    ((-1),[4,9]),
    ((-1),[10])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage81Areas.bound215 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((1),[8,13]),
    ((-1),[8]),
    ((-1),[4,13]),
    ((-1),[9,12]),
    ((1),[4,9]),
    ((1),[12]),
    ((-24971/200000),[])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage81Areas.bound216 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage81Areas.bound218 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((1),[6,9]),
    ((-1),[5,6]),
    ((-1),[7,8]),
    ((1),[5,8]),
    ((-93/1000),[])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor126.eval phys := by
  have he := Stage81Areas.bound220 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor126,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor127 : Polynomial := [((308519/500000),[]),
    ((-1),[6,11]),
    ((1),[5,6]),
    ((1),[7,10]),
    ((-1),[5,10])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor127.eval phys := by
  have he := Stage81Areas.bound223 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor127,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor128 : Polynomial := [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10]),
    ((-72609/200000),[])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor128.eval phys := by
  have he := Stage81Areas.bound226 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor128,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor129 : Polynomial := [((1),[8,13]),
    ((-1),[5,8]),
    ((-1),[9,12]),
    ((1),[5,12]),
    ((-8711/50000),[])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor129.eval phys := by
  have he := Stage81Areas.bound228 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor129,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor130 : Polynomial := [((357633/500000),[]),
    ((-1),[8,11]),
    ((1),[7,8]),
    ((1),[6,11]),
    ((1),[9,10]),
    ((-1),[6,9]),
    ((-1),[7,10])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor130.eval phys := by
  have he := Stage81Areas.bound233 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor130,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor131 : Polynomial := [((-1),[10,13]),
    ((1),[7,10]),
    ((1),[6,13]),
    ((1),[11,12]),
    ((-1),[6,11]),
    ((-1),[7,12]),
    ((-93503/1000000),[])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor131.eval phys := by
  have he := Stage81Areas.bound236 S ht (earlier81 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor131,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor132 : Polynomial := [((1),[0]),
    ((-33263/250000),[])]
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor132.eval phys := by
  have he : (((33263/250000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor132,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor133 : Polynomial := [((277529/500000),[]),
    ((-1),[0])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor133.eval phys := by
  have he : phys 0 ≤ (((277529/500000) : ℚ) : ℝ) := (hf 0).2
  norm_num [factor133,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor134 : Polynomial := [((1),[1]),
    ((-13409/125000),[])]
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor134.eval phys := by
  have he : (((13409/125000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor134,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor135 : Polynomial := [((349/1000),[]),
    ((-1),[1])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor135.eval phys := by
  have he : phys 1 ≤ (((349/1000) : ℚ) : ℝ) := (hf 1).2
  norm_num [factor135,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor136 : Polynomial := [((1),[2]),
    ((-135501/250000),[])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor136.eval phys := by
  have he : (((135501/250000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor136,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor137 : Polynomial := [((161249/200000),[]),
    ((-1),[2])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor137.eval phys := by
  have he : phys 2 ≤ (((161249/200000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor137,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor138 : Polynomial := [((1),[3]),
    ((-4167/10000),[])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor138.eval phys := by
  have he : (((4167/10000) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor138,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor139 : Polynomial := [((1),[4]),
    ((-279/1000),[])]
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor139.eval phys := by
  have he : (((279/1000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor139,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor140 : Polynomial := [((521687/1000000),[]),
    ((-1),[4])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor140.eval phys := by
  have he : phys 4 ≤ (((521687/1000000) : ℚ) : ℝ) := (hf 4).2
  norm_num [factor140,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor141 : Polynomial := [((1),[5]),
    ((-672257/1000000),[])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor141.eval phys := by
  have he : (((672257/1000000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor141,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor142 : Polynomial := [((1),[]),
    ((-1),[5])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor142.eval phys := by
  have he : phys 5 ≤ (((1) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor142,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor143 : Polynomial := [((76547/200000),[]),
    ((-1),[6])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor143.eval phys := by
  have he : phys 6 ≤ (((76547/200000) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor143,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor144 : Polynomial := [((1),[7]),
    ((-323347/1000000),[])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor144.eval phys := by
  have he : (((323347/1000000) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor144,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor145 : Polynomial := [((733897/1000000),[]),
    ((-1),[7])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor145.eval phys := by
  have he : phys 7 ≤ (((733897/1000000) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor145,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor146 : Polynomial := [((1),[8]),
    ((-793109/1000000),[])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor146.eval phys := by
  have he : (((793109/1000000) : ℚ) : ℝ) ≤ phys 8 := (hf 8).1
  norm_num [factor146,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor147 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor147.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor147,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor148 : Polynomial := [((1),[9]),
    ((-33263/250000),[])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor148.eval phys := by
  have he : (((33263/250000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor148,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor149 : Polynomial := [((1),[10]),
    ((-757313/1000000),[])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor149.eval phys := by
  have he : (((757313/1000000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor149,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor150 : Polynomial := [((1),[]),
    ((-1),[10])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor150.eval phys := by
  have he : phys 10 ≤ (((1) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor150,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor151 : Polynomial := [((1),[11]),
    ((-401831/500000),[])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor151.eval phys := by
  have he : (((401831/500000) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor151,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor152 : Polynomial := [((1),[]),
    ((-1),[11])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor152.eval phys := by
  have he : phys 11 ≤ (((1) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor152,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor153 : Polynomial := [((840563/1000000),[]),
    ((-1),[12])]
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor153.eval phys := by
  have he : phys 12 ≤ (((840563/1000000) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor153,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor154 : Polynomial := Stage81Coordinates.factor0
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor154.eval phys := by
  exact Stage81Coordinates.factor0_nonneg S ht hi hs

def factor155 : Polynomial := Stage81Coordinates.factor1
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor155.eval phys := by
  exact Stage81Coordinates.factor1_nonneg S ht hi hs

def factor156 : Polynomial := Stage81Coordinates.factor2
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor156.eval phys := by
  exact Stage81Coordinates.factor2_nonneg S ht hi hs

def factor157 : Polynomial := Stage81Coordinates.factor3
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor157.eval phys := by
  exact Stage81Coordinates.factor3_nonneg S ht hi hs

def factor158 : Polynomial := Stage81Coordinates.factor4
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor158.eval phys := by
  exact Stage81Coordinates.factor4_nonneg S ht hi hs

def factor159 : Polynomial := Stage81Coordinates.factor5
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor159.eval phys := by
  exact Stage81Coordinates.factor5_nonneg S ht hi hs

def factor160 : Polynomial := Stage81Coordinates.factor6
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor160.eval phys := by
  exact Stage81Coordinates.factor6_nonneg S ht hi hs

def factor161 : Polynomial := Stage81Coordinates.factor7
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor161.eval phys := by
  exact Stage81Coordinates.factor7_nonneg S ht hi hs

def factor162 : Polynomial := Stage81Coordinates.factor8
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor162.eval phys := by
  exact Stage81Coordinates.factor8_nonneg S ht hi hs

def factor163 : Polynomial := Stage81Coordinates.factor9
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor163.eval phys := by
  exact Stage81Coordinates.factor9_nonneg S ht hi hs

def factor164 : Polynomial := Stage81Coordinates.factor10
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor164.eval phys := by
  exact Stage81Coordinates.factor10_nonneg S ht hi hs

def factor165 : Polynomial := Stage81Coordinates.factor11
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor165.eval phys := by
  exact Stage81Coordinates.factor11_nonneg S ht hi hs

def factor166 : Polynomial := Stage81Coordinates.factor12
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor166.eval phys := by
  exact Stage81Coordinates.factor12_nonneg S ht hi hs

def factor167 : Polynomial := Stage81Coordinates.factor13
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor167.eval phys := by
  exact Stage81Coordinates.factor13_nonneg S ht hi hs

def factor168 : Polynomial := Stage81Coordinates.factor14
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor168.eval phys := by
  exact Stage81Coordinates.factor14_nonneg S ht hi hs

def factor169 : Polynomial := Stage81Coordinates.factor15
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor169.eval phys := by
  exact Stage81Coordinates.factor15_nonneg S ht hi hs

def factor170 : Polynomial := Stage81Coordinates.factor16
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor170.eval phys := by
  exact Stage81Coordinates.factor16_nonneg S ht hi hs

def factor171 : Polynomial := Stage81Coordinates.factor17
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor171.eval phys := by
  exact Stage81Coordinates.factor17_nonneg S ht hi hs

def factor172 : Polynomial := Stage81Coordinates.factor18
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor172.eval phys := by
  exact Stage81Coordinates.factor18_nonneg S ht hi hs

def factor173 : Polynomial := Stage81Coordinates.factor19
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor173.eval phys := by
  exact Stage81Coordinates.factor19_nonneg S ht hi hs

def factor174 : Polynomial := Stage81Coordinates.factor20
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor174.eval phys := by
  exact Stage81Coordinates.factor20_nonneg S ht hi hs

def factor175 : Polynomial := Stage81Coordinates.factor21
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor175.eval phys := by
  exact Stage81Coordinates.factor21_nonneg S ht hi hs

def factor176 : Polynomial := Stage81Coordinates.factor22
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor176.eval phys := by
  exact Stage81Coordinates.factor22_nonneg S ht hi hs

def factor177 : Polynomial := Stage81Coordinates.factor23
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor177.eval phys := by
  exact Stage81Coordinates.factor23_nonneg S ht hi hs

def factor178 : Polynomial := Stage81Coordinates.factor24
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor178.eval phys := by
  exact Stage81Coordinates.factor24_nonneg S ht hi hs

def factor179 : Polynomial := Stage81Coordinates.factor25
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor179.eval phys := by
  exact Stage81Coordinates.factor25_nonneg S ht hi hs

def factor180 : Polynomial := Stage81Coordinates.factor26
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor180.eval phys := by
  exact Stage81Coordinates.factor26_nonneg S ht hi hs

def factor181 : Polynomial := Stage81Coordinates.factor27
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor181.eval phys := by
  exact Stage81Coordinates.factor27_nonneg S ht hi hs

def factor182 : Polynomial := Stage81Coordinates.factor28
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor182.eval phys := by
  exact Stage81Coordinates.factor28_nonneg S ht hi hs

def factor183 : Polynomial := Stage81Coordinates.factor29
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor183.eval phys := by
  exact Stage81Coordinates.factor29_nonneg S ht hi hs

def factor184 : Polynomial := Stage81Coordinates.factor30
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor184.eval phys := by
  exact Stage81Coordinates.factor30_nonneg S ht hi hs

def factor185 : Polynomial := Stage81Coordinates.factor31
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor185.eval phys := by
  exact Stage81Coordinates.factor31_nonneg S ht hi hs

def factor186 : Polynomial := Stage81Coordinates.factor32
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor186.eval phys := by
  exact Stage81Coordinates.factor32_nonneg S ht hi hs

def factor187 : Polynomial := Stage81Coordinates.factor33
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor187.eval phys := by
  exact Stage81Coordinates.factor33_nonneg S ht hi hs

def factor188 : Polynomial := Stage81Coordinates.factor34
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor188.eval phys := by
  exact Stage81Coordinates.factor34_nonneg S ht hi hs

def factor189 : Polynomial := Stage81Coordinates.factor35
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor189.eval phys := by
  exact Stage81Coordinates.factor35_nonneg S ht hi hs

def factor190 : Polynomial := Stage81Coordinates.factor36
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor190.eval phys := by
  exact Stage81Coordinates.factor36_nonneg S ht hi hs

def factor191 : Polynomial := Stage81Coordinates.factor37
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor191.eval phys := by
  exact Stage81Coordinates.factor37_nonneg S ht hi hs

def factor192 : Polynomial := Stage81Coordinates.factor38
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor192.eval phys := by
  exact Stage81Coordinates.factor38_nonneg S ht hi hs

def factor193 : Polynomial := Stage81Coordinates.factor39
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor193.eval phys := by
  exact Stage81Coordinates.factor39_nonneg S ht hi hs

def factor194 : Polynomial := Stage81Coordinates.factor40
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor194.eval phys := by
  exact Stage81Coordinates.factor40_nonneg S ht hi hs

def factor195 : Polynomial := Stage81Coordinates.factor41
theorem factor195_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor195.eval phys := by
  exact Stage81Coordinates.factor41_nonneg S ht hi hs

def factor196 : Polynomial := Stage81Coordinates.factor42
theorem factor196_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor196.eval phys := by
  exact Stage81Coordinates.factor42_nonneg S ht hi hs

def factor197 : Polynomial := Stage81Coordinates.factor43
theorem factor197_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor197.eval phys := by
  exact Stage81Coordinates.factor43_nonneg S ht hi hs

def factor198 : Polynomial := Stage81Coordinates.factor44
theorem factor198_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor198.eval phys := by
  exact Stage81Coordinates.factor44_nonneg S ht hi hs

def factor199 : Polynomial := Stage81Coordinates.factor45
theorem factor199_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor199.eval phys := by
  exact Stage81Coordinates.factor45_nonneg S ht hi hs

def factor200 : Polynomial := Stage81Coordinates.factor46
theorem factor200_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor200.eval phys := by
  exact Stage81Coordinates.factor46_nonneg S ht hi hs

def factor201 : Polynomial := Stage81Coordinates.factor47
theorem factor201_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given)
    (hi : Box.Holds Stage81Coordinates.initial phys) (hf : Box.Holds Stage81Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context27.facts) : 0 ≤ factor201.eval phys := by
  exact Stage81Coordinates.factor47_nonneg S ht hi hs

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
    factor201]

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
    .physical 201], [(8912100,[0,107]),
    (13048400,[0,134]),
    (17576500,[0,169]),
    (5651800,[1,101]),
    (3260000,[1,115]),
    (7393900,[2,72]),
    (8364200,[2,81]),
    (5652000,[2,85]),
    (2358000,[2,86]),
    (10364300,[2,87]),
    (5668400,[2,90]),
    (10722200,[2,94]),
    (8790400,[2,111]),
    (104992000,[2,113]),
    (9652400,[2,120]),
    (6554000,[2,125]),
    (8364200,[2,127]),
    (58474300,[2,151]),
    (1749700,[2,156]),
    (2979100,[2,159]),
    (9522500,[2,161]),
    (119726100,[2,162]),
    (3488500,[2,169]),
    (2515400,[2,173]),
    (1045000,[2,174]),
    (154827300,[2,178]),
    (1459100,[2,180]),
    (7817500,[2,182]),
    (1045000,[3,89]),
    (2879600,[3,91]),
    (1127400,[3,182]),
    (8364200,[4,102]),
    (2358000,[4,125]),
    (11100100,[5,117]),
    (3843600,[6,148]),
    (5593600,[6,169]),
    (7393900,[7,65]),
    (119968000,[7,113]),
    (169000,[8,113]),
    (858800,[9,180]),
    (17658700,[10,65]),
    (13526000,[10,113]),
    (1875100,[10,174]),
    (3624000,[11,115]),
    (10885000,[11,125]),
    (1215700,[11,140]),
    (3830500,[11,168]),
    (3071500,[12,139]),
    (2412800,[12,181]),
    (1875100,[13,82]),
    (1638700,[13,105]),
    (7225000,[13,115]),
    (2358000,[14,117]),
    (176395000,[15,113]),
    (7294400,[16,65]),
    (131000,[16,115]),
    (6167000,[16,168]),
    (2067000,[17,107]),
    (3798000,[18,125]),
    (1517500,[18,140]),
    (120122800,[19,26]),
    (20476000,[19,50]),
    (231058500,[19,77]),
    (4505200,[19,82]),
    (139870500,[19,101]),
    (209262000,[19,107]),
    (84121000,[19,115]),
    (732400,[20,56]),
    (20742800,[20,68]),
    (2358000,[20,91]),
    (573700,[20,139]),
    (624800,[20,181]),
    (11819800,[21,83]),
    (176395400,[21,98]),
    (154700,[21,180]),
    (17154600,[22,65]),
    (79500,[22,124]),
    (4000,[22,125]),
    (27006100,[22,169]),
    (877200,[23,139]),
    (2067000,[24,115]),
    (2067000,[24,125]),
    (1653400,[25,82]),
    (600200,[26,55]),
    (8364200,[26,57]),
    (13458100,[26,70]),
    (123674000,[26,114]),
    (2358000,[26,125]),
    (44577800,[26,149]),
    (44741700,[26,151]),
    (23822400,[26,156]),
    (164700700,[26,157]),
    (120122800,[26,159]),
    (26705800,[26,160]),
    (2358000,[26,167]),
    (814700,[26,181]),
    (79500,[27,77]),
    (11720800,[28,62]),
    (79500,[28,63]),
    (2358000,[29,65]),
    (3607000,[29,113]),
    (44577800,[29,132]),
    (146500,[29,170]),
    (791400,[29,174]),
    (44577800,[29,176]),
    (5364900,[30,50]),
    (1629000,[31,113]),
    (12645400,[31,138]),
    (2358000,[32,91]),
    (8700,[32,180]),
    (154700,[33,180]),
    (1439100,[34,152]),
    (660000,[34,169]),
    (489600,[35,174]),
    (9611000,[36,50]),
    (94500,[36,101]),
    (2142100,[36,107]),
    (32000,[36,115]),
    (1549000,[37,113]),
    (5029200,[38,55]),
    (13458100,[38,57]),
    (13458100,[38,81]),
    (123674000,[38,114]),
    (163800,[38,151]),
    (44004200,[38,155]),
    (15816100,[38,156]),
    (44577800,[38,157]),
    (18699500,[38,160]),
    (15816100,[38,167]),
    (8700,[38,180]),
    (189800,[38,181]),
    (2358000,[39,46]),
    (176395400,[40,82]),
    (1706400,[41,140]),
    (1875100,[42,52]),
    (2733300,[43,134]),
    (4952100,[44,147]),
    (13371500,[44,181]),
    (2975500,[45,82]),
    (5305300,[46,50]),
    (68236300,[46,77]),
    (145766000,[46,115]),
    (1936000,[46,125]),
    (10999900,[47,138]),
    (2310000,[48,115]),
    (2358000,[49,115]),
    (16103200,[50,83]),
    (82458500,[50,84]),
    (25004600,[50,86]),
    (5350100,[50,118]),
    (68137800,[50,150]),
    (8058200,[50,154]),
    (38676100,[50,157]),
    (29315700,[50,159]),
    (5158000,[50,160]),
    (19656700,[50,161]),
    (32008100,[50,167]),
    (997300,[50,179]),
    (920400,[50,181]),
    (6410100,[51,56]),
    (101345000,[51,113]),
    (2118200,[51,117]),
    (59523500,[51,181]),
    (6163700,[52,65]),
    (90715000,[52,115]),
    (44281000,[52,125]),
    (217705200,[53,152]),
    (3904100,[54,105]),
    (2623000,[54,113]),
    (841000,[54,115]),
    (773000,[54,125]),
    (6365200,[54,168]),
    (63657000,[55,115]),
    (88450000,[55,152]),
    (101127000,[56,113]),
    (1059700,[56,180]),
    (2563500,[57,82]),
    (2342100,[57,101]),
    (761400,[58,107]),
    (1312600,[59,117]),
    (86985000,[60,115]),
    (101527100,[61,82]),
    (1230200,[62,65]),
    (3436700,[62,124]),
    (65386200,[62,147]),
    (462900,[62,169]),
    (32000,[64,125]),
    (2979100,[64,133]),
    (454900,[64,181]),
    (2358000,[65,85]),
    (2358000,[65,95]),
    (103168000,[65,114]),
    (6163700,[65,156]),
    (163191500,[65,157]),
    (8364200,[65,159]),
    (6881300,[65,160]),
    (2576900,[65,162]),
    (2358000,[65,167]),
    (38922000,[66,101]),
    (13458100,[67,92]),
    (117547000,[69,113]),
    (1549000,[71,113]),
    (103168000,[73,113]),
    (46501900,[74,101]),
    (5594500,[74,107]),
    (109041000,[74,113]),
    (262400,[75,153]),
    (353500,[75,169]),
    (109041000,[76,113]),
    (196000,[76,140]),
    (46501900,[77,83]),
    (52659000,[77,86]),
    (2358000,[77,87]),
    (40533700,[77,105]),
    (2118200,[77,109]),
    (328792000,[77,114]),
    (1549000,[77,116]),
    (1660500,[77,122]),
    (68000,[77,125]),
    (49188600,[77,151]),
    (53565000,[77,154]),
    (293981000,[77,157]),
    (256872700,[77,159]),
    (68236300,[77,160]),
    (4776300,[77,161]),
    (55001200,[77,167]),
    (4437100,[77,171]),
    (108500,[77,179]),
    (134200,[77,181]),
    (152393300,[78,148]),
    (8218100,[79,82]),
    (22286000,[79,174]),
    (4995000,[80,113]),
    (1792000,[80,115]),
    (13492700,[81,82]),
    (1073200,[81,101]),
    (82458000,[82,85]),
    (9923600,[82,90]),
    (5984000,[82,94]),
    (109041000,[82,114]),
    (3209000,[82,125]),
    (68449000,[82,149]),
    (336766200,[82,151]),
    (12438500,[82,156]),
    (11021400,[82,159]),
    (86841100,[82,160]),
    (376450900,[82,162]),
    (766000,[82,180]),
    (58190700,[82,182]),
    (15670900,[83,168]),
    (4704000,[84,113]),
    (2135000,[85,107]),
    (70000,[85,115]),
    (280000,[85,117]),
    (167534000,[85,138]),
    (154664000,[85,169]),
    (2358000,[87,107]),
    (4716000,[87,115]),
    (1334000,[88,115]),
    (74698500,[89,169]),
    (62700,[90,101]),
    (16898000,[90,113]),
    (2918300,[93,137]),
    (2310400,[94,107]),
    (424600,[95,168]),
    (103168000,[96,113]),
    (103168000,[97,113]),
    (1504000,[98,168]),
    (1607900,[99,169]),
    (109041000,[100,113]),
    (1983200,[100,137]),
    (130565000,[101,114]),
    (42131500,[101,122]),
    (2212700,[101,128]),
    (370977900,[101,154]),
    (6659000,[101,156]),
    (172706900,[101,157]),
    (163059300,[101,159]),
    (106636300,[101,160]),
    (31880400,[101,161]),
    (1073200,[101,167]),
    (255040300,[101,172]),
    (211600,[101,179]),
    (134200,[101,181]),
    (606700,[103,152]),
    (43300,[104,180]),
    (64100,[105,180]),
    (31800,[106,117]),
    (3224200,[106,169]),
    (113581000,[107,114]),
    (3684000,[107,145]),
    (828100,[107,155]),
    (70832200,[107,156]),
    (143630100,[107,157]),
    (213548800,[107,159]),
    (2728100,[107,160]),
    (31800,[107,167]),
    (80900,[107,182]),
    (2507000,[108,115]),
    (542600,[108,150]),
    (828300,[108,153]),
    (529900,[108,181]),
    (32000,[110,125]),
    (2255500,[112,169]),
    (109040000,[113,113]),
    (20505000,[113,120]),
    (132000,[113,150]),
    (64241000,[113,152]),
    (352296000,[113,154]),
    (64497000,[113,160]),
    (12784000,[113,163]),
    (4381000,[113,164]),
    (2838000,[113,165]),
    (55000,[113,167]),
    (4291000,[113,168]),
    (110000,[113,180]),
    (18251000,[113,181]),
    (109040000,[114,115]),
    (1255000,[115,116]),
    (70000,[115,125]),
    (858000,[115,145]),
    (172089000,[115,148]),
    (78765000,[115,151]),
    (85943000,[115,155]),
    (60892000,[115,156]),
    (27033000,[115,157]),
    (85503000,[115,159]),
    (210346000,[115,162]),
    (9991000,[115,165]),
    (1007000,[115,167]),
    (62496000,[115,168]),
    (5235000,[115,171]),
    (103000,[115,180]),
    (2855600,[117,136]),
    (297000,[117,139]),
    (1296100,[117,158]),
    (165500,[117,181]),
    (551100,[118,169]),
    (627800,[119,170]),
    (1126300,[121,138]),
    (470800,[123,181]),
    (177660000,[124,138]),
    (93666000,[125,132]),
    (224262000,[125,138]),
    (1328000,[125,152]),
    (1915000,[125,173]),
    (8700,[126,180]),
    (3452400,[129,169]),
    (8700,[130,180]),
    (1699200,[131,138]),
    (6783700,[132,152]),
    (47976200,[132,169]),
    (6263900,[132,173]),
    (222801500,[133,139]),
    (6955700,[133,180]),
    (580200,[134,166]),
    (108927600,[135,152]),
    (18380100,[137,137]),
    (6059800,[137,141]),
    (200504500,[137,148]),
    (23880400,[137,168]),
    (119243600,[138,147]),
    (1878300,[138,182]),
    (1958400,[139,180]),
    (27774200,[139,181]),
    (111953100,[140,152]),
    (462800,[141,152]),
    (2696700,[142,177]),
    (9978800,[143,152]),
    (9978800,[144,150]),
    (34838000,[146,181]),
    (3759400,[147,169]),
    (1444300,[148,152]),
    (34354900,[148,180]),
    (1045700,[148,182]),
    (70794300,[150,181]),
    (70816600,[152,180]),
    (89800,[152,181]),
    (3490000,[163,164]),
    (24150000,[163,170]),
    (40190800,[164,181]),
    (1369800,[165,174]),
    (2563500,[166,169]),
    (15100,[168,171]),
    (1063500,[168,180]),
    (8754700,[169,179]),
    (7149700,[170,181]),
    (83100,[174,180]),
    (202500,[174,182]),
    (5526200,[175,181]),
    (9500,[180,180]),
    (12900,[181,181]),
    (1735000,[139,183]),
    (2354000,[148,183]),
    (10696700,[148,184]),
    (10613400,[152,185]),
    (54819200,[152,186]),
    (7971700,[152,187]),
    (3690400,[152,188]),
    (26321100,[152,189]),
    (1039800,[152,190]),
    (6142300,[152,191]),
    (2289000,[137,192]),
    (3289000,[138,192]),
    (1365000,[152,192]),
    (11165000,[152,193]),
    (1927400,[152,194]),
    (70200,[150,195]),
    (839200,[152,196]),
    (815100,[152,197]),
    (88135000,[152,198]),
    (203030900,[148,199]),
    (81087000,[152,200]),
    (43200,[152,201])]⟩

theorem combination_checked : combination.check factors Stage81Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context27.given) : False := by
  have hi := Stage81Coordinates.initial_holds S ht hg
  have hf := Stage81Coordinates.final_holds S ht hg
  have hs := Context27.facts_hold S ht hg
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
    factor201_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage81Weighted
