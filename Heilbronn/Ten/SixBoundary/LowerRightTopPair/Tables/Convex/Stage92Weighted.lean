module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage92Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage92Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 92 of the convex catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage92Weighted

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

theorem earlier92 (hg : AllHold (SFact.Holds W) Context28.given) :
    AllHold (SFact.Holds W) Context28.given := by
  have he : Context28.given.all (Context28.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage92Areas.bound0 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((3679713209/12500000000),[]),
    ((1),[0,1]),
    ((-1),[0,2])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage92Areas.bound1 S ht (earlier92 hg)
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
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage92Areas.bound2 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor2,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor3 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage92Areas.bound6 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor3,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor4 : Polynomial := [((1),[1,7]),
    ((-1),[0,1]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage92Areas.bound8 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12]),
    ((-93/1000),[])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage92Areas.bound14 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor5,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor6 : Polynomial := [((29801699997/62500000000),[]),
    ((-1),[1,13]),
    ((1),[0,1]),
    ((-1),[0,12])]
theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage92Areas.bound15 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor6,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor7 : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0]),
    ((-93/1000),[])]
theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage92Areas.bound16 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor7,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor8 : Polynomial := [((1722856521/3125000000),[]),
    ((-1),[2,3]),
    ((1),[0,2]),
    ((-1),[0])]
theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage92Areas.bound17 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4]),
    ((-279/1000),[])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage92Areas.bound18 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((91705198969/125000000000),[]),
    ((-1),[2]),
    ((1),[0,2]),
    ((-1),[0,4])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage92Areas.bound19 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-30941/100000),[])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage92Areas.bound20 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((42777810527/62500000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage92Areas.bound21 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage92Areas.bound22 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10]),
    ((-93/1000),[])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage92Areas.bound26 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((1),[2,13]),
    ((-1),[0,2]),
    ((1),[0,12]),
    ((-1439/12500),[])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage92Areas.bound28 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((170513/250000),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage92Areas.bound30 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor16,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor17 : Polynomial := [((-41529192881/250000000000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage92Areas.bound31 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor17,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor18 : Polynomial := [((216031/250000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage92Areas.bound33 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage92Areas.bound34 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((109261836119/250000000000),[]),
    ((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage92Areas.bound35 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12]),
    ((-131191/1000000),[])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage92Areas.bound40 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((7430813943/10000000000),[]),
    ((-1),[13]),
    ((1),[0]),
    ((1),[3,12]),
    ((-1),[0,12])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage92Areas.bound41 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage92Areas.bound42 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((216031/250000),[]),
    ((1),[4,9]),
    ((-1),[0,4]),
    ((-1),[8]),
    ((1),[0,8])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage92Areas.bound47 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-154123/500000),[])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage92Areas.bound50 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((600891499353/1000000000000),[]),
    ((1),[4,13]),
    ((-1),[0,4]),
    ((-1),[12]),
    ((1),[0,12])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage92Areas.bound51 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-12341/100000),[])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage92Areas.bound52 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((40279195981/125000000000),[]),
    ((-1),[5,6]),
    ((1),[0,6])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage92Areas.bound53 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((1),[5,10]),
    ((-1),[0,10]),
    ((-30941/100000),[])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage92Areas.bound56 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((1),[5,12]),
    ((-1),[0,12]),
    ((-30941/100000),[])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage92Areas.bound58 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((166222244547/250000000000),[]),
    ((-1),[5,12]),
    ((1),[0,12])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage92Areas.bound59 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage92Areas.bound62 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((-1),[6,13]),
    ((1),[0,6]),
    ((1),[7,12]),
    ((-1),[0,12]),
    ((-93/1000),[])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage92Areas.bound64 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((2494528247/6250000000),[]),
    ((-1),[2,3]),
    ((1),[1,3])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage92Areas.bound73 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((136889/200000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage92Areas.bound75 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((5383981259/12500000000),[]),
    ((-1),[2,7]),
    ((1),[1,7])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage92Areas.bound79 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage92Areas.bound80 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((58826541971/100000000000),[]),
    ((-1),[2,11]),
    ((1),[1,11])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage92Areas.bound83 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((1),[2,13]),
    ((-1),[1,13]),
    ((-111741/1000000),[])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage92Areas.bound84 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((317123/500000),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage92Areas.bound86 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((-107623/1000000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage92Areas.bound87 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-163403/500000),[])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage92Areas.bound88 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((29847995179/31250000000),[]),
    ((-1),[5]),
    ((1),[1,5]),
    ((-1),[1,3])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage92Areas.bound89 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-70403/500000),[])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage92Areas.bound90 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3]),
    ((-25827/200000),[])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage92Areas.bound96 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((11838540073/15625000000),[]),
    ((-1),[13]),
    ((1),[1,13]),
    ((1),[3,12]),
    ((-1),[1,3])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage92Areas.bound97 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage92Areas.bound98 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage92Areas.bound100 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((265279/1000000),[]),
    ((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage92Areas.bound101 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1]),
    ((-154123/500000),[])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage92Areas.bound106 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((330907/500000),[]),
    ((1),[4,13]),
    ((-1),[1,13]),
    ((-1),[12]),
    ((1),[1])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage92Areas.bound107 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((20812857713/62500000000),[]),
    ((-1),[1,7]),
    ((-1),[5,6]),
    ((1),[1,5])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage92Areas.bound109 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-161507/500000),[])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage92Areas.bound112 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((1),[1,13]),
    ((1),[5,12]),
    ((-1),[1,5]),
    ((-279/1000),[])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage92Areas.bound114 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((769437/1000000),[]),
    ((-1),[1,13]),
    ((-1),[5,12]),
    ((1),[1,5])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage92Areas.bound115 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((34308300537/62500000000),[]),
    ((1),[6,9]),
    ((-1),[1,9]),
    ((-1),[7,8]),
    ((1),[1,7])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage92Areas.bound117 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7]),
    ((-68507/500000),[])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage92Areas.bound118 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((-1),[6,13]),
    ((1),[1,13]),
    ((1),[7,12]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage92Areas.bound120 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((354092223189/500000000000),[]),
    ((-1),[8,11]),
    ((1),[1,11]),
    ((1),[9,10]),
    ((-1),[1,9])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage92Areas.bound123 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-55603/500000),[])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage92Areas.bound126 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage92Areas.bound134 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((16339301067/31250000000),[]),
    ((-1),[13]),
    ((1),[2,13]),
    ((1),[3,12]),
    ((-1),[2,3])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage92Areas.bound139 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((48732196743/100000000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage92Areas.bound141 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((207187846791/500000000000),[]),
    ((-1),[4,7]),
    ((1),[2,7]),
    ((1),[6]),
    ((-1),[2])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage92Areas.bound143 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage92Areas.bound148 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage92Areas.bound150 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((1),[2,13]),
    ((1),[5,12]),
    ((-1),[2,5]),
    ((-93/1000),[])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage92Areas.bound156 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((-1),[6,9]),
    ((1),[2,9]),
    ((1),[7,8]),
    ((-1),[2,7]),
    ((-23801/250000),[])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage92Areas.bound158 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((-1),[6,13]),
    ((1),[2,13]),
    ((1),[7,12]),
    ((-1),[2,7]),
    ((-93/1000),[])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage92Areas.bound162 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((582125757879/1000000000000),[]),
    ((1),[6,13]),
    ((-1),[2,13]),
    ((-1),[7,12]),
    ((1),[2,7])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage92Areas.bound163 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage92Areas.bound164 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage92Areas.bound166 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((907/1000),[])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage92Areas.bound170 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((689076082099/500000000000),[]),
    ((1),[4,11]),
    ((-1),[3,4]),
    ((-1),[11]),
    ((-1),[10]),
    ((1),[3,10])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage92Areas.bound177 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage92Areas.bound178 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6]),
    ((-93/1000),[])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage92Areas.bound180 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((86838527879/200000000000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage92Areas.bound185 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((1),[13]),
    ((1),[5,12]),
    ((-1),[5]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage92Areas.bound186 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((1),[6,9]),
    ((-1),[3,6]),
    ((-1),[9]),
    ((-1),[7,8]),
    ((1),[7]),
    ((1),[3,8]),
    ((-93/1000),[])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage92Areas.bound188 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((18319135327/50000000000),[]),
    ((-1),[6,9]),
    ((1),[3,6]),
    ((1),[9]),
    ((1),[7,8]),
    ((-1),[7]),
    ((-1),[3,8])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage92Areas.bound189 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((4451842221/12500000000),[]),
    ((1),[6,11]),
    ((-1),[3,6]),
    ((-1),[11]),
    ((-1),[7,10]),
    ((1),[7]),
    ((1),[3,10])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage92Areas.bound191 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((-1),[6,13]),
    ((1),[3,6]),
    ((1),[13]),
    ((1),[7,12]),
    ((-1),[7]),
    ((-1),[3,12]),
    ((-98831/1000000),[])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage92Areas.bound192 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((469033184697/1000000000000),[]),
    ((1),[6,13]),
    ((-1),[3,6]),
    ((-1),[13]),
    ((-1),[7,12]),
    ((1),[7]),
    ((1),[3,12])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage92Areas.bound193 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage92Areas.bound194 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((-1),[8,13]),
    ((1),[3,8]),
    ((1),[13]),
    ((1),[9,12]),
    ((-1),[9]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage92Areas.bound196 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage92Areas.bound198 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6]),
    ((-93/1000),[])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage92Areas.bound200 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage92Areas.bound206 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((221778629407/1000000000000),[]),
    ((1),[4,13]),
    ((1),[5,12]),
    ((-1),[4,5]),
    ((-1),[12])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage92Areas.bound207 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10]),
    ((-129167/1000000),[])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage92Areas.bound210 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((1),[6,13]),
    ((-1),[6]),
    ((-1),[4,13]),
    ((-1),[7,12]),
    ((1),[4,7]),
    ((1),[12]),
    ((-61123/500000),[])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage92Areas.bound212 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((1),[8,13]),
    ((-1),[8]),
    ((-1),[4,13]),
    ((-1),[9,12]),
    ((1),[4,9]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage92Areas.bound216 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((71486170117/125000000000),[]),
    ((-1),[8,13]),
    ((1),[8]),
    ((1),[4,13]),
    ((1),[9,12]),
    ((-1),[4,9]),
    ((-1),[12])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage92Areas.bound217 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage92Areas.bound218 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((1),[6,9]),
    ((-1),[5,6]),
    ((-1),[7,8]),
    ((1),[5,8]),
    ((-93/1000),[])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage92Areas.bound220 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((1),[6,13]),
    ((-1),[5,6]),
    ((-1),[7,12]),
    ((1),[5,12]),
    ((-93/1000),[])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage92Areas.bound224 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((222343/500000),[]),
    ((-1),[6,13]),
    ((1),[5,6]),
    ((1),[7,12]),
    ((-1),[5,12])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage92Areas.bound225 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((1),[10,13]),
    ((-1),[5,10]),
    ((-1),[11,12]),
    ((1),[5,12]),
    ((-93/1000),[])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage92Areas.bound230 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((1),[8,11]),
    ((-1),[7,8]),
    ((-1),[6,11]),
    ((-1),[9,10]),
    ((1),[6,9]),
    ((1),[7,10]),
    ((-93/1000),[])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage92Areas.bound232 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((1),[10,13]),
    ((-1),[7,10]),
    ((-1),[6,13]),
    ((-1),[11,12]),
    ((1),[6,11]),
    ((1),[7,12]),
    ((-95691/1000000),[])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage92Areas.bound236 S ht (earlier92 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((1),[0]),
    ((-33969/250000),[])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor101.eval phys := by
  have he : (((33969/250000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor101,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor102 : Polynomial := [((26881/62500),[]),
    ((-1),[0])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor102.eval phys := by
  have he : phys 0 ≤ (((26881/62500) : ℚ) : ℝ) := (hf 0).2
  norm_num [factor102,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor103 : Polynomial := [((1),[1]),
    ((-107623/1000000),[])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor103.eval phys := by
  have he : (((107623/1000000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor103,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor104 : Polynomial := [((1),[2]),
    ((-135501/250000),[])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor104.eval phys := by
  have he : (((135501/250000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor104,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor105 : Polynomial := [((198017/250000),[]),
    ((-1),[2])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor105.eval phys := by
  have he : phys 2 ≤ (((198017/250000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor105,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor106 : Polynomial := [((1),[3]),
    ((-13027/31250),[])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor106.eval phys := by
  have he : (((13027/31250) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor106,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor107 : Polynomial := [((18223/31250),[]),
    ((-1),[3])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor107.eval phys := by
  have he : phys 3 ≤ (((18223/31250) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor107,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor108 : Polynomial := [((1),[4]),
    ((-107623/1000000),[])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor108.eval phys := by
  have he : (((107623/1000000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor108,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor109 : Polynomial := [((36207/100000),[]),
    ((-1),[4])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor109.eval phys := by
  have he : phys 4 ≤ (((36207/100000) : ℚ) : ℝ) := (hf 4).2
  norm_num [factor109,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor110 : Polynomial := [((1),[5]),
    ((-141743/200000),[])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor110.eval phys := by
  have he : (((141743/200000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor110,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor111 : Polynomial := [((1),[]),
    ((-1),[5])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor111.eval phys := by
  have he : phys 5 ≤ (((1) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor111,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor112 : Polynomial := [((1),[6]),
    ((-200623/1000000),[])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor112.eval phys := by
  have he : (((200623/1000000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor112,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor113 : Polynomial := [((186451/500000),[]),
    ((-1),[6])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor113.eval phys := by
  have he : phys 6 ≤ (((186451/500000) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor113,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor114 : Polynomial := [((1),[7]),
    ((-411791/1000000),[])]
theorem factor114_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor114.eval phys := by
  have he : (((411791/1000000) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor114,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor115 : Polynomial := [((39331/62500),[]),
    ((-1),[7])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor115.eval phys := by
  have he : phys 7 ≤ (((39331/62500) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor115,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor116 : Polynomial := [((1),[8]),
    ((-808203/1000000),[])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor116.eval phys := by
  have he : (((808203/1000000) : ℚ) : ℝ) ≤ phys 8 := (hf 8).1
  norm_num [factor116,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor117 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor117.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor117,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor118 : Polynomial := [((1),[9]),
    ((-33969/250000),[])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor118.eval phys := by
  have he : (((33969/250000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor118,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor119 : Polynomial := [((1),[10]),
    ((-270163/500000),[])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor119.eval phys := by
  have he : (((270163/500000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor119,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor120 : Polynomial := [((194229/200000),[]),
    ((-1),[10])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor120.eval phys := by
  have he : phys 10 ≤ (((194229/200000) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor120,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor121 : Polynomial := [((429739/500000),[]),
    ((-1),[11])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor121.eval phys := by
  have he : phys 11 ≤ (((429739/500000) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor121,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor122 : Polynomial := [((1),[12]),
    ((-17231/40000),[])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor122.eval phys := by
  have he : (((17231/40000) : ℚ) : ℝ) ≤ phys 12 := (hf 12).1
  norm_num [factor122,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor123 : Polynomial := [((769437/1000000),[]),
    ((-1),[12])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor123.eval phys := by
  have he : phys 12 ≤ (((769437/1000000) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor123,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor124 : Polynomial := [((1),[13]),
    ((-730521/1000000),[])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor124.eval phys := by
  have he : (((730521/1000000) : ℚ) : ℝ) ≤ phys 13 := (hf 13).1
  norm_num [factor124,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor125 : Polynomial := [((1),[]),
    ((-1),[13])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor125.eval phys := by
  have he : phys 13 ≤ (((1) : ℚ) : ℝ) := (hf 13).2
  norm_num [factor125,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor126 : Polynomial := Stage92Coordinates.factor0
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor126.eval phys := by
  exact Stage92Coordinates.factor0_nonneg S ht hi hs

def factor127 : Polynomial := Stage92Coordinates.factor1
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor127.eval phys := by
  exact Stage92Coordinates.factor1_nonneg S ht hi hs

def factor128 : Polynomial := Stage92Coordinates.factor2
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor128.eval phys := by
  exact Stage92Coordinates.factor2_nonneg S ht hi hs

def factor129 : Polynomial := Stage92Coordinates.factor3
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor129.eval phys := by
  exact Stage92Coordinates.factor3_nonneg S ht hi hs

def factor130 : Polynomial := Stage92Coordinates.factor4
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor130.eval phys := by
  exact Stage92Coordinates.factor4_nonneg S ht hi hs

def factor131 : Polynomial := Stage92Coordinates.factor5
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor131.eval phys := by
  exact Stage92Coordinates.factor5_nonneg S ht hi hs

def factor132 : Polynomial := Stage92Coordinates.factor6
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor132.eval phys := by
  exact Stage92Coordinates.factor6_nonneg S ht hi hs

def factor133 : Polynomial := Stage92Coordinates.factor7
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor133.eval phys := by
  exact Stage92Coordinates.factor7_nonneg S ht hi hs

def factor134 : Polynomial := Stage92Coordinates.factor8
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor134.eval phys := by
  exact Stage92Coordinates.factor8_nonneg S ht hi hs

def factor135 : Polynomial := Stage92Coordinates.factor9
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor135.eval phys := by
  exact Stage92Coordinates.factor9_nonneg S ht hi hs

def factor136 : Polynomial := Stage92Coordinates.factor10
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor136.eval phys := by
  exact Stage92Coordinates.factor10_nonneg S ht hi hs

def factor137 : Polynomial := Stage92Coordinates.factor11
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor137.eval phys := by
  exact Stage92Coordinates.factor11_nonneg S ht hi hs

def factor138 : Polynomial := Stage92Coordinates.factor12
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor138.eval phys := by
  exact Stage92Coordinates.factor12_nonneg S ht hi hs

def factor139 : Polynomial := Stage92Coordinates.factor13
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor139.eval phys := by
  exact Stage92Coordinates.factor13_nonneg S ht hi hs

def factor140 : Polynomial := Stage92Coordinates.factor14
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor140.eval phys := by
  exact Stage92Coordinates.factor14_nonneg S ht hi hs

def factor141 : Polynomial := Stage92Coordinates.factor15
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor141.eval phys := by
  exact Stage92Coordinates.factor15_nonneg S ht hi hs

def factor142 : Polynomial := Stage92Coordinates.factor16
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor142.eval phys := by
  exact Stage92Coordinates.factor16_nonneg S ht hi hs

def factor143 : Polynomial := Stage92Coordinates.factor17
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor143.eval phys := by
  exact Stage92Coordinates.factor17_nonneg S ht hi hs

def factor144 : Polynomial := Stage92Coordinates.factor18
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor144.eval phys := by
  exact Stage92Coordinates.factor18_nonneg S ht hi hs

def factor145 : Polynomial := Stage92Coordinates.factor19
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor145.eval phys := by
  exact Stage92Coordinates.factor19_nonneg S ht hi hs

def factor146 : Polynomial := Stage92Coordinates.factor20
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor146.eval phys := by
  exact Stage92Coordinates.factor20_nonneg S ht hi hs

def factor147 : Polynomial := Stage92Coordinates.factor21
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor147.eval phys := by
  exact Stage92Coordinates.factor21_nonneg S ht hi hs

def factor148 : Polynomial := Stage92Coordinates.factor22
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor148.eval phys := by
  exact Stage92Coordinates.factor22_nonneg S ht hi hs

def factor149 : Polynomial := Stage92Coordinates.factor23
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor149.eval phys := by
  exact Stage92Coordinates.factor23_nonneg S ht hi hs

def factor150 : Polynomial := Stage92Coordinates.factor24
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor150.eval phys := by
  exact Stage92Coordinates.factor24_nonneg S ht hi hs

def factor151 : Polynomial := Stage92Coordinates.factor25
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor151.eval phys := by
  exact Stage92Coordinates.factor25_nonneg S ht hi hs

def factor152 : Polynomial := Stage92Coordinates.factor26
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor152.eval phys := by
  exact Stage92Coordinates.factor26_nonneg S ht hi hs

def factor153 : Polynomial := Stage92Coordinates.factor27
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor153.eval phys := by
  exact Stage92Coordinates.factor27_nonneg S ht hi hs

def factor154 : Polynomial := Stage92Coordinates.factor28
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor154.eval phys := by
  exact Stage92Coordinates.factor28_nonneg S ht hi hs

def factor155 : Polynomial := Stage92Coordinates.factor29
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor155.eval phys := by
  exact Stage92Coordinates.factor29_nonneg S ht hi hs

def factor156 : Polynomial := Stage92Coordinates.factor30
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor156.eval phys := by
  exact Stage92Coordinates.factor30_nonneg S ht hi hs

def factor157 : Polynomial := Stage92Coordinates.factor31
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor157.eval phys := by
  exact Stage92Coordinates.factor31_nonneg S ht hi hs

def factor158 : Polynomial := Stage92Coordinates.factor32
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor158.eval phys := by
  exact Stage92Coordinates.factor32_nonneg S ht hi hs

def factor159 : Polynomial := Stage92Coordinates.factor33
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor159.eval phys := by
  exact Stage92Coordinates.factor33_nonneg S ht hi hs

def factor160 : Polynomial := Stage92Coordinates.factor34
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor160.eval phys := by
  exact Stage92Coordinates.factor34_nonneg S ht hi hs

def factor161 : Polynomial := Stage92Coordinates.factor35
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor161.eval phys := by
  exact Stage92Coordinates.factor35_nonneg S ht hi hs

def factor162 : Polynomial := Stage92Coordinates.factor36
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor162.eval phys := by
  exact Stage92Coordinates.factor36_nonneg S ht hi hs

def factor163 : Polynomial := Stage92Coordinates.factor37
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor163.eval phys := by
  exact Stage92Coordinates.factor37_nonneg S ht hi hs

def factor164 : Polynomial := Stage92Coordinates.factor38
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor164.eval phys := by
  exact Stage92Coordinates.factor38_nonneg S ht hi hs

def factor165 : Polynomial := Stage92Coordinates.factor39
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor165.eval phys := by
  exact Stage92Coordinates.factor39_nonneg S ht hi hs

def factor166 : Polynomial := Stage92Coordinates.factor40
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given)
    (hi : Box.Holds Stage92Coordinates.initial phys) (hf : Box.Holds Stage92Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context28.facts) : 0 ≤ factor166.eval phys := by
  exact Stage92Coordinates.factor40_nonneg S ht hi hs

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
    factor166]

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
    .physical 166], [(8301000,[0,5]),
    (60329500,[0,31]),
    (4334200,[0,44]),
    (119267200,[0,52]),
    (5000000,[0,89]),
    (6271200,[0,111]),
    (111391000,[0,113]),
    (27651700,[0,129]),
    (15751600,[0,132]),
    (68547000,[1,4]),
    (26553000,[1,87]),
    (46868000,[2,4]),
    (38140000,[3,3]),
    (80308000,[3,10]),
    (14271000,[3,17]),
    (1955000,[3,18]),
    (13699000,[3,20]),
    (1620000,[3,27]),
    (52807000,[3,35]),
    (30222000,[3,36]),
    (40848000,[3,48]),
    (94774000,[3,70]),
    (7203000,[3,73]),
    (31603000,[3,83]),
    (53577000,[3,90]),
    (35814000,[3,101]),
    (1478000,[3,107]),
    (120326000,[3,108]),
    (433433000,[3,115]),
    (143120000,[3,122]),
    (38330000,[3,125]),
    (541000,[3,137]),
    (107515000,[3,147]),
    (19840000,[4,4]),
    (4334000,[4,7]),
    (15728000,[4,9]),
    (9004000,[4,25]),
    (10830000,[4,27]),
    (59627000,[4,33]),
    (247075000,[4,42]),
    (3452000,[4,44]),
    (8301000,[4,45]),
    (93861000,[4,67]),
    (5552000,[4,69]),
    (43266000,[4,75]),
    (2550000,[4,78]),
    (3452000,[4,82]),
    (32770000,[4,87]),
    (93850000,[4,89]),
    (53577000,[4,94]),
    (82500000,[4,102]),
    (117858000,[4,103]),
    (393314000,[4,107]),
    (152264000,[4,111]),
    (3731000,[4,116]),
    (455000,[4,118]),
    (121440000,[4,122]),
    (57032000,[4,124]),
    (142288000,[4,138]),
    (352305000,[4,142]),
    (50334000,[4,143]),
    (293436000,[5,66]),
    (5819000,[5,137]),
    (1597000,[5,142]),
    (16067300,[6,48]),
    (9150000,[6,87]),
    (12133000,[7,87]),
    (5000000,[8,88]),
    (31659800,[10,101]),
    (6569700,[10,125]),
    (16673800,[11,48]),
    (68631000,[12,33]),
    (5551700,[13,48]),
    (49952000,[13,87]),
    (53577000,[14,87]),
    (68164000,[15,87]),
    (7798900,[16,66]),
    (589300,[17,18]),
    (7001000,[17,58]),
    (138900,[18,37]),
    (11678200,[18,66]),
    (46444000,[18,87]),
    (24732000,[19,23]),
    (13758700,[19,120]),
    (109459100,[19,137]),
    (1421400,[21,137]),
    (11679500,[22,48]),
    (11849000,[22,87]),
    (369321700,[23,114]),
    (455000,[24,147]),
    (224805500,[25,66]),
    (2859200,[26,123]),
    (68631000,[27,33]),
    (90566000,[27,48]),
    (5552000,[27,66]),
    (57570000,[27,75]),
    (53577000,[27,94]),
    (165645000,[27,105]),
    (53866000,[27,124]),
    (6318000,[27,143]),
    (3276000,[27,144]),
    (2296000,[28,87]),
    (115962000,[28,88]),
    (53576700,[29,48]),
    (25034200,[30,48]),
    (53576700,[32,51]),
    (53577000,[32,88]),
    (13758700,[32,123]),
    (24370500,[33,42]),
    (56980300,[33,47]),
    (53576700,[33,53]),
    (504390000,[33,88]),
    (514205000,[33,89]),
    (13758700,[33,119]),
    (24900,[33,124]),
    (607800,[33,126]),
    (2359300,[33,127]),
    (23968400,[33,130]),
    (309218300,[33,131]),
    (76932500,[33,139]),
    (31603000,[34,88]),
    (29282100,[35,115]),
    (53848000,[35,118]),
    (433196000,[37,88]),
    (513719000,[37,89]),
    (593900,[37,129]),
    (3731200,[37,148]),
    (53577000,[38,87]),
    (44151900,[39,48]),
    (2727800,[40,66]),
    (14113600,[41,48]),
    (1179700,[43,125]),
    (12293000,[45,87]),
    (4928400,[46,48]),
    (16383200,[48,49]),
    (15720100,[48,62]),
    (30496800,[48,65]),
    (5362200,[48,67]),
    (34410000,[48,89]),
    (68631000,[48,96]),
    (36620800,[48,105]),
    (13347200,[48,122]),
    (15307800,[48,125]),
    (13163000,[48,130]),
    (476301500,[48,134]),
    (14113600,[48,140]),
    (484300,[48,145]),
    (3913000,[50,88]),
    (59683200,[50,101]),
    (2329200,[50,105]),
    (81730500,[51,98]),
    (442400,[51,121]),
    (81730500,[54,94]),
    (1617000,[55,87]),
    (80079000,[56,88]),
    (9816000,[57,88]),
    (22619100,[58,137]),
    (444000,[59,88]),
    (71471000,[60,88]),
    (442400,[60,125]),
    (1296953000,[61,88]),
    (1333556000,[61,89]),
    (31866300,[61,99]),
    (11519800,[61,122]),
    (138900,[61,130]),
    (30434900,[61,131]),
    (12976700,[61,132]),
    (5552000,[63,87]),
    (6919000,[64,87]),
    (3913000,[65,87]),
    (1199407000,[66,88]),
    (1324834000,[66,89]),
    (5491000,[66,116]),
    (88717400,[66,122]),
    (10694600,[66,125]),
    (324400,[66,126]),
    (11230600,[66,130]),
    (131402800,[66,132]),
    (31866000,[68,84]),
    (117130000,[68,88]),
    (455000,[68,101]),
    (3543000,[68,108]),
    (3731000,[68,137]),
    (62423000,[69,87]),
    (2756700,[69,137]),
    (31866300,[71,80]),
    (1759700,[72,112]),
    (52144500,[74,123]),
    (988700,[75,101]),
    (91959000,[75,112]),
    (142349400,[76,105]),
    (281220400,[77,117]),
    (238404000,[77,123]),
    (37046000,[79,88]),
    (38124500,[81,123]),
    (959873000,[84,88]),
    (960317000,[84,89]),
    (306776600,[84,122]),
    (23820500,[84,132]),
    (138900,[85,111]),
    (2209362000,[86,88]),
    (2208918000,[86,89]),
    (281220400,[86,117]),
    (68185400,[86,122]),
    (93627300,[86,132]),
    (9460000,[87,87]),
    (6208000,[87,97]),
    (111325000,[87,105]),
    (2215000,[87,117]),
    (139000,[87,118]),
    (38010000,[87,119]),
    (24231000,[87,122]),
    (53025000,[87,124]),
    (143259000,[87,131]),
    (8117000,[87,133]),
    (46186000,[87,136]),
    (50964000,[87,142]),
    (3910000,[88,89]),
    (781746000,[88,94]),
    (9816000,[88,100]),
    (32976000,[88,104]),
    (3700000,[88,111]),
    (127048000,[88,113]),
    (3525000,[88,117]),
    (3358000,[88,119]),
    (70901000,[88,123]),
    (1502000,[88,125]),
    (280547000,[88,128]),
    (50535000,[88,129]),
    (2796000,[88,135]),
    (125427000,[88,139]),
    (10445000,[88,149]),
    (781746000,[89,94]),
    (306170700,[91,105]),
    (7728900,[92,112]),
    (31207400,[93,123]),
    (23820500,[94,117]),
    (442400,[94,124]),
    (5491000,[95,105]),
    (41367800,[98,108]),
    (3524500,[98,117]),
    (67748400,[98,123]),
    (115000,[100,108]),
    (147490900,[101,105]),
    (17051000,[101,109]),
    (2389700,[101,147]),
    (5668000,[103,150]),
    (14192100,[104,111]),
    (33305800,[104,142]),
    (15855500,[105,110]),
    (224393700,[105,118]),
    (11944200,[105,121]),
    (60571100,[105,125]),
    (3389500,[105,141]),
    (151249500,[106,117]),
    (93558000,[107,120]),
    (34889500,[107,144]),
    (189062900,[108,111]),
    (1970300,[110,146]),
    (149900,[111,139]),
    (33943000,[112,142]),
    (103015600,[114,123]),
    (30434900,[117,142]),
    (108916800,[120,124]),
    (108916800,[121,123]),
    (17451900,[121,137]),
    (1250200,[123,123]),
    (137981000,[124,150]),
    (347900,[125,141]),
    (13596000,[142,150]),
    (839000,[123,151]),
    (9364000,[123,152]),
    (3000,[124,152]),
    (136000,[118,153]),
    (9275000,[123,154]),
    (112400,[112,155]),
    (37154900,[112,156]),
    (1148000,[123,157]),
    (776200,[122,158]),
    (4229400,[111,159]),
    (18295700,[116,160]),
    (2900,[125,161]),
    (873500,[123,162]),
    (17674200,[116,163]),
    (71013300,[120,163]),
    (43800,[125,163]),
    (10484600,[105,164]),
    (255400,[110,164]),
    (43794000,[120,164]),
    (67926300,[122,164]),
    (4077500,[108,165]),
    (11576000,[108,166]),
    (574329300,[120,166])]⟩

theorem combination_checked : combination.check factors Stage92Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context28.given) : False := by
  have hi := Stage92Coordinates.initial_holds S ht hg
  have hf := Stage92Coordinates.final_holds S ht hg
  have hs := Context28.facts_hold S ht hg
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
    factor166_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage92Weighted
