module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage155Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage155Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 155 of the triangular catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage155Weighted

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

theorem earlier155 (hg : AllHold (SFact.Holds W) Context54.given) :
    AllHold (SFact.Holds W) Context54.given := by
  have he : Context54.given.all (Context54.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage155Areas.bound0 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((194716295387/500000000000),[]),
    ((1),[0,1]),
    ((-1),[0,2])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage155Areas.bound1 S ht (earlier155 hg)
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
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage155Areas.bound2 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor2,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor3 : Polynomial := [((14719707/25000000),[]),
    ((-1),[1,3]),
    ((1),[0,1]),
    ((-1),[0])]
theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage155Areas.bound3 S ht (earlier155 hg)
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
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage155Areas.bound4 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage155Areas.bound6 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor5,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor6 : Polynomial := [((60646777/200000000),[]),
    ((-1),[1,5]),
    ((1),[0,1])]
theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage155Areas.bound7 S ht (earlier155 hg)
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
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage155Areas.bound8 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor7,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor8 : Polynomial := [((144545859929/500000000000),[]),
    ((-1),[1,7]),
    ((1),[0,1]),
    ((-1),[0,6])]
theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage155Areas.bound9 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10]),
    ((-94111/250000),[])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage155Areas.bound12 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((348915269/500000000),[]),
    ((-1),[1,11]),
    ((1),[0,1]),
    ((-1),[0,10])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage155Areas.bound13 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12]),
    ((-47611/250000),[])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage155Areas.bound14 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((502239/1000000),[]),
    ((-1),[1,13]),
    ((1),[0,1]),
    ((-1),[0,12])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage155Areas.bound15 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0]),
    ((-313951/1000000),[])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage155Areas.bound16 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((16558587537/25000000000),[]),
    ((-1),[2,3]),
    ((1),[0,2]),
    ((-1),[0])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage155Areas.bound17 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4]),
    ((-191369/500000),[])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage155Areas.bound18 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((198104155003/250000000000),[]),
    ((-1),[2]),
    ((1),[0,2]),
    ((-1),[0,4])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage155Areas.bound19 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor16,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor17 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-384377/1000000),[])]
theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage155Areas.bound20 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor17,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor18 : Polynomial := [((144893491357/200000000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage155Areas.bound21 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-1796/15625),[])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage155Areas.bound22 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-105639/1000000),[])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage155Areas.bound24 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((110106652499/250000000000),[]),
    ((-1),[2,9]),
    ((1),[0,2]),
    ((-1),[0,8])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage155Areas.bound25 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10]),
    ((-13857/20000),[])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage155Areas.bound26 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((461430226529/500000000000),[]),
    ((-1),[2,11]),
    ((1),[0,2]),
    ((-1),[0,10])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage155Areas.bound27 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((1),[2,13]),
    ((-1),[0,2]),
    ((1),[0,12]),
    ((-395781/1000000),[])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage155Areas.bound28 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((82171/125000),[]),
    ((-1),[2,13]),
    ((1),[0,2]),
    ((-1),[0,12])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage155Areas.bound29 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((158909/200000),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage155Areas.bound30 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((-40078702099/250000000000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage155Areas.bound31 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((173773/200000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage155Areas.bound33 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage155Areas.bound34 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((30323/100000),[]),
    ((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage155Areas.bound35 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((139899/250000),[]),
    ((1),[9]),
    ((-1),[0]),
    ((-1),[3,8]),
    ((1),[0,8])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage155Areas.bound37 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10]),
    ((-322621/1000000),[])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage155Areas.bound38 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((691678559039/1000000000000),[]),
    ((-1),[11]),
    ((1),[0]),
    ((1),[3,10]),
    ((-1),[0,10])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage155Areas.bound39 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((17229/40000),[]),
    ((-1),[13]),
    ((1),[0]),
    ((1),[3,12]),
    ((-1),[0,12])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage155Areas.bound41 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage155Areas.bound42 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((17736488791/40000000000),[]),
    ((-1),[4,5]),
    ((1),[0,4])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage155Areas.bound43 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6]),
    ((-87397/500000),[])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage155Areas.bound44 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8]),
    ((-82123/200000),[])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage155Areas.bound46 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((436019/500000),[]),
    ((1),[4,9]),
    ((-1),[0,4]),
    ((-1),[8]),
    ((1),[0,8])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage155Areas.bound47 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-8919/62500),[])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage155Areas.bound48 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((3989390537/5000000000),[]),
    ((1),[4,11]),
    ((-1),[0,4]),
    ((-1),[10]),
    ((1),[0,10])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage155Areas.bound49 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-119671/1000000),[])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage155Areas.bound50 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-176433/1000000),[])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage155Areas.bound52 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((1),[5,8]),
    ((-1),[0,8]),
    ((-25387/62500),[])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage155Areas.bound54 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((173773/200000),[]),
    ((-1),[5,8]),
    ((1),[0,8])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage155Areas.bound55 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((1),[5,10]),
    ((-1),[0,10]),
    ((-30107/200000),[])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage155Areas.bound56 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((173773/200000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage155Areas.bound57 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((161763/250000),[]),
    ((-1),[5,12]),
    ((1),[0,12])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage155Areas.bound59 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage155Areas.bound60 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-338897/1000000),[])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage155Areas.bound62 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((10523/20000),[]),
    ((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage155Areas.bound63 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-152897/1000000),[])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage155Areas.bound64 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10]),
    ((-13857/20000),[])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage155Areas.bound66 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((436019/500000),[]),
    ((-1),[8,11]),
    ((1),[0,8]),
    ((1),[9,10]),
    ((-1),[0,10])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage155Areas.bound67 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((305937/500000),[]),
    ((-1),[8,13]),
    ((1),[0,8]),
    ((1),[9,12]),
    ((-1),[0,12])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage155Areas.bound69 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((-1),[10,13]),
    ((1),[0,10]),
    ((1),[11,12]),
    ((-1),[0,12]),
    ((-93/1000),[])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage155Areas.bound70 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((280253/1000000),[]),
    ((1),[10,13]),
    ((-1),[0,10]),
    ((-1),[11,12]),
    ((1),[0,12])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage155Areas.bound71 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((249849295167/500000000000),[]),
    ((-1),[2,3]),
    ((1),[1,3])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage155Areas.bound73 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((726773/1000000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage155Areas.bound75 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((1),[2,5]),
    ((-1),[1,5]),
    ((-347309/1000000),[])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage155Areas.bound76 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((724466949271/1000000000000),[]),
    ((-1),[2,5]),
    ((1),[1,5])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage155Areas.bound77 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-32193/250000),[])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage155Areas.bound78 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage155Areas.bound80 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((726773/1000000),[]),
    ((-1),[2,11]),
    ((1),[1,11])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage155Areas.bound83 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((584959/1000000),[]),
    ((-1),[2,13]),
    ((1),[1,13])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage155Areas.bound85 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((3207/5000),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage155Areas.bound86 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((-26759/250000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage155Areas.bound87 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-383143/1000000),[])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage155Areas.bound88 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((240931020829/250000000000),[]),
    ((-1),[5]),
    ((1),[1,5]),
    ((-1),[1,3])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage155Areas.bound89 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-93/1000),[])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage155Areas.bound90 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((162075023493/500000000000),[]),
    ((-1),[7]),
    ((1),[1,7]),
    ((1),[3,6]),
    ((-1),[1,3])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage155Areas.bound91 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3]),
    ((-31239/250000),[])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage155Areas.bound92 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3]),
    ((-5753/15625),[])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage155Areas.bound94 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3]),
    ((-321879/1000000),[])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage155Areas.bound96 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((577987/1000000),[]),
    ((-1),[13]),
    ((1),[1,13]),
    ((1),[3,12]),
    ((-1),[1,3])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage155Areas.bound97 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage155Areas.bound98 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-112223/1000000),[])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage155Areas.bound100 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1]),
    ((-87011/250000),[])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage155Areas.bound102 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((223241/250000),[]),
    ((1),[4,9]),
    ((-1),[1,9]),
    ((-1),[8]),
    ((1),[1])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage155Areas.bound103 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-34619/100000),[])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage155Areas.bound104 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((223241/250000),[]),
    ((1),[4,11]),
    ((-1),[1,11]),
    ((-1),[10]),
    ((1),[1])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage155Areas.bound105 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((128031/200000),[]),
    ((1),[4,13]),
    ((-1),[1,13]),
    ((-1),[12]),
    ((1),[1])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage155Areas.bound107 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-125537/1000000),[])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage155Areas.bound108 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((495914895697/1000000000000),[]),
    ((-1),[1,7]),
    ((-1),[5,6]),
    ((1),[1,5])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage155Areas.bound109 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5]),
    ((-11103/31250),[])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage155Areas.bound110 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-192749/500000),[])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage155Areas.bound112 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((997934377/1000000000),[]),
    ((-1),[1,11]),
    ((-1),[5,10]),
    ((1),[1,5])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage155Areas.bound113 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((1),[1,13]),
    ((1),[5,12]),
    ((-1),[1,5]),
    ((-99749/500000),[])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage155Areas.bound114 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((716371/1000000),[]),
    ((-1),[1,13]),
    ((-1),[5,12]),
    ((1),[1,5])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage155Areas.bound115 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7]),
    ((-93/1000),[])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage155Areas.bound118 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((34045364227/100000000000),[]),
    ((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage155Areas.bound119 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-93/1000),[])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage155Areas.bound120 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9]),
    ((-54861/125000),[])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage155Areas.bound122 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((83030548727/100000000000),[]),
    ((-1),[8,11]),
    ((1),[1,11]),
    ((1),[9,10]),
    ((-1),[1,9])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage155Areas.bound123 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9]),
    ((-86977/250000),[])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage155Areas.bound124 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((42369/62500),[]),
    ((-1),[8,13]),
    ((1),[1,13]),
    ((1),[9,12]),
    ((-1),[1,9])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage155Areas.bound125 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-93/1000),[])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage155Areas.bound126 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((162787/200000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage155Areas.bound128 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3]),
    ((-191397/1000000),[])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage155Areas.bound130 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((828668475899/1000000000000),[]),
    ((-1),[5]),
    ((1),[2,5]),
    ((-1),[2,3])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage155Areas.bound131 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((34439/100000),[]),
    ((-1),[7]),
    ((1),[2,7]),
    ((1),[3,6]),
    ((-1),[2,3])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage155Areas.bound133 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage155Areas.bound134 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-15373/125000),[])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage155Areas.bound136 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor103,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor104 : Polynomial := [((108370306811/250000000000),[]),
    ((-1),[11]),
    ((1),[2,11]),
    ((1),[3,10]),
    ((-1),[2,3])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage155Areas.bound137 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((311770112679/500000000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage155Areas.bound141 S ht (earlier155 hg)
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
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage155Areas.bound142 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((38751/125000),[]),
    ((-1),[4,7]),
    ((1),[2,7]),
    ((1),[6]),
    ((-1),[2])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage155Areas.bound143 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((-1),[4,9]),
    ((1),[2,9]),
    ((1),[8]),
    ((-1),[2]),
    ((-64933/500000),[])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage155Areas.bound144 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-370171/1000000),[])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage155Areas.bound146 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor109,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor110 : Polynomial := [((223241/250000),[]),
    ((1),[4,11]),
    ((-1),[2,11]),
    ((-1),[10]),
    ((1),[2])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage155Areas.bound147 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage155Areas.bound150 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor111,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor112 : Polynomial := [((1),[2,9]),
    ((1),[5,8]),
    ((-1),[2,5]),
    ((-138941/1000000),[])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage155Areas.bound152 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-412043/1000000),[])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage155Areas.bound154 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor113,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor114 : Polynomial := [((999472675957/1000000000000),[]),
    ((-1),[2,11]),
    ((-1),[5,10]),
    ((1),[2,5])]
theorem factor114_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage155Areas.bound155 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((561769/1000000),[]),
    ((-1),[2,13]),
    ((-1),[5,12]),
    ((1),[2,5])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage155Areas.bound157 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((-1),[6,9]),
    ((1),[2,9]),
    ((1),[7,8]),
    ((-1),[2,7]),
    ((-98411/1000000),[])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage155Areas.bound158 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-38579/250000),[])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage155Areas.bound160 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((207111/500000),[]),
    ((1),[6,11]),
    ((-1),[2,11]),
    ((-1),[7,10]),
    ((1),[2,7])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage155Areas.bound161 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9]),
    ((-132701/1000000),[])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage155Areas.bound164 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9]),
    ((-27509/250000),[])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage155Areas.bound166 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-149741/1000000),[])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage155Areas.bound168 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((94289/250000),[]),
    ((-1),[10,13]),
    ((1),[2,13]),
    ((1),[11,12]),
    ((-1),[2,11])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage155Areas.bound169 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor122,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor123 : Polynomial := [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((907/1000),[])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage155Areas.bound170 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((-409361/1000000),[]),
    ((-1),[4,7]),
    ((1),[3,4]),
    ((1),[7]),
    ((1),[6]),
    ((-1),[3,6])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage155Areas.bound173 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((810539/1000000),[]),
    ((1),[3,8])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage155Areas.bound174 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor126.eval phys := by
  have he := Stage155Areas.bound176 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor126,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor127 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor127.eval phys := by
  have he := Stage155Areas.bound178 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor127,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor128 : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6]),
    ((-82303/500000),[])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor128.eval phys := by
  have he := Stage155Areas.bound180 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor128,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor129 : Polynomial := [((159657/250000),[]),
    ((1),[7]),
    ((1),[5,6]),
    ((-1),[5]),
    ((-1),[3,6])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor129.eval phys := by
  have he := Stage155Areas.bound181 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor129,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor130 : Polynomial := [((-1),[9]),
    ((-1),[5,8]),
    ((1),[5]),
    ((1),[3,8]),
    ((-103643/500000),[])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor130.eval phys := by
  have he := Stage155Areas.bound182 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor130,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor131 : Polynomial := [((632612246017/1000000000000),[]),
    ((1),[9]),
    ((1),[5,8]),
    ((-1),[5]),
    ((-1),[3,8])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor131.eval phys := by
  have he := Stage155Areas.bound183 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor131,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor132 : Polynomial := [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10]),
    ((-279/1000),[])]
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor132.eval phys := by
  have he := Stage155Areas.bound184 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor132,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor133 : Polynomial := [((569777/1000000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor133.eval phys := by
  have he := Stage155Areas.bound185 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor133,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor134 : Polynomial := [((1),[13]),
    ((1),[5,12]),
    ((-1),[5]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor134.eval phys := by
  have he := Stage155Areas.bound186 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor134,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor135 : Polynomial := [((1),[6,9]),
    ((-1),[3,6]),
    ((-1),[9]),
    ((-1),[7,8]),
    ((1),[7]),
    ((1),[3,8]),
    ((-35299/250000),[])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor135.eval phys := by
  have he := Stage155Areas.bound188 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor135,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor136 : Polynomial := [((314379/1000000),[]),
    ((-1),[6,9]),
    ((1),[3,6]),
    ((1),[9]),
    ((1),[7,8]),
    ((-1),[7]),
    ((-1),[3,8])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor136.eval phys := by
  have he := Stage155Areas.bound189 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor136,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor137 : Polynomial := [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10]),
    ((-11387/62500),[])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor137.eval phys := by
  have he := Stage155Areas.bound190 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor137,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor138 : Polynomial := [((-1),[6,13]),
    ((1),[3,6]),
    ((1),[13]),
    ((1),[7,12]),
    ((-1),[7]),
    ((-1),[3,12]),
    ((-135879/1000000),[])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor138.eval phys := by
  have he := Stage155Areas.bound192 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor138,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor139 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor139.eval phys := by
  have he := Stage155Areas.bound194 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor139,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor140 : Polynomial := [((-1),[8,13]),
    ((1),[3,8]),
    ((1),[13]),
    ((1),[9,12]),
    ((-1),[9]),
    ((-1),[3,12]),
    ((-71457/500000),[])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor140.eval phys := by
  have he := Stage155Areas.bound196 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor140,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor141 : Polynomial := [((366200436547/1000000000000),[]),
    ((1),[8,13]),
    ((-1),[3,8]),
    ((-1),[13]),
    ((-1),[9,12]),
    ((1),[9]),
    ((1),[3,12])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor141.eval phys := by
  have he := Stage155Areas.bound197 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor141,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor142 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor142.eval phys := by
  have he := Stage155Areas.bound198 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor142,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor143 : Polynomial := [((-1),[4,9]),
    ((-1),[5,8]),
    ((1),[4,5]),
    ((1),[8]),
    ((-93113/1000000),[])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor143.eval phys := by
  have he := Stage155Areas.bound202 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor143,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor144 : Polynomial := [((123279620757/200000000000),[]),
    ((1),[4,9]),
    ((1),[5,8]),
    ((-1),[4,5]),
    ((-1),[8])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor144.eval phys := by
  have he := Stage155Areas.bound203 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor144,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor145 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor145.eval phys := by
  have he := Stage155Areas.bound204 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor145,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor146 : Polynomial := [((82921874739/250000000000),[]),
    ((1),[4,11]),
    ((1),[5,10]),
    ((-1),[4,5]),
    ((-1),[10])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor146.eval phys := by
  have he := Stage155Areas.bound205 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor146,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor147 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-23253/250000),[])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor147.eval phys := by
  have he := Stage155Areas.bound206 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor147,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor148 : Polynomial := [((282168879433/1000000000000),[]),
    ((1),[4,13]),
    ((1),[5,12]),
    ((-1),[4,5]),
    ((-1),[12])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor148.eval phys := by
  have he := Stage155Areas.bound207 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor148,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor149 : Polynomial := [((1),[6,9]),
    ((-1),[6]),
    ((-1),[4,9]),
    ((-1),[7,8]),
    ((1),[4,7]),
    ((1),[8]),
    ((-142821/1000000),[])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor149.eval phys := by
  have he := Stage155Areas.bound208 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor149,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor150 : Polynomial := [((398737/1000000),[]),
    ((-1),[6,9]),
    ((1),[6]),
    ((1),[4,9]),
    ((1),[7,8]),
    ((-1),[4,7]),
    ((-1),[8])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor150.eval phys := by
  have he := Stage155Areas.bound209 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor150,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor151 : Polynomial := [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10]),
    ((-11753/40000),[])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor151.eval phys := by
  have he := Stage155Areas.bound210 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor151,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor152 : Polynomial := [((86956611079/125000000000),[]),
    ((-1),[6,11]),
    ((1),[6]),
    ((1),[4,11]),
    ((1),[7,10]),
    ((-1),[4,7]),
    ((-1),[10])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor152.eval phys := by
  have he := Stage155Areas.bound211 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor152,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor153 : Polynomial := [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10]),
    ((-4853/12500),[])]
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor153.eval phys := by
  have he := Stage155Areas.bound214 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor153,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor154 : Polynomial := [((97337317579/125000000000),[]),
    ((-1),[8,11]),
    ((1),[8]),
    ((1),[4,11]),
    ((1),[9,10]),
    ((-1),[4,9]),
    ((-1),[10])]
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor154.eval phys := by
  have he := Stage155Areas.bound215 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor154,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor155 : Polynomial := [((1),[8,13]),
    ((-1),[8]),
    ((-1),[4,13]),
    ((-1),[9,12]),
    ((1),[4,9]),
    ((1),[12]),
    ((-32019/250000),[])]
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor155.eval phys := by
  have he := Stage155Areas.bound216 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor155,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor156 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor156.eval phys := by
  have he := Stage155Areas.bound218 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor156,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor157 : Polynomial := [((1),[6,9]),
    ((-1),[5,6]),
    ((-1),[7,8]),
    ((1),[5,8]),
    ((-136759/1000000),[])]
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor157.eval phys := by
  have he := Stage155Areas.bound220 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor157,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor158 : Polynomial := [((78387/200000),[]),
    ((-1),[6,9]),
    ((1),[5,6]),
    ((1),[7,8]),
    ((-1),[5,8])]
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor158.eval phys := by
  have he := Stage155Areas.bound221 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor158,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor159 : Polynomial := [((1),[6,11]),
    ((-1),[5,6]),
    ((-1),[7,10]),
    ((1),[5,10]),
    ((-336651/1000000),[])]
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor159.eval phys := by
  have he := Stage155Areas.bound222 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor159,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor160 : Polynomial := [((465707/1000000),[]),
    ((-1),[6,13]),
    ((1),[5,6]),
    ((1),[7,12]),
    ((-1),[5,12])]
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor160.eval phys := by
  have he := Stage155Areas.bound225 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor160,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor161 : Polynomial := [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10]),
    ((-109251/250000),[])]
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor161.eval phys := by
  have he := Stage155Areas.bound226 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor161,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor162 : Polynomial := [((436019/500000),[]),
    ((-1),[8,11]),
    ((1),[5,8]),
    ((1),[9,10]),
    ((-1),[5,10])]
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor162.eval phys := by
  have he := Stage155Areas.bound227 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor162,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor163 : Polynomial := [((1),[8,13]),
    ((-1),[5,8]),
    ((-1),[9,12]),
    ((1),[5,12]),
    ((-4421/25000),[])]
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor163.eval phys := by
  have he := Stage155Areas.bound228 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor163,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor164 : Polynomial := [((467793/1000000),[]),
    ((-1),[8,13]),
    ((1),[5,8]),
    ((1),[9,12]),
    ((-1),[5,12])]
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor164.eval phys := by
  have he := Stage155Areas.bound229 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor164,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor165 : Polynomial := [((342707758111/1000000000000),[]),
    ((1),[10,13]),
    ((-1),[5,10]),
    ((-1),[11,12]),
    ((1),[5,12])]
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor165.eval phys := by
  have he := Stage155Areas.bound231 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor165,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor166 : Polynomial := [((1),[8,11]),
    ((-1),[7,8]),
    ((-1),[6,11]),
    ((-1),[9,10]),
    ((1),[6,9]),
    ((1),[7,10]),
    ((-31611/125000),[])]
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor166.eval phys := by
  have he := Stage155Areas.bound232 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor166,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor167 : Polynomial := [((440141/1000000),[]),
    ((-1),[8,11]),
    ((1),[7,8]),
    ((1),[6,11]),
    ((1),[9,10]),
    ((-1),[6,9]),
    ((-1),[7,10])]
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor167.eval phys := by
  have he := Stage155Areas.bound233 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor167,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor168 : Polynomial := [((67027/250000),[]),
    ((-1),[8,13]),
    ((1),[7,8]),
    ((1),[6,13]),
    ((1),[9,12]),
    ((-1),[6,9]),
    ((-1),[7,12])]
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor168.eval phys := by
  have he := Stage155Areas.bound235 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor168,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor169 : Polynomial := [((1),[10,13]),
    ((-1),[7,10]),
    ((-1),[6,13]),
    ((-1),[11,12]),
    ((1),[6,11]),
    ((1),[7,12]),
    ((-93/1000),[])]
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor169.eval phys := by
  have he := Stage155Areas.bound236 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor169,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor170 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-41791/250000),[])]
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor170.eval phys := by
  have he := Stage155Areas.bound238 S ht (earlier155 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor170,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor171 : Polynomial := [((1),[0]),
    ((-63981/500000),[])]
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor171.eval phys := by
  have he : (((63981/500000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor171,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor172 : Polynomial := [((267919/500000),[]),
    ((-1),[0])]
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor172.eval phys := by
  have he : phys 0 ≤ (((267919/500000) : ℚ) : ℝ) := (hf 0).2
  norm_num [factor172,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor173 : Polynomial := [((1),[1]),
    ((-26759/250000),[])]
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor173.eval phys := by
  have he : (((26759/250000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor173,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor174 : Polynomial := [((349/1000),[]),
    ((-1),[1])]
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor174.eval phys := by
  have he : phys 1 ≤ (((349/1000) : ℚ) : ℝ) := (hf 1).2
  norm_num [factor174,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor175 : Polynomial := [((1),[2]),
    ((-543729/1000000),[])]
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor175.eval phys := by
  have he : (((543729/1000000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor175,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor176 : Polynomial := [((833809/1000000),[]),
    ((-1),[2])]
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor176.eval phys := by
  have he : phys 2 ≤ (((833809/1000000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor176,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor177 : Polynomial := [((1),[3]),
    ((-430223/1000000),[])]
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor177.eval phys := by
  have he : (((430223/1000000) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor177,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor178 : Polynomial := [((343779/500000),[]),
    ((-1),[3])]
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor178.eval phys := by
  have he : phys 3 ≤ (((343779/500000) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor178,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor179 : Polynomial := [((1),[4]),
    ((-26759/250000),[])]
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor179.eval phys := by
  have he : (((26759/250000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor179,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor180 : Polynomial := [((1),[5]),
    ((-650033/1000000),[])]
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor180.eval phys := by
  have he : (((650033/1000000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor180,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor181 : Polynomial := [((996827/1000000),[]),
    ((-1),[5])]
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor181.eval phys := by
  have he : phys 5 ≤ (((996827/1000000) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor181,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor182 : Polynomial := [((1),[6]),
    ((-308233/1000000),[])]
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor182.eval phys := by
  have he : (((308233/1000000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor182,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor183 : Polynomial := [((555687/1000000),[]),
    ((-1),[6])]
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor183.eval phys := by
  have he : phys 6 ≤ (((555687/1000000) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor183,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor184 : Polynomial := [((1),[7]),
    ((-110481/500000),[])]
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor184.eval phys := by
  have he : (((110481/500000) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor184,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor185 : Polynomial := [((45487/100000),[]),
    ((-1),[7])]
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor185.eval phys := by
  have he : phys 7 ≤ (((45487/100000) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor185,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor186 : Polynomial := [((1),[8]),
    ((-763907/1000000),[])]
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor186.eval phys := by
  have he : (((763907/1000000) : ℚ) : ℝ) ≤ phys 8 := (hf 8).1
  norm_num [factor186,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor187 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor187.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor187,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor188 : Polynomial := [((1),[9]),
    ((-63981/500000),[])]
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor188.eval phys := by
  have he : (((63981/500000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor188,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor189 : Polynomial := [((1),[10]),
    ((-596701/1000000),[])]
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor189.eval phys := by
  have he : (((596701/1000000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor189,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor190 : Polynomial := [((1),[]),
    ((-1),[10])]
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor190.eval phys := by
  have he : phys 10 ≤ (((1) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor190,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor191 : Polynomial := [((1),[11]),
    ((-205203/250000),[])]
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor191.eval phys := by
  have he : (((205203/250000) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor191,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor192 : Polynomial := [((1),[]),
    ((-1),[11])]
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor192.eval phys := by
  have he : phys 11 ≤ (((1) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor192,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor193 : Polynomial := [((1),[12]),
    ((-216739/500000),[])]
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor193.eval phys := by
  have he : (((216739/500000) : ℚ) : ℝ) ≤ phys 12 := (hf 12).1
  norm_num [factor193,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor194 : Polynomial := [((808307/1000000),[]),
    ((-1),[12])]
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor194.eval phys := by
  have he : phys 12 ≤ (((808307/1000000) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor194,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor195 : Polynomial := [((1),[13]),
    ((-164171/250000),[])]
theorem factor195_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor195.eval phys := by
  have he : (((164171/250000) : ℚ) : ℝ) ≤ phys 13 := (hf 13).1
  norm_num [factor195,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor196 : Polynomial := [((895853/1000000),[]),
    ((-1),[13])]
theorem factor196_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor196.eval phys := by
  have he : phys 13 ≤ (((895853/1000000) : ℚ) : ℝ) := (hf 13).2
  norm_num [factor196,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor197 : Polynomial := Stage155Coordinates.factor0
theorem factor197_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor197.eval phys := by
  exact Stage155Coordinates.factor0_nonneg S ht hi hs

def factor198 : Polynomial := Stage155Coordinates.factor1
theorem factor198_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor198.eval phys := by
  exact Stage155Coordinates.factor1_nonneg S ht hi hs

def factor199 : Polynomial := Stage155Coordinates.factor2
theorem factor199_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor199.eval phys := by
  exact Stage155Coordinates.factor2_nonneg S ht hi hs

def factor200 : Polynomial := Stage155Coordinates.factor3
theorem factor200_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor200.eval phys := by
  exact Stage155Coordinates.factor3_nonneg S ht hi hs

def factor201 : Polynomial := Stage155Coordinates.factor4
theorem factor201_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor201.eval phys := by
  exact Stage155Coordinates.factor4_nonneg S ht hi hs

def factor202 : Polynomial := Stage155Coordinates.factor5
theorem factor202_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor202.eval phys := by
  exact Stage155Coordinates.factor5_nonneg S ht hi hs

def factor203 : Polynomial := Stage155Coordinates.factor6
theorem factor203_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor203.eval phys := by
  exact Stage155Coordinates.factor6_nonneg S ht hi hs

def factor204 : Polynomial := Stage155Coordinates.factor7
theorem factor204_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor204.eval phys := by
  exact Stage155Coordinates.factor7_nonneg S ht hi hs

def factor205 : Polynomial := Stage155Coordinates.factor8
theorem factor205_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor205.eval phys := by
  exact Stage155Coordinates.factor8_nonneg S ht hi hs

def factor206 : Polynomial := Stage155Coordinates.factor9
theorem factor206_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor206.eval phys := by
  exact Stage155Coordinates.factor9_nonneg S ht hi hs

def factor207 : Polynomial := Stage155Coordinates.factor10
theorem factor207_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor207.eval phys := by
  exact Stage155Coordinates.factor10_nonneg S ht hi hs

def factor208 : Polynomial := Stage155Coordinates.factor11
theorem factor208_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor208.eval phys := by
  exact Stage155Coordinates.factor11_nonneg S ht hi hs

def factor209 : Polynomial := Stage155Coordinates.factor12
theorem factor209_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor209.eval phys := by
  exact Stage155Coordinates.factor12_nonneg S ht hi hs

def factor210 : Polynomial := Stage155Coordinates.factor13
theorem factor210_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor210.eval phys := by
  exact Stage155Coordinates.factor13_nonneg S ht hi hs

def factor211 : Polynomial := Stage155Coordinates.factor14
theorem factor211_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor211.eval phys := by
  exact Stage155Coordinates.factor14_nonneg S ht hi hs

def factor212 : Polynomial := Stage155Coordinates.factor15
theorem factor212_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor212.eval phys := by
  exact Stage155Coordinates.factor15_nonneg S ht hi hs

def factor213 : Polynomial := Stage155Coordinates.factor16
theorem factor213_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor213.eval phys := by
  exact Stage155Coordinates.factor16_nonneg S ht hi hs

def factor214 : Polynomial := Stage155Coordinates.factor17
theorem factor214_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor214.eval phys := by
  exact Stage155Coordinates.factor17_nonneg S ht hi hs

def factor215 : Polynomial := Stage155Coordinates.factor18
theorem factor215_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor215.eval phys := by
  exact Stage155Coordinates.factor18_nonneg S ht hi hs

def factor216 : Polynomial := Stage155Coordinates.factor19
theorem factor216_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor216.eval phys := by
  exact Stage155Coordinates.factor19_nonneg S ht hi hs

def factor217 : Polynomial := Stage155Coordinates.factor20
theorem factor217_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor217.eval phys := by
  exact Stage155Coordinates.factor20_nonneg S ht hi hs

def factor218 : Polynomial := Stage155Coordinates.factor21
theorem factor218_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor218.eval phys := by
  exact Stage155Coordinates.factor21_nonneg S ht hi hs

def factor219 : Polynomial := Stage155Coordinates.factor22
theorem factor219_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor219.eval phys := by
  exact Stage155Coordinates.factor22_nonneg S ht hi hs

def factor220 : Polynomial := Stage155Coordinates.factor23
theorem factor220_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor220.eval phys := by
  exact Stage155Coordinates.factor23_nonneg S ht hi hs

def factor221 : Polynomial := Stage155Coordinates.factor24
theorem factor221_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor221.eval phys := by
  exact Stage155Coordinates.factor24_nonneg S ht hi hs

def factor222 : Polynomial := Stage155Coordinates.factor25
theorem factor222_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor222.eval phys := by
  exact Stage155Coordinates.factor25_nonneg S ht hi hs

def factor223 : Polynomial := Stage155Coordinates.factor26
theorem factor223_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor223.eval phys := by
  exact Stage155Coordinates.factor26_nonneg S ht hi hs

def factor224 : Polynomial := Stage155Coordinates.factor27
theorem factor224_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor224.eval phys := by
  exact Stage155Coordinates.factor27_nonneg S ht hi hs

def factor225 : Polynomial := Stage155Coordinates.factor28
theorem factor225_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor225.eval phys := by
  exact Stage155Coordinates.factor28_nonneg S ht hi hs

def factor226 : Polynomial := Stage155Coordinates.factor29
theorem factor226_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor226.eval phys := by
  exact Stage155Coordinates.factor29_nonneg S ht hi hs

def factor227 : Polynomial := Stage155Coordinates.factor30
theorem factor227_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor227.eval phys := by
  exact Stage155Coordinates.factor30_nonneg S ht hi hs

def factor228 : Polynomial := Stage155Coordinates.factor31
theorem factor228_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor228.eval phys := by
  exact Stage155Coordinates.factor31_nonneg S ht hi hs

def factor229 : Polynomial := Stage155Coordinates.factor32
theorem factor229_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor229.eval phys := by
  exact Stage155Coordinates.factor32_nonneg S ht hi hs

def factor230 : Polynomial := Stage155Coordinates.factor33
theorem factor230_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor230.eval phys := by
  exact Stage155Coordinates.factor33_nonneg S ht hi hs

def factor231 : Polynomial := Stage155Coordinates.factor34
theorem factor231_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor231.eval phys := by
  exact Stage155Coordinates.factor34_nonneg S ht hi hs

def factor232 : Polynomial := Stage155Coordinates.factor35
theorem factor232_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor232.eval phys := by
  exact Stage155Coordinates.factor35_nonneg S ht hi hs

def factor233 : Polynomial := Stage155Coordinates.factor36
theorem factor233_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor233.eval phys := by
  exact Stage155Coordinates.factor36_nonneg S ht hi hs

def factor234 : Polynomial := Stage155Coordinates.factor37
theorem factor234_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor234.eval phys := by
  exact Stage155Coordinates.factor37_nonneg S ht hi hs

def factor235 : Polynomial := Stage155Coordinates.factor38
theorem factor235_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor235.eval phys := by
  exact Stage155Coordinates.factor38_nonneg S ht hi hs

def factor236 : Polynomial := Stage155Coordinates.factor39
theorem factor236_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor236.eval phys := by
  exact Stage155Coordinates.factor39_nonneg S ht hi hs

def factor237 : Polynomial := Stage155Coordinates.factor40
theorem factor237_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor237.eval phys := by
  exact Stage155Coordinates.factor40_nonneg S ht hi hs

def factor238 : Polynomial := Stage155Coordinates.factor41
theorem factor238_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor238.eval phys := by
  exact Stage155Coordinates.factor41_nonneg S ht hi hs

def factor239 : Polynomial := Stage155Coordinates.factor42
theorem factor239_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor239.eval phys := by
  exact Stage155Coordinates.factor42_nonneg S ht hi hs

def factor240 : Polynomial := Stage155Coordinates.factor43
theorem factor240_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor240.eval phys := by
  exact Stage155Coordinates.factor43_nonneg S ht hi hs

def factor241 : Polynomial := Stage155Coordinates.factor44
theorem factor241_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor241.eval phys := by
  exact Stage155Coordinates.factor44_nonneg S ht hi hs

def factor242 : Polynomial := Stage155Coordinates.factor45
theorem factor242_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor242.eval phys := by
  exact Stage155Coordinates.factor45_nonneg S ht hi hs

def factor243 : Polynomial := Stage155Coordinates.factor46
theorem factor243_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor243.eval phys := by
  exact Stage155Coordinates.factor46_nonneg S ht hi hs

def factor244 : Polynomial := Stage155Coordinates.factor47
theorem factor244_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor244.eval phys := by
  exact Stage155Coordinates.factor47_nonneg S ht hi hs

def factor245 : Polynomial := Stage155Coordinates.factor48
theorem factor245_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor245.eval phys := by
  exact Stage155Coordinates.factor48_nonneg S ht hi hs

def factor246 : Polynomial := Stage155Coordinates.factor49
theorem factor246_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor246.eval phys := by
  exact Stage155Coordinates.factor49_nonneg S ht hi hs

def factor247 : Polynomial := Stage155Coordinates.factor50
theorem factor247_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor247.eval phys := by
  exact Stage155Coordinates.factor50_nonneg S ht hi hs

def factor248 : Polynomial := Stage155Coordinates.factor51
theorem factor248_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor248.eval phys := by
  exact Stage155Coordinates.factor51_nonneg S ht hi hs

def factor249 : Polynomial := Stage155Coordinates.factor52
theorem factor249_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given)
    (hi : Box.Holds Stage155Coordinates.initial phys) (hf : Box.Holds Stage155Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor249.eval phys := by
  exact Stage155Coordinates.factor52_nonneg S ht hi hs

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
    factor242,
    factor243,
    factor244,
    factor245,
    factor246,
    factor247,
    factor248,
    factor249]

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
    .physical 242,
    .physical 243,
    .physical 244,
    .physical 245,
    .physical 246,
    .physical 247,
    .physical 248,
    .physical 249], [(1958900,[0,106]),
    (414000,[0,183]),
    (18694200,[0,190]),
    (1974000,[1,116]),
    (1164800,[1,139]),
    (259300,[1,140]),
    (1822400,[2,63]),
    (1614300,[2,106]),
    (1842100,[2,127]),
    (177300,[2,134]),
    (960200,[3,115]),
    (3215400,[3,176]),
    (2624800,[3,208]),
    (316800,[4,167]),
    (2686700,[5,151]),
    (478900,[5,214]),
    (130600,[6,103]),
    (14432900,[6,187]),
    (296700,[7,190]),
    (3900,[8,145]),
    (26862200,[9,111]),
    (1030000,[9,116]),
    (114983200,[9,134]),
    (81300,[9,157]),
    (113015300,[9,195]),
    (747200,[9,217]),
    (155900,[10,115]),
    (916300,[10,168]),
    (1123500,[10,187]),
    (115090800,[11,133]),
    (357200,[12,126]),
    (6700,[12,145]),
    (1648500,[12,176]),
    (9500,[12,181]),
    (5169300,[13,90]),
    (25857100,[13,167]),
    (8248200,[14,119]),
    (1085800,[14,176]),
    (2615900,[14,208]),
    (3330300,[15,90]),
    (208500,[15,97]),
    (262500,[15,139]),
    (289700,[15,168]),
    (300500,[15,169]),
    (78700,[16,111]),
    (701100,[16,217]),
    (12793400,[17,90]),
    (907500,[17,92]),
    (5176000,[17,116]),
    (1186500,[17,156]),
    (273795200,[17,167]),
    (833300,[17,169]),
    (6138800,[18,106]),
    (17247200,[18,190]),
    (4046200,[18,208]),
    (25746200,[19,86]),
    (22998400,[20,90]),
    (5017500,[21,145]),
    (94600,[22,127]),
    (1332400,[22,140]),
    (1388800,[23,131]),
    (22705300,[23,136]),
    (101300,[23,137]),
    (86500,[23,162]),
    (1091900,[23,164]),
    (335500,[23,176]),
    (13406200,[23,188]),
    (63000,[24,116]),
    (789500,[25,137]),
    (2929700,[26,90]),
    (1633600,[26,97]),
    (1118300,[26,218]),
    (1916300,[27,102]),
    (90100,[27,111]),
    (150222300,[28,49]),
    (324798200,[28,56]),
    (10872700,[28,81]),
    (118939400,[28,102]),
    (2686700,[28,106]),
    (154962900,[28,111]),
    (82888800,[28,127]),
    (22522300,[28,139]),
    (51856300,[28,145]),
    (49693100,[28,190]),
    (3504300,[28,218]),
    (916300,[29,94]),
    (2283100,[29,110]),
    (2101600,[29,114]),
    (726100,[29,122]),
    (467700,[29,133]),
    (281500,[29,134]),
    (3900,[29,148]),
    (459800,[29,162]),
    (278500,[29,163]),
    (89200,[29,165]),
    (530200,[30,97]),
    (4156500,[30,208]),
    (800700,[31,103]),
    (24285000,[32,116]),
    (1541400,[32,208]),
    (850400,[33,125]),
    (4301100,[33,150]),
    (158600,[34,125]),
    (606000,[35,116]),
    (1091900,[35,121]),
    (742200,[36,63]),
    (2225900,[36,139]),
    (865000,[36,218]),
    (1281400,[37,63]),
    (500500,[37,139]),
    (3751300,[37,192]),
    (259300,[38,169]),
    (576000,[39,213]),
    (10800,[40,139]),
    (18500,[40,140]),
    (2621400,[40,176]),
    (2294400,[40,187]),
    (2503500,[40,192]),
    (539600,[40,218]),
    (2023600,[41,63]),
    (4848800,[41,111]),
    (1685300,[42,139]),
    (122900,[43,156]),
    (24708600,[44,90]),
    (1224600,[44,169]),
    (27191700,[44,176]),
    (2565400,[45,106]),
    (101300,[46,90]),
    (789500,[46,92]),
    (1360800,[46,214]),
    (510300,[47,127]),
    (112100,[47,139]),
    (6700,[47,145]),
    (1336500,[48,139]),
    (145100,[48,190]),
    (100800,[49,68]),
    (18890700,[49,81]),
    (386100,[49,82]),
    (1096500,[49,86]),
    (23596100,[49,104]),
    (5017500,[49,105]),
    (23871100,[49,109]),
    (285216900,[49,113]),
    (20207900,[49,189]),
    (46392300,[49,199]),
    (150222300,[49,200]),
    (150294100,[49,201]),
    (25655700,[49,202]),
    (6467500,[49,203]),
    (10800,[49,212]),
    (282379700,[50,112]),
    (789500,[50,120]),
    (10800,[50,127]),
    (441950900,[50,134]),
    (112100,[50,162]),
    (19911200,[51,187]),
    (441775400,[52,133]),
    (1705800,[52,162]),
    (282766600,[53,111]),
    (694300,[53,127]),
    (14710900,[54,59]),
    (101300,[54,64]),
    (789500,[54,65]),
    (1196400,[54,83]),
    (2015100,[54,98]),
    (2565400,[54,107]),
    (112100,[54,109]),
    (415800,[54,160]),
    (6890600,[54,176]),
    (19911200,[54,182]),
    (61500,[54,214]),
    (695600,[55,126]),
    (500500,[55,137]),
    (116930300,[56,68]),
    (186900,[56,72]),
    (916300,[56,84]),
    (262600,[56,85]),
    (773400,[56,99]),
    (605200,[56,105]),
    (10800,[56,113]),
    (440953100,[56,128]),
    (314300,[56,144]),
    (270100,[56,149]),
    (105400,[56,153]),
    (734600,[56,157]),
    (21400,[56,161]),
    (3464600,[56,199]),
    (324798200,[56,200]),
    (324807700,[56,201]),
    (1842100,[56,202]),
    (119100,[56,203]),
    (912800,[56,211]),
    (110000,[56,216]),
    (726100,[57,63]),
    (13200,[58,102]),
    (1934000,[58,116]),
    (3015100,[59,127]),
    (63400,[60,169]),
    (11749700,[61,188]),
    (391800,[61,208]),
    (259300,[62,170]),
    (4256300,[63,64]),
    (1060700,[63,66]),
    (691500,[63,77]),
    (275000,[63,99]),
    (4494800,[63,105]),
    (2835800,[63,110]),
    (794500,[63,124]),
    (63400,[63,142]),
    (5228000,[63,146]),
    (86900,[63,152]),
    (3785000,[63,199]),
    (4482600,[63,200]),
    (12332800,[63,201]),
    (2288300,[63,202]),
    (111300,[63,203]),
    (11330000,[63,211]),
    (85000,[64,116]),
    (25600,[64,162]),
    (189700,[64,192]),
    (63000,[65,116]),
    (2619800,[67,134]),
    (17720,[67,224]),
    (121800,[68,139]),
    (958300,[69,82]),
    (500700,[69,195]),
    (1231300,[70,76]),
    (386100,[70,86]),
    (1684200,[70,109]),
    (787500,[70,113]),
    (63400,[70,121]),
    (1451500,[70,143]),
    (63400,[70,170]),
    (2330000,[70,175]),
    (128100,[70,186]),
    (783100,[70,189]),
    (4000,[70,207]),
    (49700,[70,209]),
    (121800,[71,139]),
    (13200,[71,218]),
    (5418200,[73,108]),
    (1306000,[73,116]),
    (149574300,[73,147]),
    (1315400,[73,149]),
    (10600,[73,212]),
    (8400,[73,221]),
    (63400,[74,108]),
    (477000,[74,145]),
    (169900,[75,214]),
    (572200,[76,97]),
    (8432000,[76,116]),
    (5745200,[78,111]),
    (2883100,[79,213]),
    (1239500,[80,102]),
    (150558500,[81,134]),
    (4737800,[81,181]),
    (3175680,[81,224]),
    (110500,[83,218]),
    (1231300,[85,90]),
    (63400,[85,127]),
    (322700,[85,169]),
    (386100,[86,92]),
    (805700,[86,102]),
    (19309000,[86,116]),
    (152191800,[86,127]),
    (418800,[86,213]),
    (211300,[86,218]),
    (383600,[87,106]),
    (628700,[87,208]),
    (1643400,[87,221]),
    (1198600,[88,213]),
    (530200,[89,137]),
    (372800,[90,105]),
    (4305800,[90,108]),
    (3708500,[90,202]),
    (3584300,[90,205]),
    (385900,[90,215]),
    (10800,[91,145]),
    (10800,[92,113]),
    (252200,[92,132]),
    (1739000,[92,201]),
    (22374200,[93,111]),
    (10800,[93,145]),
    (854200,[95,145]),
    (111300,[96,214]),
    (18383900,[97,100]),
    (132035400,[97,123]),
    (126800,[97,131]),
    (126800,[97,161]),
    (2196600,[97,199]),
    (227594900,[97,200]),
    (113362100,[97,201]),
    (19280600,[97,211]),
    (14458400,[98,188]),
    (32514000,[98,192]),
    (1409600,[100,102]),
    (6700,[100,145]),
    (8544000,[101,176]),
    (8775700,[102,109]),
    (2236700,[102,126]),
    (176800,[102,151]),
    (1338500,[102,159]),
    (2338300,[102,189]),
    (19374200,[102,199]),
    (124743600,[102,200]),
    (121171100,[102,201]),
    (594700,[102,204]),
    (13200,[103,136]),
    (2133400,[103,157]),
    (3034800,[103,212]),
    (406800,[103,221]),
    (10800,[104,145]),
    (1934000,[105,111]),
    (259300,[106,170]),
    (1127800,[107,139]),
    (1686400,[109,111]),
    (549000,[109,140]),
    (10800,[109,169]),
    (1186500,[110,134]),
    (3179800,[111,153]),
    (114481400,[111,166]),
    (1332400,[111,189]),
    (6900,[111,197]),
    (8738100,[111,199]),
    (154891100,[111,200]),
    (154962900,[111,201]),
    (1928100,[111,202]),
    (11688700,[111,203]),
    (1934000,[111,211]),
    (294500,[111,215]),
    (604700,[111,216]),
    (1959500,[112,208]),
    (101300,[113,139]),
    (6700,[113,145]),
    (317400,[113,208]),
    (1426300,[113,214]),
    (1550000,[116,126]),
    (3498000,[116,132]),
    (1455000,[116,146]),
    (114481000,[116,159]),
    (618000,[116,172]),
    (14603000,[116,176]),
    (1389000,[116,178]),
    (2106000,[116,179]),
    (122000,[116,192]),
    (4270000,[116,198]),
    (4618000,[116,208]),
    (117000,[116,212]),
    (1069200,[117,208]),
    (114481400,[118,157]),
    (112100,[119,151]),
    (24915700,[119,178]),
    (24547800,[119,207]),
    (8619300,[119,212]),
    (258200,[119,221]),
    (94600,[121,145]),
    (505700,[121,208]),
    (2142800,[123,140]),
    (10412600,[123,183]),
    (3195800,[123,190]),
    (67900,[126,135]),
    (2814100,[126,206]),
    (2161000,[126,215]),
    (122900,[127,129]),
    (158600,[127,135]),
    (1399900,[127,161]),
    (356200,[127,189]),
    (10560400,[127,191]),
    (693000,[127,197]),
    (3448500,[127,199]),
    (85189700,[127,200]),
    (85747300,[127,201]),
    (715700,[127,216]),
    (459000,[130,213]),
    (158600,[131,169]),
    (438400,[133,168]),
    (1336500,[134,154]),
    (990200,[134,173]),
    (696800,[134,179]),
    (335200,[134,190]),
    (285400,[135,156]),
    (349300,[137,212]),
    (45600,[138,181]),
    (53600,[139,185]),
    (715700,[139,196]),
    (27097100,[139,199]),
    (20291800,[139,200]),
    (34832100,[139,201]),
    (37629000,[139,202]),
    (7345800,[139,203]),
    (2236700,[139,211]),
    (42800,[140,181]),
    (47900,[141,208]),
    (47300,[142,208]),
    (763700,[144,192]),
    (154800,[145,183]),
    (690600,[145,194]),
    (1038900,[145,195]),
    (748000,[145,197]),
    (19400000,[145,199]),
    (51853500,[145,200]),
    (51863000,[145,201]),
    (1492400,[145,202]),
    (31507600,[153,177]),
    (16618700,[153,206]),
    (63760,[154,224]),
    (763600,[155,177]),
    (63400,[155,213]),
    (481300,[156,206]),
    (2147700,[158,213]),
    (719900,[159,214]),
    (10212100,[162,178]),
    (415800,[168,198]),
    (311852300,[169,200]),
    (313636900,[169,201]),
    (130806600,[169,205]),
    (103098600,[171,190]),
    (1950100,[173,214]),
    (2690000,[174,223]),
    (2574100,[176,180]),
    (30553900,[176,188]),
    (99470700,[176,198]),
    (133454000,[176,207]),
    (963000,[176,223]),
    (462000,[177,181]),
    (11556700,[177,187]),
    (683100,[177,192]),
    (15574100,[178,208]),
    (7900,[181,206]),
    (8849900,[181,208]),
    (6179600,[182,214]),
    (447000,[184,192]),
    (4620000,[185,208]),
    (2459600,[186,208]),
    (183452100,[187,206]),
    (3855300,[187,213]),
    (1337000,[187,223]),
    (19303600,[188,211]),
    (182500,[188,221]),
    (60427800,[189,213]),
    (3611000,[189,223]),
    (9100,[190,194]),
    (10815400,[190,208]),
    (10063300,[190,212]),
    (387100,[190,221]),
    (93974000,[191,208]),
    (2658000,[192,222]),
    (2284500,[193,213]),
    (553900,[193,214]),
    (1315900,[196,214]),
    (623000,[198,214]),
    (523700,[199,218]),
    (32450800,[200,208]),
    (2849400,[201,218]),
    (8368300,[203,218]),
    (21402800,[204,208]),
    (1712000,[206,214]),
    (892900,[207,217]),
    (6009600,[208,219]),
    (13722000,[208,223]),
    (429900,[210,214]),
    (1210700,[212,215]),
    (949800,[218,220]),
    (5181600,[192,225]),
    (177226000,[192,226]),
    (15000,[188,227]),
    (455900,[192,228]),
    (12014500,[192,229]),
    (1696000,[192,230]),
    (6672100,[188,231]),
    (659500,[192,232]),
    (1999000,[192,233]),
    (6146900,[192,234]),
    (33243200,[187,235]),
    (7725100,[187,236]),
    (356100,[192,237]),
    (6583000,[176,238]),
    (5395000,[192,238]),
    (21571000,[192,239]),
    (15886400,[188,240]),
    (2075300,[187,241]),
    (3224400,[192,242]),
    (358700,[188,243]),
    (2478400,[188,244]),
    (1102200,[192,244]),
    (32000,[179,245]),
    (359000,[192,245]),
    (25342300,[188,246]),
    (5505600,[192,247]),
    (18523000,[192,248]),
    (28300,[192,249])]⟩

theorem combination_checked : combination.check factors Stage155Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context54.given) : False := by
  have hi := Stage155Coordinates.initial_holds S ht hg
  have hf := Stage155Coordinates.final_holds S ht hg
  have hs := Context54.facts_hold S ht hg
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
    factor242_nonneg S ht hg hi hf hs,
    factor243_nonneg S ht hg hi hf hs,
    factor244_nonneg S ht hg hi hf hs,
    factor245_nonneg S ht hg hi hf hs,
    factor246_nonneg S ht hg hi hf hs,
    factor247_nonneg S ht hg hi hf hs,
    factor248_nonneg S ht hg hi hf hs,
    factor249_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage155Weighted
