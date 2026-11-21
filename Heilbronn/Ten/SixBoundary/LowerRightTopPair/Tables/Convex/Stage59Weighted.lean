module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage59Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage59Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 59 of the convex catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage59Weighted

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

theorem earlier59 (hg : AllHold (SFact.Holds W) Context19.given) :
    AllHold (SFact.Holds W) Context19.given := by
  have he : Context19.given.all (Context19.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage59Areas.bound0 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((2494528247/6250000000),[]),
    ((1),[0,1]),
    ((-1),[0,2])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage59Areas.bound1 S ht (earlier59 hg)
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
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage59Areas.bound2 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor2,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor3 : Polynomial := [((18223/31250),[]),
    ((-1),[1,3]),
    ((1),[0,1]),
    ((-1),[0])]
theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage59Areas.bound3 S ht (earlier59 hg)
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
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage59Areas.bound4 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((993291361/3125000000),[]),
    ((-1),[1]),
    ((1),[0,1]),
    ((-1),[0,4])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage59Areas.bound5 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor5,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor6 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage59Areas.bound6 S ht (earlier59 hg)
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
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage59Areas.bound8 S ht (earlier59 hg)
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
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage59Areas.bound10 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10]),
    ((-93/1000),[])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage59Areas.bound12 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((3981582267/6250000000),[]),
    ((-1),[1,11]),
    ((1),[0,1]),
    ((-1),[0,10])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage59Areas.bound13 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0]),
    ((-23897/200000),[])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage59Areas.bound16 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((18223/31250),[]),
    ((-1),[2,3]),
    ((1),[0,2]),
    ((-1),[0])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage59Areas.bound17 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4]),
    ((-279/1000),[])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage59Areas.bound18 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((91705198969/125000000000),[]),
    ((-1),[2]),
    ((1),[0,2]),
    ((-1),[0,4])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage59Areas.bound19 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-154123/500000),[])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage59Areas.bound20 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((42777810527/62500000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage59Areas.bound21 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor16,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor17 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-93/1000),[])]
theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage59Areas.bound24 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor17,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor18 : Polynomial := [((345823/500000),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])]
theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage59Areas.bound30 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((-41529192881/250000000000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage59Areas.bound31 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((216031/250000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage59Areas.bound33 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage59Areas.bound34 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10]),
    ((-155657/500000),[])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage59Areas.bound38 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((73110972249/125000000000),[]),
    ((-1),[11]),
    ((1),[0]),
    ((1),[3,10]),
    ((-1),[0,10])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage59Areas.bound39 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((12043399039/15625000000),[]),
    ((-1),[13]),
    ((1),[0]),
    ((1),[3,12]),
    ((-1),[0,12])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage59Areas.bound41 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage59Areas.bound42 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((7821834417/25000000000),[]),
    ((-1),[4,5]),
    ((1),[0,4])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage59Areas.bound43 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((216031/250000),[]),
    ((1),[4,9]),
    ((-1),[0,4]),
    ((-1),[8]),
    ((1),[0,8])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage59Areas.bound47 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-96717/1000000),[])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage59Areas.bound48 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((98844542317/125000000000),[]),
    ((1),[4,11]),
    ((-1),[0,4]),
    ((-1),[10]),
    ((1),[0,10])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage59Areas.bound49 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-61123/500000),[])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage59Areas.bound52 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((102211395123/250000000000),[]),
    ((-1),[5,6]),
    ((1),[0,6])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage59Areas.bound53 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((216031/250000),[]),
    ((-1),[5,8]),
    ((1),[0,8])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage59Areas.bound55 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((1),[5,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage59Areas.bound56 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((41959485099/50000000000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage59Areas.bound57 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((166222244547/250000000000),[]),
    ((-1),[5,12]),
    ((1),[0,12])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage59Areas.bound59 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage59Areas.bound60 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-93/1000),[])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage59Areas.bound62 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-93/1000),[])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage59Areas.bound64 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((361801/500000),[]),
    ((-1),[8,11]),
    ((1),[0,8]),
    ((1),[9,10]),
    ((-1),[0,10])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage59Areas.bound67 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((172421700039/250000000000),[]),
    ((-1),[10,13]),
    ((1),[0,10]),
    ((1),[11,12]),
    ((-1),[0,12])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage59Areas.bound71 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((136889/200000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage59Areas.bound75 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((136889/200000),[]),
    ((-1),[2,5]),
    ((1),[1,5])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage59Areas.bound77 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((5383981259/12500000000),[]),
    ((-1),[2,7]),
    ((1),[1,7])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage59Areas.bound79 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage59Areas.bound80 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((1),[2,11]),
    ((-1),[1,11]),
    ((-93/1000),[])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage59Areas.bound82 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((345823/500000),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage59Areas.bound86 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((-107623/1000000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage59Areas.bound87 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-279/1000),[])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage59Areas.bound88 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-93/1000),[])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage59Areas.bound90 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3]),
    ((-93/1000),[])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage59Areas.bound94 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((303025485027/500000000000),[]),
    ((-1),[11]),
    ((1),[1,11]),
    ((1),[3,10]),
    ((-1),[1,3])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage59Areas.bound95 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((4992222491/6250000000),[]),
    ((-1),[13]),
    ((1),[1,13]),
    ((1),[3,12]),
    ((-1),[1,3])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage59Areas.bound97 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage59Areas.bound98 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((36207/100000),[]),
    ((-1),[4,5]),
    ((1),[1,5]),
    ((-1),[1])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage59Areas.bound99 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage59Areas.bound100 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((36551/100000),[]),
    ((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage59Areas.bound101 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((892377/1000000),[]),
    ((1),[4,9]),
    ((-1),[1,9]),
    ((-1),[8]),
    ((1),[1])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage59Areas.bound103 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-96717/1000000),[])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage59Areas.bound104 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((431761/500000),[]),
    ((1),[4,11]),
    ((-1),[1,11]),
    ((-1),[10]),
    ((1),[1])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage59Areas.bound105 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((330907/500000),[]),
    ((1),[4,13]),
    ((-1),[1,13]),
    ((-1),[12]),
    ((1),[1])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage59Areas.bound107 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage59Areas.bound108 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((27077295213/62500000000),[]),
    ((-1),[1,7]),
    ((-1),[5,6]),
    ((1),[1,5])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage59Areas.bound109 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-93/1000),[])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage59Areas.bound112 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((478010800397/500000000000),[]),
    ((-1),[1,11]),
    ((-1),[5,10]),
    ((1),[1,5])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage59Areas.bound113 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((1),[1,13]),
    ((1),[5,12]),
    ((-1),[1,5]),
    ((-93/1000),[])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage59Areas.bound114 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((357262210269/500000000000),[]),
    ((-1),[8,11]),
    ((1),[1,11]),
    ((1),[9,10]),
    ((-1),[1,9])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage59Areas.bound119 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((43093064427/50000000000),[]),
    ((-1),[8,13]),
    ((1),[1,13]),
    ((1),[9,12]),
    ((-1),[1,9])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage59Areas.bound121 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-93/1000),[])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage59Areas.bound122 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((9149209377/12500000000),[]),
    ((-1),[10,13]),
    ((1),[1,13]),
    ((1),[11,12]),
    ((-1),[1,11])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage59Areas.bound123 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((906481/1000000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage59Areas.bound124 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((-9021900037/31250000000),[]),
    ((1),[2]),
    ((1),[3,4]),
    ((-1),[2,3])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage59Areas.bound125 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage59Areas.bound126 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((6047328473/7812500000),[]),
    ((-1),[5]),
    ((1),[2,5]),
    ((-1),[2,3])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage59Areas.bound127 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage59Areas.bound130 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((2560541137/12500000000),[]),
    ((1),[9]),
    ((-1),[2,9]),
    ((-1),[3,8]),
    ((1),[2,3])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage59Areas.bound131 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((52728139257/125000000000),[]),
    ((-1),[11]),
    ((1),[2,11]),
    ((1),[3,10]),
    ((-1),[2,3])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage59Areas.bound133 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((1),[13]),
    ((-1),[2,13]),
    ((-1),[3,12]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage59Areas.bound134 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((1),[4,5]),
    ((-1),[2,5]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage59Areas.bound136 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((248912549289/500000000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage59Areas.bound137 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((1),[4,7]),
    ((-1),[2,7]),
    ((-1),[6]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage59Areas.bound138 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage59Areas.bound142 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage59Areas.bound144 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((330907/500000),[]),
    ((1),[4,13]),
    ((-1),[2,13]),
    ((-1),[12]),
    ((1),[2])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage59Areas.bound145 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage59Areas.bound146 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((5711081049/15625000000),[]),
    ((1),[2,7]),
    ((1),[5,6]),
    ((-1),[2,5])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage59Areas.bound147 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((1),[2,9]),
    ((1),[5,8]),
    ((-1),[2,5]),
    ((-4657/50000),[])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage59Areas.bound148 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((82999974539/125000000000),[]),
    ((-1),[2,9]),
    ((-1),[5,8]),
    ((1),[2,5])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage59Areas.bound149 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-93/1000),[])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage59Areas.bound150 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((111872689239/125000000000),[]),
    ((-1),[2,11]),
    ((-1),[5,10]),
    ((1),[2,5])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage59Areas.bound151 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((1),[2,13]),
    ((1),[5,12]),
    ((-1),[2,5]),
    ((-93/1000),[])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage59Areas.bound152 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((-1),[6,9]),
    ((1),[2,9]),
    ((1),[7,8]),
    ((-1),[2,7]),
    ((-46961/500000),[])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage59Areas.bound154 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-93/1000),[])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage59Areas.bound156 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-93/1000),[])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage59Areas.bound164 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((907/1000),[])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage59Areas.bound166 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((-2349849721/4000000000),[]),
    ((-1),[4,5]),
    ((1),[3,4]),
    ((1),[5])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage59Areas.bound167 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((-446087/1000000),[]),
    ((-1),[4,7]),
    ((1),[3,4]),
    ((1),[7]),
    ((1),[6]),
    ((-1),[3,6])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage59Areas.bound169 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1093/1000),[]),
    ((-1),[3,10])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage59Areas.bound172 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage59Areas.bound174 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6]),
    ((-93/1000),[])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage59Areas.bound176 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((574537/1000000),[]),
    ((1),[7]),
    ((1),[5,6]),
    ((-1),[5]),
    ((-1),[3,6])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage59Areas.bound177 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((-1),[9]),
    ((-1),[5,8]),
    ((1),[5]),
    ((1),[3,8]),
    ((-93/1000),[])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage59Areas.bound178 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((16475414519/31250000000),[]),
    ((1),[9]),
    ((1),[5,8]),
    ((-1),[5]),
    ((-1),[3,8])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage59Areas.bound179 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage59Areas.bound180 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor103,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor104 : Polynomial := [((3479179613/8000000000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage59Areas.bound181 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((1),[13]),
    ((1),[5,12]),
    ((-1),[5]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage59Areas.bound182 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor105,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor106 : Polynomial := [((20859107589/40000000000),[]),
    ((-1),[13]),
    ((-1),[5,12]),
    ((1),[5]),
    ((1),[3,12])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage59Areas.bound183 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10]),
    ((-62657/500000),[])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage59Areas.bound186 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage59Areas.bound190 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((139732255707/500000000000),[]),
    ((1),[8,11]),
    ((-1),[3,8]),
    ((-1),[11]),
    ((-1),[9,10]),
    ((1),[9]),
    ((1),[3,10])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage59Areas.bound191 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor109,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor110 : Polynomial := [((-1),[8,13]),
    ((1),[3,8]),
    ((1),[13]),
    ((1),[9,12]),
    ((-1),[9]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage59Areas.bound192 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage59Areas.bound194 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor111,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor112 : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6]),
    ((-93/1000),[])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage59Areas.bound196 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage59Areas.bound200 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor113,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor114 : Polynomial := [((68444683209/200000000000),[]),
    ((1),[4,11]),
    ((1),[5,10]),
    ((-1),[4,5]),
    ((-1),[10])]
theorem factor114_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage59Areas.bound201 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage59Areas.bound202 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10]),
    ((-18701/200000),[])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage59Areas.bound206 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((1),[6,13]),
    ((-1),[6]),
    ((-1),[4,13]),
    ((-1),[7,12]),
    ((1),[4,7]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage59Areas.bound208 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((71486170117/125000000000),[]),
    ((-1),[8,13]),
    ((1),[8]),
    ((1),[4,13]),
    ((1),[9,12]),
    ((-1),[4,9]),
    ((-1),[12])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage59Areas.bound213 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage59Areas.bound214 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((8564204067/31250000000),[]),
    ((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage59Areas.bound215 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((1),[6,9]),
    ((-1),[5,6]),
    ((-1),[7,8]),
    ((1),[5,8]),
    ((-93/1000),[])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage59Areas.bound216 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((1),[6,11]),
    ((-1),[5,6]),
    ((-1),[7,10]),
    ((1),[5,10]),
    ((-93/1000),[])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage59Areas.bound218 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor122,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor123 : Polynomial := [((737680253481/1000000000000),[]),
    ((-1),[8,13]),
    ((1),[5,8]),
    ((1),[9,12]),
    ((-1),[5,12])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage59Areas.bound225 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((1),[10,13]),
    ((-1),[5,10]),
    ((-1),[11,12]),
    ((1),[5,12]),
    ((-93/1000),[])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage59Areas.bound226 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-93/1000),[])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage59Areas.bound234 S ht (earlier59 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((1),[0]),
    ((-33969/250000),[])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor126.eval phys := by
  have he : (((33969/250000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor126,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor127 : Polynomial := [((18223/31250),[]),
    ((-1),[0])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor127.eval phys := by
  have he : phys 0 ≤ (((18223/31250) : ℚ) : ℝ) := (hf 0).2
  norm_num [factor127,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor128 : Polynomial := [((1),[1]),
    ((-107623/1000000),[])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor128.eval phys := by
  have he : (((107623/1000000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor128,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor129 : Polynomial := [((1),[2]),
    ((-135501/250000),[])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor129.eval phys := by
  have he : (((135501/250000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor129,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor130 : Polynomial := [((198017/250000),[]),
    ((-1),[2])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor130.eval phys := by
  have he : phys 2 ≤ (((198017/250000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor130,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor131 : Polynomial := [((1),[3]),
    ((-13027/31250),[])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor131.eval phys := by
  have he : (((13027/31250) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor131,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor132 : Polynomial := [((18223/31250),[]),
    ((-1),[3])]
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor132.eval phys := by
  have he : phys 3 ≤ (((18223/31250) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor132,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor133 : Polynomial := [((1),[4]),
    ((-107623/1000000),[])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor133.eval phys := by
  have he : (((107623/1000000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor133,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor134 : Polynomial := [((36207/100000),[]),
    ((-1),[4])]
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor134.eval phys := by
  have he : phys 4 ≤ (((36207/100000) : ℚ) : ℝ) := (hf 4).2
  norm_num [factor134,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor135 : Polynomial := [((1),[5]),
    ((-684289/1000000),[])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor135.eval phys := by
  have he : (((684289/1000000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor135,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor136 : Polynomial := [((1),[]),
    ((-1),[5])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor136.eval phys := by
  have he : phys 5 ≤ (((1) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor136,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor137 : Polynomial := [((1),[6]),
    ((-200623/1000000),[])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor137.eval phys := by
  have he : (((200623/1000000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor137,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor138 : Polynomial := [((473133/1000000),[]),
    ((-1),[6])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor138.eval phys := by
  have he : phys 6 ≤ (((473133/1000000) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor138,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor139 : Polynomial := [((1),[7]),
    ((-4457/15625),[])]
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor139.eval phys := by
  have he : (((4457/15625) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor139,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor140 : Polynomial := [((39331/62500),[]),
    ((-1),[7])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor140.eval phys := by
  have he : phys 7 ≤ (((39331/62500) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor140,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor141 : Polynomial := [((1),[8]),
    ((-808203/1000000),[])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor141.eval phys := by
  have he : (((808203/1000000) : ℚ) : ℝ) ≤ phys 8 := (hf 8).1
  norm_num [factor141,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor142 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor142.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor142,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor143 : Polynomial := [((1),[9]),
    ((-33969/250000),[])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor143.eval phys := by
  have he : (((33969/250000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor143,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor144 : Polynomial := [((190039/500000),[]),
    ((-1),[9])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor144.eval phys := by
  have he : phys 9 ≤ (((190039/500000) : ℚ) : ℝ) := (hf 9).2
  norm_num [factor144,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor145 : Polynomial := [((1),[10]),
    ((-246833/500000),[])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor145.eval phys := by
  have he : (((246833/500000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor145,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor146 : Polynomial := [((194229/200000),[]),
    ((-1),[10])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor146.eval phys := by
  have he : phys 10 ≤ (((194229/200000) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor146,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor147 : Polynomial := [((1),[11]),
    ((-36619/62500),[])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor147.eval phys := by
  have he : (((36619/62500) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor147,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor148 : Polynomial := [((429739/500000),[]),
    ((-1),[11])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor148.eval phys := by
  have he : phys 11 ≤ (((429739/500000) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor148,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor149 : Polynomial := [((1),[12]),
    ((-20763/62500),[])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor149.eval phys := by
  have he : (((20763/62500) : ℚ) : ℝ) ≤ phys 12 := (hf 12).1
  norm_num [factor149,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor150 : Polynomial := [((769437/1000000),[]),
    ((-1),[12])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor150.eval phys := by
  have he : phys 12 ≤ (((769437/1000000) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor150,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor151 : Polynomial := [((1),[13]),
    ((-730521/1000000),[])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor151.eval phys := by
  have he : (((730521/1000000) : ℚ) : ℝ) ≤ phys 13 := (hf 13).1
  norm_num [factor151,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor152 : Polynomial := [((1),[]),
    ((-1),[13])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor152.eval phys := by
  have he : phys 13 ≤ (((1) : ℚ) : ℝ) := (hf 13).2
  norm_num [factor152,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor153 : Polynomial := Stage59Coordinates.factor0
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor153.eval phys := by
  exact Stage59Coordinates.factor0_nonneg S ht hi hs

def factor154 : Polynomial := Stage59Coordinates.factor1
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor154.eval phys := by
  exact Stage59Coordinates.factor1_nonneg S ht hi hs

def factor155 : Polynomial := Stage59Coordinates.factor2
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor155.eval phys := by
  exact Stage59Coordinates.factor2_nonneg S ht hi hs

def factor156 : Polynomial := Stage59Coordinates.factor3
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor156.eval phys := by
  exact Stage59Coordinates.factor3_nonneg S ht hi hs

def factor157 : Polynomial := Stage59Coordinates.factor4
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor157.eval phys := by
  exact Stage59Coordinates.factor4_nonneg S ht hi hs

def factor158 : Polynomial := Stage59Coordinates.factor5
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor158.eval phys := by
  exact Stage59Coordinates.factor5_nonneg S ht hi hs

def factor159 : Polynomial := Stage59Coordinates.factor6
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor159.eval phys := by
  exact Stage59Coordinates.factor6_nonneg S ht hi hs

def factor160 : Polynomial := Stage59Coordinates.factor7
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor160.eval phys := by
  exact Stage59Coordinates.factor7_nonneg S ht hi hs

def factor161 : Polynomial := Stage59Coordinates.factor8
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor161.eval phys := by
  exact Stage59Coordinates.factor8_nonneg S ht hi hs

def factor162 : Polynomial := Stage59Coordinates.factor9
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor162.eval phys := by
  exact Stage59Coordinates.factor9_nonneg S ht hi hs

def factor163 : Polynomial := Stage59Coordinates.factor10
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor163.eval phys := by
  exact Stage59Coordinates.factor10_nonneg S ht hi hs

def factor164 : Polynomial := Stage59Coordinates.factor11
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor164.eval phys := by
  exact Stage59Coordinates.factor11_nonneg S ht hi hs

def factor165 : Polynomial := Stage59Coordinates.factor12
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor165.eval phys := by
  exact Stage59Coordinates.factor12_nonneg S ht hi hs

def factor166 : Polynomial := Stage59Coordinates.factor13
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor166.eval phys := by
  exact Stage59Coordinates.factor13_nonneg S ht hi hs

def factor167 : Polynomial := Stage59Coordinates.factor14
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor167.eval phys := by
  exact Stage59Coordinates.factor14_nonneg S ht hi hs

def factor168 : Polynomial := Stage59Coordinates.factor15
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor168.eval phys := by
  exact Stage59Coordinates.factor15_nonneg S ht hi hs

def factor169 : Polynomial := Stage59Coordinates.factor16
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor169.eval phys := by
  exact Stage59Coordinates.factor16_nonneg S ht hi hs

def factor170 : Polynomial := Stage59Coordinates.factor17
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor170.eval phys := by
  exact Stage59Coordinates.factor17_nonneg S ht hi hs

def factor171 : Polynomial := Stage59Coordinates.factor18
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor171.eval phys := by
  exact Stage59Coordinates.factor18_nonneg S ht hi hs

def factor172 : Polynomial := Stage59Coordinates.factor19
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor172.eval phys := by
  exact Stage59Coordinates.factor19_nonneg S ht hi hs

def factor173 : Polynomial := Stage59Coordinates.factor20
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor173.eval phys := by
  exact Stage59Coordinates.factor20_nonneg S ht hi hs

def factor174 : Polynomial := Stage59Coordinates.factor21
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor174.eval phys := by
  exact Stage59Coordinates.factor21_nonneg S ht hi hs

def factor175 : Polynomial := Stage59Coordinates.factor22
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor175.eval phys := by
  exact Stage59Coordinates.factor22_nonneg S ht hi hs

def factor176 : Polynomial := Stage59Coordinates.factor23
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor176.eval phys := by
  exact Stage59Coordinates.factor23_nonneg S ht hi hs

def factor177 : Polynomial := Stage59Coordinates.factor24
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor177.eval phys := by
  exact Stage59Coordinates.factor24_nonneg S ht hi hs

def factor178 : Polynomial := Stage59Coordinates.factor25
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor178.eval phys := by
  exact Stage59Coordinates.factor25_nonneg S ht hi hs

def factor179 : Polynomial := Stage59Coordinates.factor26
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor179.eval phys := by
  exact Stage59Coordinates.factor26_nonneg S ht hi hs

def factor180 : Polynomial := Stage59Coordinates.factor27
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor180.eval phys := by
  exact Stage59Coordinates.factor27_nonneg S ht hi hs

def factor181 : Polynomial := Stage59Coordinates.factor28
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor181.eval phys := by
  exact Stage59Coordinates.factor28_nonneg S ht hi hs

def factor182 : Polynomial := Stage59Coordinates.factor29
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor182.eval phys := by
  exact Stage59Coordinates.factor29_nonneg S ht hi hs

def factor183 : Polynomial := Stage59Coordinates.factor30
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor183.eval phys := by
  exact Stage59Coordinates.factor30_nonneg S ht hi hs

def factor184 : Polynomial := Stage59Coordinates.factor31
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor184.eval phys := by
  exact Stage59Coordinates.factor31_nonneg S ht hi hs

def factor185 : Polynomial := Stage59Coordinates.factor32
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor185.eval phys := by
  exact Stage59Coordinates.factor32_nonneg S ht hi hs

def factor186 : Polynomial := Stage59Coordinates.factor33
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor186.eval phys := by
  exact Stage59Coordinates.factor33_nonneg S ht hi hs

def factor187 : Polynomial := Stage59Coordinates.factor34
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor187.eval phys := by
  exact Stage59Coordinates.factor34_nonneg S ht hi hs

def factor188 : Polynomial := Stage59Coordinates.factor35
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor188.eval phys := by
  exact Stage59Coordinates.factor35_nonneg S ht hi hs

def factor189 : Polynomial := Stage59Coordinates.factor36
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor189.eval phys := by
  exact Stage59Coordinates.factor36_nonneg S ht hi hs

def factor190 : Polynomial := Stage59Coordinates.factor37
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor190.eval phys := by
  exact Stage59Coordinates.factor37_nonneg S ht hi hs

def factor191 : Polynomial := Stage59Coordinates.factor38
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor191.eval phys := by
  exact Stage59Coordinates.factor38_nonneg S ht hi hs

def factor192 : Polynomial := Stage59Coordinates.factor39
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor192.eval phys := by
  exact Stage59Coordinates.factor39_nonneg S ht hi hs

def factor193 : Polynomial := Stage59Coordinates.factor40
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor193.eval phys := by
  exact Stage59Coordinates.factor40_nonneg S ht hi hs

def factor194 : Polynomial := Stage59Coordinates.factor41
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor194.eval phys := by
  exact Stage59Coordinates.factor41_nonneg S ht hi hs

def factor195 : Polynomial := Stage59Coordinates.factor42
theorem factor195_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor195.eval phys := by
  exact Stage59Coordinates.factor42_nonneg S ht hi hs

def factor196 : Polynomial := Stage59Coordinates.factor43
theorem factor196_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor196.eval phys := by
  exact Stage59Coordinates.factor43_nonneg S ht hi hs

def factor197 : Polynomial := Stage59Coordinates.factor44
theorem factor197_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor197.eval phys := by
  exact Stage59Coordinates.factor44_nonneg S ht hi hs

def factor198 : Polynomial := Stage59Coordinates.factor45
theorem factor198_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor198.eval phys := by
  exact Stage59Coordinates.factor45_nonneg S ht hi hs

def factor199 : Polynomial := Stage59Coordinates.factor46
theorem factor199_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor199.eval phys := by
  exact Stage59Coordinates.factor46_nonneg S ht hi hs

def factor200 : Polynomial := Stage59Coordinates.factor47
theorem factor200_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor200.eval phys := by
  exact Stage59Coordinates.factor47_nonneg S ht hi hs

def factor201 : Polynomial := Stage59Coordinates.factor48
theorem factor201_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor201.eval phys := by
  exact Stage59Coordinates.factor48_nonneg S ht hi hs

def factor202 : Polynomial := Stage59Coordinates.factor49
theorem factor202_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor202.eval phys := by
  exact Stage59Coordinates.factor49_nonneg S ht hi hs

def factor203 : Polynomial := Stage59Coordinates.factor50
theorem factor203_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor203.eval phys := by
  exact Stage59Coordinates.factor50_nonneg S ht hi hs

def factor204 : Polynomial := Stage59Coordinates.factor51
theorem factor204_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given)
    (hi : Box.Holds Stage59Coordinates.initial phys) (hf : Box.Holds Stage59Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context19.facts) : 0 ≤ factor204.eval phys := by
  exact Stage59Coordinates.factor51_nonneg S ht hi hs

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
    factor204]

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
    .physical 204], [(5613000,[0,6]),
    (123011500,[0,20]),
    (1095500,[0,34]),
    (6782000,[0,49]),
    (188900,[0,56]),
    (177700,[0,64]),
    (2967200,[0,107]),
    (262600,[0,113]),
    (5122200,[0,136]),
    (44766300,[0,138]),
    (5180800,[0,146]),
    (4851000,[0,170]),
    (495500,[1,108]),
    (8920500,[2,37]),
    (67800,[3,108]),
    (663600,[4,37]),
    (2180200,[4,113]),
    (346700,[4,124]),
    (1164800,[4,170]),
    (3940600,[4,171]),
    (328000,[5,6]),
    (3940600,[5,164]),
    (118666000,[6,12]),
    (4382000,[6,14]),
    (113000,[6,16]),
    (1891000,[6,21]),
    (10606000,[6,36]),
    (1397000,[6,54]),
    (9884000,[6,55]),
    (319000,[6,75]),
    (4534000,[6,76]),
    (13289000,[6,80]),
    (107064000,[6,84]),
    (4645000,[6,95]),
    (1368000,[6,97]),
    (609000,[6,98]),
    (5374000,[6,109]),
    (4063000,[6,116]),
    (347000,[6,120]),
    (1972000,[6,127]),
    (15881000,[6,132]),
    (63097000,[6,134]),
    (4923000,[6,136]),
    (5678000,[6,140]),
    (1644000,[6,141]),
    (616000,[6,143]),
    (92298000,[6,145]),
    (263000,[6,149]),
    (2071000,[6,169]),
    (9313000,[6,170]),
    (7970000,[6,172]),
    (2912900,[7,10]),
    (124673300,[7,11]),
    (4100500,[7,13]),
    (674500,[7,23]),
    (609300,[7,28]),
    (4123100,[7,32]),
    (6482800,[7,39]),
    (6858900,[7,48]),
    (262600,[7,60]),
    (457600,[7,70]),
    (4521000,[7,79]),
    (4711300,[7,89]),
    (6482800,[7,101]),
    (4290600,[7,104]),
    (609300,[7,106]),
    (1862800,[7,146]),
    (2102400,[7,148]),
    (6172100,[7,151]),
    (9313100,[7,156]),
    (116006400,[7,161]),
    (7800100,[7,163]),
    (129800,[7,165]),
    (643300,[7,170]),
    (9294500,[8,128]),
    (88300,[9,47]),
    (12768300,[9,84]),
    (8907500,[9,128]),
    (11801900,[9,133]),
    (545200,[9,175]),
    (226700,[10,74]),
    (32634500,[11,21]),
    (161408300,[11,37]),
    (633000,[14,22]),
    (4666900,[14,126]),
    (3343300,[15,152]),
    (159679900,[16,22]),
    (495500,[16,108]),
    (2746700,[17,148]),
    (1648100,[18,84]),
    (125878400,[18,111]),
    (182400,[18,152]),
    (4046200,[19,21]),
    (30600,[19,22]),
    (2631700,[19,53]),
    (1655700,[19,78]),
    (4543700,[19,94]),
    (259900,[19,119]),
    (43000,[19,126]),
    (57240600,[19,128]),
    (17234000,[20,21]),
    (26252000,[20,37]),
    (1980300,[20,44]),
    (16518800,[20,74]),
    (12695600,[20,80]),
    (39299200,[20,108]),
    (53446600,[20,111]),
    (24472900,[20,115]),
    (188157000,[20,119]),
    (124017600,[21,45]),
    (82800,[21,53]),
    (842100,[21,60]),
    (138452200,[21,63]),
    (262600,[21,65]),
    (842100,[21,69]),
    (26737800,[21,73]),
    (54300,[21,81]),
    (10605900,[21,87]),
    (45014900,[21,88]),
    (10605900,[21,102]),
    (1451400,[21,105]),
    (170554400,[21,145]),
    (4053900,[21,148]),
    (1093500,[21,149]),
    (51043700,[21,155]),
    (53922600,[21,156]),
    (55681500,[21,157]),
    (40523300,[21,158]),
    (6281900,[21,159]),
    (536100,[21,160]),
    (4204600,[21,168]),
    (251100,[21,172]),
    (732500,[22,47]),
    (39453600,[22,84]),
    (125965300,[22,98]),
    (168818900,[22,138]),
    (2267500,[22,143]),
    (226700,[22,174]),
    (226700,[22,175]),
    (125965300,[24,97]),
    (2946800,[25,49]),
    (8495200,[25,51]),
    (6041600,[25,54]),
    (334600,[25,58]),
    (2105400,[25,81]),
    (262600,[25,82]),
    (516300,[25,96]),
    (86900,[25,98]),
    (1383200,[25,130]),
    (14382700,[25,136]),
    (5364700,[25,139]),
    (5599200,[25,145]),
    (1645500,[25,148]),
    (30464400,[25,151]),
    (158900,[26,115]),
    (251100,[27,176]),
    (450400,[28,115]),
    (516300,[29,80]),
    (3566400,[29,84]),
    (10605900,[30,39]),
    (1093500,[30,149]),
    (10605900,[31,44]),
    (4123100,[31,108]),
    (842100,[31,111]),
    (1104700,[31,115]),
    (545200,[33,44]),
    (107912200,[34,84]),
    (450400,[34,115]),
    (158900,[35,84]),
    (2740800,[37,41]),
    (9420300,[37,47]),
    (13064600,[37,48]),
    (116700,[37,72]),
    (251100,[37,144]),
    (6172100,[37,151]),
    (7775700,[37,155]),
    (196596600,[37,156]),
    (196537700,[37,157]),
    (6160600,[37,159]),
    (8328400,[37,160]),
    (2526900,[37,168]),
    (643300,[37,170]),
    (262600,[38,53]),
    (6172100,[38,148]),
    (158900,[40,84]),
    (126070100,[41,44]),
    (383100,[41,80]),
    (6801600,[41,111]),
    (6033400,[41,115]),
    (21535400,[41,119]),
    (88800,[42,44]),
    (450400,[42,115]),
    (158900,[43,119]),
    (659100,[44,48]),
    (67800,[44,50]),
    (203500,[44,63]),
    (821400,[44,72]),
    (359700,[44,114]),
    (29096500,[44,146]),
    (21509000,[44,150]),
    (2051200,[44,156]),
    (86456200,[44,158]),
    (518200,[44,159]),
    (359700,[44,168]),
    (3162600,[46,84]),
    (264800,[46,111]),
    (3630000,[47,78]),
    (135700,[47,92]),
    (426400,[47,119]),
    (19215600,[47,136]),
    (39636500,[47,151]),
    (228900,[47,176]),
    (161600,[48,119]),
    (454300,[50,74]),
    (124430500,[50,84]),
    (28516200,[51,142]),
    (1059600,[51,171]),
    (21509000,[52,142]),
    (101000,[53,119]),
    (492600,[53,143]),
    (1563300,[53,171]),
    (251100,[55,142]),
    (7791000,[55,152]),
    (6793200,[55,166]),
    (726900,[57,170]),
    (2789500,[59,94]),
    (450400,[60,113]),
    (41640500,[60,124]),
    (109480900,[60,148]),
    (450400,[61,119]),
    (9313300,[61,170]),
    (6482800,[62,108]),
    (609300,[62,111]),
    (106950900,[63,84]),
    (450400,[63,115]),
    (5612600,[63,164]),
    (1553400,[63,171]),
    (41640500,[65,119]),
    (177700,[66,166]),
    (264800,[67,171]),
    (41640500,[68,115]),
    (304000,[68,164]),
    (397200,[70,84]),
    (317800,[70,108]),
    (158900,[71,119]),
    (790700,[72,108]),
    (1181200,[73,74]),
    (190600,[73,111]),
    (359700,[74,97]),
    (10605900,[74,100]),
    (28800000,[74,145]),
    (1314300,[74,147]),
    (21509000,[74,149]),
    (485500,[74,155]),
    (29972400,[74,156]),
    (28770300,[74,157]),
    (165654500,[74,158]),
    (687000,[74,159]),
    (2701100,[74,160]),
    (481100,[74,178]),
    (3523300,[77,164]),
    (79400,[78,112]),
    (27088500,[78,139]),
    (105200,[80,133]),
    (19765600,[80,136]),
    (16097200,[83,143]),
    (194636400,[83,148]),
    (167800,[84,103]),
    (793400,[84,114]),
    (4974200,[84,147]),
    (1144300,[84,149]),
    (186500,[84,152]),
    (3332300,[84,153]),
    (664800,[84,156]),
    (1336100,[84,158]),
    (2063600,[84,159]),
    (1239500,[84,166]),
    (872800,[84,168]),
    (5945000,[84,169]),
    (1263600,[85,115]),
    (192600,[86,164]),
    (5444600,[88,164]),
    (3179100,[90,164]),
    (251000,[91,126]),
    (481000,[91,148]),
    (2798500,[92,128]),
    (1149600,[93,126]),
    (5962200,[94,94]),
    (1503300,[94,136]),
    (26122300,[94,146]),
    (457600,[96,170]),
    (9609200,[97,135]),
    (12882300,[97,149]),
    (5262600,[97,166]),
    (977600,[97,171]),
    (1919700,[99,152]),
    (842100,[100,119]),
    (105000,[103,170]),
    (11964400,[104,142]),
    (9882100,[105,164]),
    (481100,[108,140]),
    (12114400,[108,149]),
    (236377100,[108,151]),
    (614200,[108,155]),
    (41919400,[108,156]),
    (38015900,[108,157]),
    (40041400,[108,158]),
    (69100,[108,160]),
    (235566500,[110,148]),
    (2080200,[110,170]),
    (527400,[110,171]),
    (210200,[111,138]),
    (12114400,[111,142]),
    (232739100,[111,144]),
    (28178100,[111,155]),
    (54984900,[111,156]),
    (51743100,[111,157]),
    (317800,[111,166]),
    (349400,[111,168]),
    (1977900,[111,173]),
    (4342100,[111,178]),
    (66753200,[113,128]),
    (14737400,[113,150]),
    (492600,[115,144]),
    (1855100,[115,145]),
    (62533500,[115,148]),
    (27374400,[115,155]),
    (47942900,[115,156]),
    (52283200,[115,157]),
    (811100,[115,159]),
    (1872900,[115,166]),
    (158900,[115,168]),
    (582200,[115,169]),
    (81000,[115,177]),
    (4829600,[115,178]),
    (2643600,[116,166]),
    (262600,[117,166]),
    (329000,[118,148]),
    (1108900,[119,144]),
    (1233400,[119,154]),
    (196578000,[119,156]),
    (274450400,[119,157]),
    (27874100,[119,158]),
    (551100,[119,173]),
    (210200,[119,177]),
    (1830000,[119,178]),
    (492600,[121,152]),
    (72600,[121,164]),
    (409100,[122,164]),
    (6592400,[122,171]),
    (481500,[123,148]),
    (233530200,[125,131]),
    (317800,[125,171]),
    (57507100,[126,130]),
    (1694500,[126,132]),
    (1167800,[126,136]),
    (160264800,[126,146]),
    (5762400,[126,174]),
    (2894100,[126,175]),
    (65347800,[128,136]),
    (30045100,[128,171]),
    (156089900,[129,170]),
    (125584600,[129,175]),
    (52832000,[130,130]),
    (73652000,[130,135]),
    (131100,[130,142]),
    (200599300,[130,143]),
    (9393300,[130,169]),
    (15062000,[130,176]),
    (155782100,[131,142]),
    (689500,[131,148]),
    (767100,[131,171]),
    (89556100,[132,164]),
    (50959200,[133,136]),
    (19785900,[133,170]),
    (134121900,[134,152]),
    (158400,[134,164]),
    (2306500,[135,142]),
    (19100,[135,175]),
    (119200,[136,166]),
    (40028800,[137,170]),
    (5027400,[137,171]),
    (328800,[138,143]),
    (28990700,[140,164]),
    (66444000,[142,152]),
    (605700,[142,166]),
    (155182500,[142,170]),
    (104700,[142,176]),
    (66444000,[143,150]),
    (18001900,[144,164]),
    (166333700,[145,152]),
    (184624900,[145,170]),
    (27123900,[145,171]),
    (26454100,[146,164]),
    (805100,[147,175]),
    (180661900,[148,150]),
    (1477000,[148,152]),
    (11909500,[148,164]),
    (14645000,[148,166]),
    (867800,[148,171]),
    (4291000,[148,179]),
    (20541600,[149,166]),
    (21877200,[149,170]),
    (20666900,[151,164]),
    (414700,[152,162]),
    (355900,[152,169]),
    (263000,[152,179]),
    (147900,[164,169]),
    (165800,[164,172]),
    (5211100,[164,176]),
    (2623400,[164,180]),
    (88800,[166,175]),
    (8342000,[167,170]),
    (305100,[170,171]),
    (5052000,[130,181]),
    (336400,[128,182]),
    (21266900,[135,183]),
    (3899400,[132,184]),
    (1026300,[136,184]),
    (2116700,[126,185]),
    (31650700,[152,186]),
    (96146400,[152,187]),
    (158918300,[152,188]),
    (126100,[152,189]),
    (2277000,[128,190]),
    (224800,[143,191]),
    (2044200,[143,192]),
    (264300,[152,193]),
    (91200,[133,194]),
    (525100,[143,195]),
    (481500,[136,196]),
    (10859400,[136,197]),
    (727000,[143,197]),
    (31077800,[152,198]),
    (1920000,[131,199]),
    (146600,[142,200]),
    (905600,[139,201]),
    (24434700,[146,202]),
    (18606700,[128,203]),
    (415200,[133,203]),
    (149700,[128,204]),
    (175600,[133,204])]⟩

theorem combination_checked : combination.check factors Stage59Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context19.given) : False := by
  have hi := Stage59Coordinates.initial_holds S ht hg
  have hf := Stage59Coordinates.final_holds S ht hg
  have hs := Context19.facts_hold S ht hg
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
    factor204_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage59Weighted
