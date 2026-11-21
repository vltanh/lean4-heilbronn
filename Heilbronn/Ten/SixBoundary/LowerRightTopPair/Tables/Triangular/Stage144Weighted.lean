module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage144Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage144Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 144 of the triangular catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage144Weighted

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

theorem earlier144 (hg : AllHold (SFact.Holds W) Context53.given) :
    AllHold (SFact.Holds W) Context53.given := by
  have he : Context53.given.all (Context53.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage144Areas.bound0 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((104845319391/250000000000),[]),
    ((1),[0,1]),
    ((-1),[0,2])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage144Areas.bound1 S ht (earlier144 hg)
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
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage144Areas.bound2 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor2,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor3 : Polynomial := [((307711339/500000000),[]),
    ((-1),[1,3]),
    ((1),[0,1]),
    ((-1),[0])]
theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage144Areas.bound3 S ht (earlier144 hg)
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
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage144Areas.bound4 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((112181289339/250000000000),[]),
    ((-1),[1]),
    ((1),[0,1]),
    ((-1),[0,4])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage144Areas.bound5 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor5,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor6 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage144Areas.bound6 S ht (earlier144 hg)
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
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage144Areas.bound8 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor7,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor8 : Polynomial := [((78811258963/250000000000),[]),
    ((-1),[1,7]),
    ((1),[0,1]),
    ((-1),[0,6])]
theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage144Areas.bound9 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8]),
    ((-63161/500000),[])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage144Areas.bound10 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10]),
    ((-4381/31250),[])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage144Areas.bound12 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((181104019/250000000),[]),
    ((-1),[1,11]),
    ((1),[0,1]),
    ((-1),[0,10])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage144Areas.bound13 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12]),
    ((-33649/250000),[])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage144Areas.bound14 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((2677017881/4000000000),[]),
    ((-1),[2,3]),
    ((1),[0,2]),
    ((-1),[0])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage144Areas.bound17 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4]),
    ((-170569/500000),[])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage144Areas.bound18 S ht (earlier144 hg)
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
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage144Areas.bound19 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((145447813/200000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage144Areas.bound21 S ht (earlier144 hg)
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
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage144Areas.bound22 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor17,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor18 : Polynomial := [((40019810607/100000000000),[]),
    ((-1),[2,7]),
    ((1),[0,2]),
    ((-1),[0,6])]
theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage144Areas.bound23 S ht (earlier144 hg)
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
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage144Areas.bound24 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((2328232403/5000000000),[]),
    ((-1),[2,9]),
    ((1),[0,2]),
    ((-1),[0,8])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage144Areas.bound25 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10]),
    ((-140331/500000),[])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage144Areas.bound26 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((1859350601/2000000000),[]),
    ((-1),[2,11]),
    ((1),[0,2]),
    ((-1),[0,10])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage144Areas.bound27 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((1),[2,13]),
    ((-1),[0,2]),
    ((1),[0,12]),
    ((-39771/125000),[])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage144Areas.bound28 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((93871516543/125000000000),[]),
    ((-1),[2,13]),
    ((1),[0,2]),
    ((-1),[0,12])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage144Areas.bound29 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((810999/1000000),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage144Areas.bound30 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((21803/25000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage144Areas.bound33 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage144Areas.bound34 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-9871/31250),[])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage144Areas.bound36 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10]),
    ((-46013/250000),[])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage144Areas.bound38 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((140683831857/200000000000),[]),
    ((-1),[11]),
    ((1),[0]),
    ((1),[3,10]),
    ((-1),[0,10])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage144Areas.bound39 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12]),
    ((-62829/500000),[])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage144Areas.bound40 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage144Areas.bound42 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6]),
    ((-77569/500000),[])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage144Areas.bound44 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((-1),[4,9]),
    ((1),[0,4]),
    ((1),[8]),
    ((-1),[0,8]),
    ((-188761/500000),[])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage144Areas.bound46 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((21803/25000),[]),
    ((1),[4,9]),
    ((-1),[0,4]),
    ((-1),[8]),
    ((1),[0,8])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage144Areas.bound47 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-279/1000),[])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage144Areas.bound48 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((8080504253/10000000000),[]),
    ((1),[4,11]),
    ((-1),[0,4]),
    ((-1),[10]),
    ((1),[0,10])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage144Areas.bound49 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-93/1000),[])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage144Areas.bound50 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((622051/1000000),[]),
    ((1),[4,13]),
    ((-1),[0,4]),
    ((-1),[12]),
    ((1),[0,12])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage144Areas.bound51 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-167/1000),[])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage144Areas.bound52 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((12137490267/25000000000),[]),
    ((-1),[5,6]),
    ((1),[0,6])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage144Areas.bound53 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((1),[5,8]),
    ((-1),[0,8]),
    ((-353/1000),[])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage144Areas.bound54 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((21803/25000),[]),
    ((-1),[5,8]),
    ((1),[0,8])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage144Areas.bound55 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((1),[5,10]),
    ((-1),[0,10]),
    ((-171139/500000),[])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage144Areas.bound56 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((21803/25000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage144Areas.bound57 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((1),[5,12]),
    ((-1),[0,12]),
    ((-78139/500000),[])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage144Areas.bound58 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((17153/25000),[]),
    ((-1),[5,12]),
    ((1),[0,12])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage144Areas.bound59 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage144Areas.bound60 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-93/1000),[])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage144Areas.bound62 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-131101/1000000),[])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage144Areas.bound64 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10]),
    ((-87843/250000),[])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage144Areas.bound66 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((21803/25000),[]),
    ((-1),[8,11]),
    ((1),[0,8]),
    ((1),[9,10]),
    ((-1),[0,10])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage144Areas.bound67 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((1),[8,13]),
    ((-1),[0,8]),
    ((-1),[9,12]),
    ((1),[0,12]),
    ((-359991/1000000),[])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage144Areas.bound68 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((38401/50000),[]),
    ((-1),[8,13]),
    ((1),[0,8]),
    ((1),[9,12]),
    ((-1),[0,12])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage144Areas.bound69 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((1),[10,13]),
    ((-1),[0,10]),
    ((-1),[11,12]),
    ((1),[0,12]),
    ((-93/1000),[])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage144Areas.bound70 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((1),[2,3]),
    ((-1),[1,3]),
    ((-26641/250000),[])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage144Areas.bound72 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((250060402911/500000000000),[]),
    ((-1),[2,3]),
    ((1),[1,3])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage144Areas.bound73 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((1),[2]),
    ((-1),[1]),
    ((-304887/1000000),[])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage144Areas.bound74 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((727239/1000000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage144Areas.bound75 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((1),[2,5]),
    ((-1),[1,5]),
    ((-312693/1000000),[])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage144Areas.bound76 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-118887/1000000),[])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage144Areas.bound78 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((189967189863/500000000000),[]),
    ((-1),[2,7]),
    ((1),[1,7])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage144Areas.bound79 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage144Areas.bound80 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((1),[2,11]),
    ((-1),[1,11]),
    ((-306549/1000000),[])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage144Areas.bound82 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((727239/1000000),[]),
    ((-1),[2,11]),
    ((1),[1,11])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage144Areas.bound83 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((1),[2,13]),
    ((-1),[1,13]),
    ((-153393/500000),[])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage144Areas.bound84 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((651533/1000000),[]),
    ((-1),[2,13]),
    ((1),[1,13])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage144Areas.bound85 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((675391/1000000),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage144Areas.bound86 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((-26659/250000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage144Areas.bound87 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-335531/1000000),[])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage144Areas.bound88 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((120837170491/125000000000),[]),
    ((-1),[5]),
    ((1),[1,5]),
    ((-1),[1,3])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage144Areas.bound89 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-93/1000),[])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage144Areas.bound90 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((384028174191/1000000000000),[]),
    ((-1),[7]),
    ((1),[1,7]),
    ((1),[3,6]),
    ((-1),[1,3])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage144Areas.bound91 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3]),
    ((-94581/1000000),[])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage144Areas.bound92 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3]),
    ((-170569/500000),[])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage144Areas.bound94 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((694294634193/1000000000000),[]),
    ((-1),[11]),
    ((1),[1,11]),
    ((1),[3,10]),
    ((-1),[1,3])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage144Areas.bound95 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3]),
    ((-315397/1000000),[])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage144Areas.bound96 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((667652591067/1000000000000),[]),
    ((-1),[13]),
    ((1),[1,13]),
    ((1),[3,12]),
    ((-1),[1,3])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage144Areas.bound97 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage144Areas.bound98 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage144Areas.bound100 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((450053/1000000),[]),
    ((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage144Areas.bound101 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1]),
    ((-39423/125000),[])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage144Areas.bound102 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((223341/250000),[]),
    ((1),[4,9]),
    ((-1),[1,9]),
    ((-1),[8]),
    ((1),[1])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage144Areas.bound103 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-303287/1000000),[])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage144Areas.bound104 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((223341/250000),[]),
    ((1),[4,11]),
    ((-1),[1,11]),
    ((-1),[10]),
    ((1),[1])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage144Areas.bound105 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1]),
    ((-117287/1000000),[])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage144Areas.bound106 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-50403/500000),[])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage144Areas.bound108 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((63220409003/125000000000),[]),
    ((-1),[1,7]),
    ((-1),[5,6]),
    ((1),[1,5])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage144Areas.bound109 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5]),
    ((-143403/500000),[])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage144Areas.bound110 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((116626754667/125000000000),[]),
    ((-1),[1,9]),
    ((-1),[5,8]),
    ((1),[1,5])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage144Areas.bound111 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-74407/200000),[])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage144Areas.bound112 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((1),[1,13]),
    ((1),[5,12]),
    ((-1),[1,5]),
    ((-37207/200000),[])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage144Areas.bound114 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((77681/100000),[]),
    ((-1),[1,13]),
    ((-1),[5,12]),
    ((1),[1,5])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage144Areas.bound115 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7]),
    ((-93/1000),[])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage144Areas.bound118 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-11729/125000),[])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage144Areas.bound120 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((16640279851/50000000000),[]),
    ((-1),[6,13]),
    ((1),[1,13]),
    ((1),[7,12]),
    ((-1),[1,7])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage144Areas.bound121 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9]),
    ((-87843/250000),[])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage144Areas.bound122 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((20805713407/25000000000),[]),
    ((-1),[8,11]),
    ((1),[1,11]),
    ((1),[9,10]),
    ((-1),[1,9])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage144Areas.bound123 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9]),
    ((-161361/500000),[])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage144Areas.bound124 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((18990201123/25000000000),[]),
    ((-1),[8,13]),
    ((1),[1,13]),
    ((1),[9,12]),
    ((-1),[1,9])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage144Areas.bound125 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-93/1000),[])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage144Areas.bound126 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((862637/1000000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage144Areas.bound128 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((-15162643571/62500000000),[]),
    ((1),[2]),
    ((1),[3,4]),
    ((-1),[2,3])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage144Areas.bound129 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor103,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor104 : Polynomial := [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3]),
    ((-5669/40000),[])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage144Areas.bound130 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((103841383349/125000000000),[]),
    ((-1),[5]),
    ((1),[2,5]),
    ((-1),[2,3])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage144Areas.bound131 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor105,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor106 : Polynomial := [((1),[7]),
    ((-1),[2,7]),
    ((-1),[3,6]),
    ((1),[2,3]),
    ((-48661/500000),[])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage144Areas.bound132 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage144Areas.bound134 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage144Areas.bound136 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((440215175497/1000000000000),[]),
    ((-1),[11]),
    ((1),[2,11]),
    ((1),[3,10]),
    ((-1),[2,3])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage144Areas.bound137 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor109,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor110 : Polynomial := [((245271700993/500000000000),[]),
    ((-1),[13]),
    ((1),[2,13]),
    ((1),[3,12]),
    ((-1),[2,3])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage144Areas.bound139 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((1),[4,5]),
    ((-1),[2,5]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage144Areas.bound140 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor111,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor112 : Polynomial := [((39444813437/62500000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage144Areas.bound141 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((1),[4,7]),
    ((-1),[2,7]),
    ((-1),[6]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage144Areas.bound142 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor113,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor114 : Polynomial := [((718346577/1562500000),[]),
    ((-1),[4,7]),
    ((1),[2,7]),
    ((1),[6]),
    ((-1),[2])]
theorem factor114_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage144Areas.bound143 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((-1),[4,9]),
    ((1),[2,9]),
    ((1),[8]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage144Areas.bound144 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((38742321373/62500000000),[]),
    ((1),[4,9]),
    ((-1),[2,9]),
    ((-1),[8]),
    ((1),[2])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage144Areas.bound145 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-279/1000),[])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage144Areas.bound146 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((223341/250000),[]),
    ((1),[4,11]),
    ((-1),[2,11]),
    ((-1),[10]),
    ((1),[2])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage144Areas.bound147 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage144Areas.bound148 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage144Areas.bound150 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((34445769/100000000),[]),
    ((1),[2,7]),
    ((1),[5,6]),
    ((-1),[2,5])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage144Areas.bound151 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((82440897413/125000000000),[]),
    ((-1),[2,9]),
    ((-1),[5,8]),
    ((1),[2,5])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage144Areas.bound153 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor122,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor123 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-329959/1000000),[])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage144Areas.bound154 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((1),[2,13]),
    ((1),[5,12]),
    ((-1),[2,5]),
    ((-143959/1000000),[])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage144Areas.bound156 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((186737/250000),[]),
    ((-1),[2,13]),
    ((-1),[5,12]),
    ((1),[2,5])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage144Areas.bound157 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((-1),[6,9]),
    ((1),[2,9]),
    ((1),[7,8]),
    ((-1),[2,7]),
    ((-93/1000),[])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor126.eval phys := by
  have he := Stage144Areas.bound158 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor126,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor127 : Polynomial := [((163655519881/500000000000),[]),
    ((1),[6,9]),
    ((-1),[2,9]),
    ((-1),[7,8]),
    ((1),[2,7])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor127.eval phys := by
  have he := Stage144Areas.bound159 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor127,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor128 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-47331/500000),[])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor128.eval phys := by
  have he := Stage144Areas.bound160 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor128,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor129 : Polynomial := [((64419/125000),[]),
    ((1),[6,11]),
    ((-1),[2,11]),
    ((-1),[7,10]),
    ((1),[2,7])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor129.eval phys := by
  have he := Stage144Areas.bound161 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor129,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor130 : Polynomial := [((6754/15625),[]),
    ((1),[6,13]),
    ((-1),[2,13]),
    ((-1),[7,12]),
    ((1),[2,7])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor130.eval phys := by
  have he := Stage144Areas.bound163 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor130,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor131 : Polynomial := [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor131.eval phys := by
  have he := Stage144Areas.bound164 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor131,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor132 : Polynomial := [((11313384903/25000000000),[]),
    ((-1),[8,11]),
    ((1),[2,11]),
    ((1),[9,10]),
    ((-1),[2,9])]
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor132.eval phys := by
  have he := Stage144Areas.bound165 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor132,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor133 : Polynomial := [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor133.eval phys := by
  have he := Stage144Areas.bound166 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor133,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor134 : Polynomial := [((226847361041/500000000000),[]),
    ((-1),[8,13]),
    ((1),[2,13]),
    ((1),[9,12]),
    ((-1),[2,9])]
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor134.eval phys := by
  have he := Stage144Areas.bound167 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor134,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor135 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-93/1000),[])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor135.eval phys := by
  have he := Stage144Areas.bound168 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor135,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor136 : Polynomial := [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((907/1000),[])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor136.eval phys := by
  have he := Stage144Areas.bound170 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor136,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor137 : Polynomial := [((-528069878951/1000000000000),[]),
    ((-1),[4,5]),
    ((1),[3,4]),
    ((1),[5])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor137.eval phys := by
  have he := Stage144Areas.bound171 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor137,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor138 : Polynomial := [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((849727/1000000),[]),
    ((1),[3,8])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor138.eval phys := by
  have he := Stage144Areas.bound174 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor138,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor139 : Polynomial := [((-212838366977/500000000000),[]),
    ((-1),[4,9]),
    ((1),[3,4]),
    ((1),[9]),
    ((1),[8]),
    ((-1),[3,8])]
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor139.eval phys := by
  have he := Stage144Areas.bound175 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor139,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor140 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor140.eval phys := by
  have he := Stage144Areas.bound176 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor140,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor141 : Polynomial := [((380341137577/250000000000),[]),
    ((1),[4,11]),
    ((-1),[3,4]),
    ((-1),[11]),
    ((-1),[10]),
    ((1),[3,10])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor141.eval phys := by
  have he := Stage144Areas.bound177 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor141,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor142 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor142.eval phys := by
  have he := Stage144Areas.bound178 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor142,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor143 : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6]),
    ((-5669/40000),[])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor143.eval phys := by
  have he := Stage144Areas.bound180 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor143,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor144 : Polynomial := [((13407/20000),[]),
    ((1),[7]),
    ((1),[5,6]),
    ((-1),[5]),
    ((-1),[3,6])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor144.eval phys := by
  have he := Stage144Areas.bound181 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor144,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor145 : Polynomial := [((-1),[9]),
    ((-1),[5,8]),
    ((1),[5]),
    ((1),[3,8]),
    ((-79233/500000),[])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor145.eval phys := by
  have he := Stage144Areas.bound182 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor145,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor146 : Polynomial := [((317010009147/500000000000),[]),
    ((1),[9]),
    ((1),[5,8]),
    ((-1),[5]),
    ((-1),[3,8])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor146.eval phys := by
  have he := Stage144Areas.bound183 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor146,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor147 : Polynomial := [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10]),
    ((-279/1000),[])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor147.eval phys := by
  have he := Stage144Areas.bound184 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor147,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor148 : Polynomial := [((583597/1000000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor148.eval phys := by
  have he := Stage144Areas.bound185 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor148,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor149 : Polynomial := [((1),[13]),
    ((1),[5,12]),
    ((-1),[5]),
    ((-1),[3,12]),
    ((-93/1000),[])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor149.eval phys := by
  have he := Stage144Areas.bound186 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor149,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor150 : Polynomial := [((1),[6,9]),
    ((-1),[3,6]),
    ((-1),[9]),
    ((-1),[7,8]),
    ((1),[7]),
    ((1),[3,8]),
    ((-8117/62500),[])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor150.eval phys := by
  have he := Stage144Areas.bound188 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor150,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor151 : Polynomial := [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10]),
    ((-77569/500000),[])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor151.eval phys := by
  have he := Stage144Areas.bound190 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor151,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor152 : Polynomial := [((243332414189/500000000000),[]),
    ((1),[6,11]),
    ((-1),[3,6]),
    ((-1),[11]),
    ((-1),[7,10]),
    ((1),[7]),
    ((1),[3,10])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor152.eval phys := by
  have he := Stage144Areas.bound191 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor152,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor153 : Polynomial := [((-1),[6,13]),
    ((1),[3,6]),
    ((1),[13]),
    ((1),[7,12]),
    ((-1),[7]),
    ((-1),[3,12]),
    ((-25713/200000),[])]
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor153.eval phys := by
  have he := Stage144Areas.bound192 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor153,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor154 : Polynomial := [((27843595607/62500000000),[]),
    ((1),[6,13]),
    ((-1),[3,6]),
    ((-1),[13]),
    ((-1),[7,12]),
    ((1),[7]),
    ((1),[3,12])]
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor154.eval phys := by
  have he := Stage144Areas.bound193 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor154,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor155 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor155.eval phys := by
  have he := Stage144Areas.bound194 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor155,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor156 : Polynomial := [((-1),[8,13]),
    ((1),[3,8]),
    ((1),[13]),
    ((1),[9,12]),
    ((-1),[9]),
    ((-1),[3,12]),
    ((-62621/500000),[])]
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor156.eval phys := by
  have he := Stage144Areas.bound196 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor156,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor157 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor157.eval phys := by
  have he := Stage144Areas.bound198 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor157,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor158 : Polynomial := [((67073/200000),[]),
    ((-1),[10,13]),
    ((1),[3,10]),
    ((1),[13]),
    ((1),[11,12]),
    ((-1),[11]),
    ((-1),[3,12])]
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor158.eval phys := by
  have he := Stage144Areas.bound199 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor158,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor159 : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6]),
    ((-93/1000),[])]
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor159.eval phys := by
  have he := Stage144Areas.bound200 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor159,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor160 : Polynomial := [((104703201591/250000000000),[]),
    ((1),[4,7]),
    ((1),[5,6]),
    ((-1),[4,5]),
    ((-1),[6])]
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor160.eval phys := by
  have he := Stage144Areas.bound201 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor160,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor161 : Polynomial := [((-1),[4,9]),
    ((-1),[5,8]),
    ((1),[4,5]),
    ((1),[8]),
    ((-93/1000),[])]
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor161.eval phys := by
  have he := Stage144Areas.bound202 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor161,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor162 : Polynomial := [((311259609481/500000000000),[]),
    ((1),[4,9]),
    ((1),[5,8]),
    ((-1),[4,5]),
    ((-1),[8])]
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor162.eval phys := by
  have he := Stage144Areas.bound203 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor162,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor163 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor163.eval phys := by
  have he := Stage144Areas.bound204 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor163,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor164 : Polynomial := [((85405823543/250000000000),[]),
    ((1),[4,11]),
    ((1),[5,10]),
    ((-1),[4,5]),
    ((-1),[10])]
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor164.eval phys := by
  have he := Stage144Areas.bound205 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor164,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor165 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor165.eval phys := by
  have he := Stage144Areas.bound206 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor165,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor166 : Polynomial := [((278697/500000),[]),
    ((-1),[6,9]),
    ((1),[6]),
    ((1),[4,9]),
    ((1),[7,8]),
    ((-1),[4,7]),
    ((-1),[8])]
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor166.eval phys := by
  have he := Stage144Areas.bound209 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor166,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor167 : Polynomial := [((1),[6,13]),
    ((-1),[6]),
    ((-1),[4,13]),
    ((-1),[7,12]),
    ((1),[4,7]),
    ((1),[12]),
    ((-9667/100000),[])]
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor167.eval phys := by
  have he := Stage144Areas.bound212 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor167,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor168 : Polynomial := [((255019/500000),[]),
    ((-1),[6,13]),
    ((1),[6]),
    ((1),[4,13]),
    ((1),[7,12]),
    ((-1),[4,7]),
    ((-1),[12])]
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor168.eval phys := by
  have he := Stage144Areas.bound213 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor168,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor169 : Polynomial := [((1),[8,11]),
    ((-1),[8]),
    ((-1),[4,11]),
    ((-1),[9,10]),
    ((1),[4,9]),
    ((1),[10]),
    ((-279/1000),[])]
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor169.eval phys := by
  have he := Stage144Areas.bound214 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor169,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor170 : Polynomial := [((4869503823/6250000000),[]),
    ((-1),[8,11]),
    ((1),[8]),
    ((1),[4,11]),
    ((1),[9,10]),
    ((-1),[4,9]),
    ((-1),[10])]
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor170.eval phys := by
  have he := Stage144Areas.bound215 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor170,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor171 : Polynomial := [((1),[8,13]),
    ((-1),[8]),
    ((-1),[4,13]),
    ((-1),[9,12]),
    ((1),[4,9]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor171.eval phys := by
  have he := Stage144Areas.bound216 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor171,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor172 : Polynomial := [((17301/31250),[]),
    ((-1),[8,13]),
    ((1),[8]),
    ((1),[4,13]),
    ((1),[9,12]),
    ((-1),[4,9]),
    ((-1),[12])]
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor172.eval phys := by
  have he := Stage144Areas.bound217 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor172,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor173 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor173.eval phys := by
  have he := Stage144Areas.bound218 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor173,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor174 : Polynomial := [((67073/200000),[]),
    ((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12])]
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor174.eval phys := by
  have he := Stage144Areas.bound219 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor174,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor175 : Polynomial := [((556033/1000000),[]),
    ((-1),[6,9]),
    ((1),[5,6]),
    ((1),[7,8]),
    ((-1),[5,8])]
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor175.eval phys := by
  have he := Stage144Areas.bound221 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor175,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor176 : Polynomial := [((1),[6,11]),
    ((-1),[5,6]),
    ((-1),[7,10]),
    ((1),[5,10]),
    ((-329959/1000000),[])]
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor176.eval phys := by
  have he := Stage144Areas.bound222 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor176,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor177 : Polynomial := [((1),[6,13]),
    ((-1),[5,6]),
    ((-1),[7,12]),
    ((1),[5,12]),
    ((-143959/1000000),[])]
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor177.eval phys := by
  have he := Stage144Areas.bound224 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor177,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor178 : Polynomial := [((1),[8,11]),
    ((-1),[5,8]),
    ((-1),[9,10]),
    ((1),[5,10]),
    ((-166797/500000),[])]
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor178.eval phys := by
  have he := Stage144Areas.bound226 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor178,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor179 : Polynomial := [((21803/25000),[]),
    ((-1),[8,11]),
    ((1),[5,8]),
    ((1),[9,10]),
    ((-1),[5,10])]
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor179.eval phys := by
  have he := Stage144Areas.bound227 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor179,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor180 : Polynomial := [((1),[8,13]),
    ((-1),[5,8]),
    ((-1),[9,12]),
    ((1),[5,12]),
    ((-73797/500000),[])]
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor180.eval phys := by
  have he := Stage144Areas.bound228 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor180,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor181 : Polynomial := [((324239/500000),[]),
    ((-1),[8,13]),
    ((1),[5,8]),
    ((1),[9,12]),
    ((-1),[5,12])]
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor181.eval phys := by
  have he := Stage144Areas.bound229 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor181,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor182 : Polynomial := [((-1),[10,13]),
    ((1),[5,10]),
    ((1),[11,12]),
    ((-1),[5,12]),
    ((-93/1000),[])]
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor182.eval phys := by
  have he := Stage144Areas.bound230 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor182,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor183 : Polynomial := [((141727/250000),[]),
    ((-1),[8,11]),
    ((1),[7,8]),
    ((1),[6,11]),
    ((1),[9,10]),
    ((-1),[6,9]),
    ((-1),[7,10])]
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor183.eval phys := by
  have he := Stage144Areas.bound233 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor183,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor184 : Polynomial := [((1),[8,13]),
    ((-1),[7,8]),
    ((-1),[6,13]),
    ((-1),[9,12]),
    ((1),[6,9]),
    ((1),[7,12]),
    ((-13589/100000),[])]
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor184.eval phys := by
  have he := Stage144Areas.bound234 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor184,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor185 : Polynomial := [((489863/1000000),[]),
    ((-1),[8,13]),
    ((1),[7,8]),
    ((1),[6,13]),
    ((1),[9,12]),
    ((-1),[6,9]),
    ((-1),[7,12])]
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor185.eval phys := by
  have he := Stage144Areas.bound235 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor185,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor186 : Polynomial := [((1),[10,13]),
    ((-1),[7,10]),
    ((-1),[6,13]),
    ((-1),[11,12]),
    ((1),[6,11]),
    ((1),[7,12]),
    ((-93/1000),[])]
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor186.eval phys := by
  have he := Stage144Areas.bound236 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor186,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor187 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-93/1000),[])]
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor187.eval phys := by
  have he := Stage144Areas.bound238 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor187,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor188 : Polynomial := [((15143/31250),[]),
    ((-1),[10,13]),
    ((1),[9,10]),
    ((1),[8,13]),
    ((1),[11,12]),
    ((-1),[8,11]),
    ((-1),[9,12])]
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor188.eval phys := by
  have he := Stage144Areas.bound239 S ht (earlier144 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor188,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor189 : Polynomial := [((1),[0]),
    ((-3197/25000),[])]
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor189.eval phys := by
  have he : (((3197/25000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor189,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor190 : Polynomial := [((144169/250000),[]),
    ((-1),[0])]
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor190.eval phys := by
  have he : phys 0 ≤ (((144169/250000) : ℚ) : ℝ) := (hf 0).2
  norm_num [factor190,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor191 : Polynomial := [((1),[1]),
    ((-26659/250000),[])]
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor191.eval phys := by
  have he : (((26659/250000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor191,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor192 : Polynomial := [((349/1000),[]),
    ((-1),[1])]
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor192.eval phys := by
  have he : phys 1 ≤ (((349/1000) : ℚ) : ℝ) := (hf 1).2
  norm_num [factor192,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor193 : Polynomial := [((1),[2]),
    ((-135501/250000),[])]
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor193.eval phys := by
  have he : (((135501/250000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor193,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor194 : Polynomial := [((6671/8000),[]),
    ((-1),[2])]
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor194.eval phys := by
  have he : phys 2 ≤ (((6671/8000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor194,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor195 : Polynomial := [((1),[3]),
    ((-416403/1000000),[])]
theorem factor195_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor195.eval phys := by
  have he : (((416403/1000000) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor195,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor196 : Polynomial := [((343849/500000),[]),
    ((-1),[3])]
theorem factor196_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor196.eval phys := by
  have he : phys 3 ≤ (((343849/500000) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor196,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor197 : Polynomial := [((1),[4]),
    ((-26659/250000),[])]
theorem factor197_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor197.eval phys := by
  have he : (((26659/250000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor197,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor198 : Polynomial := [((521931/1000000),[]),
    ((-1),[4])]
theorem factor198_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor198.eval phys := by
  have he : phys 4 ≤ (((521931/1000000) : ℚ) : ℝ) := (hf 4).2
  norm_num [factor198,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor199 : Polynomial := [((1),[5]),
    ((-324991/500000),[])]
theorem factor199_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor199.eval phys := by
  have he : (((324991/500000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor199,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor200 : Polynomial := [((1),[]),
    ((-1),[5])]
theorem factor200_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor200.eval phys := by
  have he : phys 5 ≤ (((1) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor200,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor201 : Polynomial := [((1),[6]),
    ((-305231/1000000),[])]
theorem factor201_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor201.eval phys := by
  have he : (((305231/1000000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor201,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor202 : Polynomial := [((556689/1000000),[]),
    ((-1),[6])]
theorem factor202_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor202.eval phys := by
  have he : phys 6 ≤ (((556689/1000000) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor202,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor203 : Polynomial := [((1),[7]),
    ((-2761/12500),[])]
theorem factor203_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor203.eval phys := by
  have he : (((2761/12500) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor203,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor204 : Polynomial := [((261217/500000),[]),
    ((-1),[7])]
theorem factor204_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor204.eval phys := by
  have he : phys 7 ≤ (((261217/500000) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor204,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor205 : Polynomial := [((1),[8]),
    ((-762403/1000000),[])]
theorem factor205_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor205.eval phys := by
  have he : (((762403/1000000) : ℚ) : ℝ) ≤ phys 8 := (hf 8).1
  norm_num [factor205,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor206 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor206_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor206.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor206,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor207 : Polynomial := [((1),[9]),
    ((-3197/25000),[])]
theorem factor207_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor207.eval phys := by
  have he : (((3197/25000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor207,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor208 : Polynomial := [((185913/500000),[]),
    ((-1),[9])]
theorem factor208_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor208.eval phys := by
  have he : phys 9 ≤ (((185913/500000) : ℚ) : ℝ) := (hf 9).2
  norm_num [factor208,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor209 : Polynomial := [((1),[10]),
    ((-116941/200000),[])]
theorem factor209_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor209.eval phys := by
  have he : (((116941/200000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor209,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor210 : Polynomial := [((1),[]),
    ((-1),[10])]
theorem factor210_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor210.eval phys := by
  have he : phys 10 ≤ (((1) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor210,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor211 : Polynomial := [((1),[11]),
    ((-145741/200000),[])]
theorem factor211_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor211.eval phys := by
  have he : (((145741/200000) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor211,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor212 : Polynomial := [((1),[]),
    ((-1),[11])]
theorem factor212_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor212.eval phys := by
  have he : phys 11 ≤ (((1) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor212,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor213 : Polynomial := [((1),[12]),
    ((-425347/1000000),[])]
theorem factor213_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor213.eval phys := by
  have he : (((425347/1000000) : ℚ) : ℝ) ≤ phys 12 := (hf 12).1
  norm_num [factor213,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor214 : Polynomial := [((210161/250000),[]),
    ((-1),[12])]
theorem factor214_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor214.eval phys := by
  have he : phys 12 ≤ (((210161/250000) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor214,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor215 : Polynomial := [((1),[13]),
    ((-156151/250000),[])]
theorem factor215_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor215.eval phys := by
  have he : (((156151/250000) : ℚ) : ℝ) ≤ phys 13 := (hf 13).1
  norm_num [factor215,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor216 : Polynomial := [((8959/10000),[]),
    ((-1),[13])]
theorem factor216_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor216.eval phys := by
  have he : phys 13 ≤ (((8959/10000) : ℚ) : ℝ) := (hf 13).2
  norm_num [factor216,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor217 : Polynomial := Stage144Coordinates.factor0
theorem factor217_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor217.eval phys := by
  exact Stage144Coordinates.factor0_nonneg S ht hi hs

def factor218 : Polynomial := Stage144Coordinates.factor1
theorem factor218_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor218.eval phys := by
  exact Stage144Coordinates.factor1_nonneg S ht hi hs

def factor219 : Polynomial := Stage144Coordinates.factor2
theorem factor219_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor219.eval phys := by
  exact Stage144Coordinates.factor2_nonneg S ht hi hs

def factor220 : Polynomial := Stage144Coordinates.factor3
theorem factor220_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor220.eval phys := by
  exact Stage144Coordinates.factor3_nonneg S ht hi hs

def factor221 : Polynomial := Stage144Coordinates.factor4
theorem factor221_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor221.eval phys := by
  exact Stage144Coordinates.factor4_nonneg S ht hi hs

def factor222 : Polynomial := Stage144Coordinates.factor5
theorem factor222_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor222.eval phys := by
  exact Stage144Coordinates.factor5_nonneg S ht hi hs

def factor223 : Polynomial := Stage144Coordinates.factor6
theorem factor223_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor223.eval phys := by
  exact Stage144Coordinates.factor6_nonneg S ht hi hs

def factor224 : Polynomial := Stage144Coordinates.factor7
theorem factor224_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor224.eval phys := by
  exact Stage144Coordinates.factor7_nonneg S ht hi hs

def factor225 : Polynomial := Stage144Coordinates.factor8
theorem factor225_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor225.eval phys := by
  exact Stage144Coordinates.factor8_nonneg S ht hi hs

def factor226 : Polynomial := Stage144Coordinates.factor9
theorem factor226_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor226.eval phys := by
  exact Stage144Coordinates.factor9_nonneg S ht hi hs

def factor227 : Polynomial := Stage144Coordinates.factor10
theorem factor227_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor227.eval phys := by
  exact Stage144Coordinates.factor10_nonneg S ht hi hs

def factor228 : Polynomial := Stage144Coordinates.factor11
theorem factor228_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor228.eval phys := by
  exact Stage144Coordinates.factor11_nonneg S ht hi hs

def factor229 : Polynomial := Stage144Coordinates.factor12
theorem factor229_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor229.eval phys := by
  exact Stage144Coordinates.factor12_nonneg S ht hi hs

def factor230 : Polynomial := Stage144Coordinates.factor13
theorem factor230_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor230.eval phys := by
  exact Stage144Coordinates.factor13_nonneg S ht hi hs

def factor231 : Polynomial := Stage144Coordinates.factor14
theorem factor231_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor231.eval phys := by
  exact Stage144Coordinates.factor14_nonneg S ht hi hs

def factor232 : Polynomial := Stage144Coordinates.factor15
theorem factor232_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor232.eval phys := by
  exact Stage144Coordinates.factor15_nonneg S ht hi hs

def factor233 : Polynomial := Stage144Coordinates.factor16
theorem factor233_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor233.eval phys := by
  exact Stage144Coordinates.factor16_nonneg S ht hi hs

def factor234 : Polynomial := Stage144Coordinates.factor17
theorem factor234_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor234.eval phys := by
  exact Stage144Coordinates.factor17_nonneg S ht hi hs

def factor235 : Polynomial := Stage144Coordinates.factor18
theorem factor235_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor235.eval phys := by
  exact Stage144Coordinates.factor18_nonneg S ht hi hs

def factor236 : Polynomial := Stage144Coordinates.factor19
theorem factor236_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor236.eval phys := by
  exact Stage144Coordinates.factor19_nonneg S ht hi hs

def factor237 : Polynomial := Stage144Coordinates.factor20
theorem factor237_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor237.eval phys := by
  exact Stage144Coordinates.factor20_nonneg S ht hi hs

def factor238 : Polynomial := Stage144Coordinates.factor21
theorem factor238_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor238.eval phys := by
  exact Stage144Coordinates.factor21_nonneg S ht hi hs

def factor239 : Polynomial := Stage144Coordinates.factor22
theorem factor239_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor239.eval phys := by
  exact Stage144Coordinates.factor22_nonneg S ht hi hs

def factor240 : Polynomial := Stage144Coordinates.factor23
theorem factor240_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor240.eval phys := by
  exact Stage144Coordinates.factor23_nonneg S ht hi hs

def factor241 : Polynomial := Stage144Coordinates.factor24
theorem factor241_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor241.eval phys := by
  exact Stage144Coordinates.factor24_nonneg S ht hi hs

def factor242 : Polynomial := Stage144Coordinates.factor25
theorem factor242_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor242.eval phys := by
  exact Stage144Coordinates.factor25_nonneg S ht hi hs

def factor243 : Polynomial := Stage144Coordinates.factor26
theorem factor243_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor243.eval phys := by
  exact Stage144Coordinates.factor26_nonneg S ht hi hs

def factor244 : Polynomial := Stage144Coordinates.factor27
theorem factor244_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor244.eval phys := by
  exact Stage144Coordinates.factor27_nonneg S ht hi hs

def factor245 : Polynomial := Stage144Coordinates.factor28
theorem factor245_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor245.eval phys := by
  exact Stage144Coordinates.factor28_nonneg S ht hi hs

def factor246 : Polynomial := Stage144Coordinates.factor29
theorem factor246_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor246.eval phys := by
  exact Stage144Coordinates.factor29_nonneg S ht hi hs

def factor247 : Polynomial := Stage144Coordinates.factor30
theorem factor247_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor247.eval phys := by
  exact Stage144Coordinates.factor30_nonneg S ht hi hs

def factor248 : Polynomial := Stage144Coordinates.factor31
theorem factor248_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor248.eval phys := by
  exact Stage144Coordinates.factor31_nonneg S ht hi hs

def factor249 : Polynomial := Stage144Coordinates.factor32
theorem factor249_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor249.eval phys := by
  exact Stage144Coordinates.factor32_nonneg S ht hi hs

def factor250 : Polynomial := Stage144Coordinates.factor33
theorem factor250_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor250.eval phys := by
  exact Stage144Coordinates.factor33_nonneg S ht hi hs

def factor251 : Polynomial := Stage144Coordinates.factor34
theorem factor251_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor251.eval phys := by
  exact Stage144Coordinates.factor34_nonneg S ht hi hs

def factor252 : Polynomial := Stage144Coordinates.factor35
theorem factor252_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor252.eval phys := by
  exact Stage144Coordinates.factor35_nonneg S ht hi hs

def factor253 : Polynomial := Stage144Coordinates.factor36
theorem factor253_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor253.eval phys := by
  exact Stage144Coordinates.factor36_nonneg S ht hi hs

def factor254 : Polynomial := Stage144Coordinates.factor37
theorem factor254_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor254.eval phys := by
  exact Stage144Coordinates.factor37_nonneg S ht hi hs

def factor255 : Polynomial := Stage144Coordinates.factor38
theorem factor255_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor255.eval phys := by
  exact Stage144Coordinates.factor38_nonneg S ht hi hs

def factor256 : Polynomial := Stage144Coordinates.factor39
theorem factor256_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor256.eval phys := by
  exact Stage144Coordinates.factor39_nonneg S ht hi hs

def factor257 : Polynomial := Stage144Coordinates.factor40
theorem factor257_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor257.eval phys := by
  exact Stage144Coordinates.factor40_nonneg S ht hi hs

def factor258 : Polynomial := Stage144Coordinates.factor41
theorem factor258_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor258.eval phys := by
  exact Stage144Coordinates.factor41_nonneg S ht hi hs

def factor259 : Polynomial := Stage144Coordinates.factor42
theorem factor259_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor259.eval phys := by
  exact Stage144Coordinates.factor42_nonneg S ht hi hs

def factor260 : Polynomial := Stage144Coordinates.factor43
theorem factor260_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor260.eval phys := by
  exact Stage144Coordinates.factor43_nonneg S ht hi hs

def factor261 : Polynomial := Stage144Coordinates.factor44
theorem factor261_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor261.eval phys := by
  exact Stage144Coordinates.factor44_nonneg S ht hi hs

def factor262 : Polynomial := Stage144Coordinates.factor45
theorem factor262_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given)
    (hi : Box.Holds Stage144Coordinates.initial phys) (hf : Box.Holds Stage144Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context53.facts) : 0 ≤ factor262.eval phys := by
  exact Stage144Coordinates.factor45_nonneg S ht hi hs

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
    factor249,
    factor250,
    factor251,
    factor252,
    factor253,
    factor254,
    factor255,
    factor256,
    factor257,
    factor258,
    factor259,
    factor260,
    factor261,
    factor262]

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
    .physical 249,
    .physical 250,
    .physical 251,
    .physical 252,
    .physical 253,
    .physical 254,
    .physical 255,
    .physical 256,
    .physical 257,
    .physical 258,
    .physical 259,
    .physical 260,
    .physical 261,
    .physical 262], [(2532700,[0,28]),
    (335000,[0,200]),
    (2071600,[0,234]),
    (40420600,[1,155]),
    (500000,[1,212]),
    (1000600,[2,48]),
    (8424800,[2,54]),
    (1533600,[2,55]),
    (6289800,[2,61]),
    (4332400,[2,95]),
    (25891000,[2,126]),
    (3847500,[2,149]),
    (7568800,[2,173]),
    (28023400,[2,176]),
    (2178000,[2,185]),
    (487900,[2,200]),
    (140959400,[2,209]),
    (12660250,[2,246]),
    (1829000,[3,72]),
    (124900,[4,75]),
    (36462000,[4,126]),
    (16600,[4,140]),
    (502100,[4,142]),
    (59600,[4,151]),
    (57242100,[4,157]),
    (16723400,[4,182]),
    (3147600,[4,239]),
    (3016400,[5,107]),
    (35384800,[5,120]),
    (14488200,[6,29]),
    (25344100,[6,50]),
    (7150800,[6,51]),
    (6347600,[6,61]),
    (3991800,[6,67]),
    (2693700,[6,86]),
    (337900,[6,97]),
    (8451000,[6,126]),
    (2281100,[6,130]),
    (27485200,[6,133]),
    (1368400,[6,135]),
    (13194800,[6,141]),
    (43300,[6,147]),
    (1119900,[6,151]),
    (73000,[6,164]),
    (815900,[6,167]),
    (1570500,[6,171]),
    (10365100,[6,174]),
    (47956100,[6,202]),
    (70335900,[6,210]),
    (302700,[6,226]),
    (89300,[6,230]),
    (5204600,[6,233]),
    (3978100,[6,236]),
    (16626900,[6,237]),
    (6006100,[6,238]),
    (34805800,[6,241]),
    (84400,[7,44]),
    (12842600,[7,52]),
    (25631400,[7,54]),
    (462800,[7,101]),
    (3358000,[7,126]),
    (7696700,[7,140]),
    (11271400,[7,149]),
    (1671400,[7,176]),
    (1686600,[7,177]),
    (10540800,[7,205]),
    (4403100,[7,236]),
    (5138200,[7,238]),
    (175500,[8,155]),
    (1731900,[8,165]),
    (6175400,[8,228]),
    (7178600,[9,55]),
    (1890300,[9,95]),
    (14456300,[9,120]),
    (36254100,[9,142]),
    (1449600,[9,163]),
    (53858400,[9,173]),
    (337900,[10,63]),
    (4585600,[11,72]),
    (5105900,[11,155]),
    (23107200,[12,48]),
    (20839300,[12,120]),
    (95200,[13,165]),
    (36760300,[14,94]),
    (25257200,[15,107]),
    (4474800,[15,207]),
    (17179800,[16,72]),
    (35391900,[17,98]),
    (35126500,[17,100]),
    (16341800,[17,142]),
    (243757300,[17,155]),
    (8381200,[17,191]),
    (755200,[17,216]),
    (9837900,[18,165]),
    (20467200,[19,142]),
    (5929100,[20,27]),
    (2041500,[20,72]),
    (25451700,[20,165]),
    (8461800,[21,27]),
    (3172800,[22,72]),
    (2532700,[23,48]),
    (344000,[23,155]),
    (2852700,[24,207]),
    (13743500,[25,63]),
    (682900,[25,182]),
    (6882700,[26,55]),
    (18757900,[26,63]),
    (13937000,[26,182]),
    (8500,[27,31]),
    (2476300,[27,42]),
    (11871000,[27,56]),
    (51567300,[27,58]),
    (1202800,[27,60]),
    (29694800,[27,64]),
    (25101500,[27,82]),
    (14722300,[27,117]),
    (232210000,[27,132]),
    (36702900,[27,134]),
    (20822100,[27,156]),
    (796200,[27,158]),
    (4628300,[27,163]),
    (16799100,[27,173]),
    (25340300,[27,179]),
    (1671400,[27,183]),
    (1686600,[27,185]),
    (154881000,[27,193]),
    (3919200,[27,196]),
    (28706800,[27,206]),
    (9514800,[27,207]),
    (28300,[27,209]),
    (2649800,[27,213]),
    (532000,[27,215]),
    (22516000,[27,220]),
    (2532800,[27,227]),
    (12428300,[27,231]),
    (3810000,[27,235]),
    (1800500,[28,203]),
    (7541000,[28,228]),
    (2737100,[28,234]),
    (1218600,[29,120]),
    (4353500,[29,165]),
    (22917300,[29,182]),
    (2821300,[30,48]),
    (5105900,[30,142]),
    (914700,[31,107]),
    (9969000,[31,120]),
    (15300,[32,41]),
    (15300,[32,44]),
    (1022100,[32,66]),
    (273500,[32,88]),
    (1753800,[32,95]),
    (6758200,[32,101]),
    (502100,[32,119]),
    (188300,[32,143]),
    (360200,[32,177]),
    (5283100,[32,184]),
    (6201900,[32,196]),
    (17317800,[32,202]),
    (36483100,[32,203]),
    (494000,[32,210]),
    (502100,[32,228]),
    (502100,[32,233]),
    (789300,[32,236]),
    (1917800,[32,238]),
    (4981110,[32,247]),
    (15300,[33,52]),
    (11360100,[33,155]),
    (1168300,[33,239]),
    (36010100,[34,72]),
    (1890300,[34,94]),
    (3664300,[34,182]),
    (1423600,[35,101]),
    (16600,[35,142]),
    (16600,[35,173]),
    (344000,[35,186]),
    (15300,[36,48]),
    (5609800,[36,207]),
    (15313900,[37,63]),
    (8675400,[37,107]),
    (22917300,[37,157]),
    (344300,[38,72]),
    (4143700,[38,182]),
    (1185900,[38,239]),
    (3444100,[39,107]),
    (601400,[39,157]),
    (46864100,[40,52]),
    (10558700,[40,239]),
    (17935400,[41,63]),
    (24098500,[41,155]),
    (22311900,[42,212]),
    (18461400,[43,55]),
    (22803400,[44,48]),
    (48702700,[44,206]),
    (16643500,[44,207]),
    (17517700,[45,63]),
    (867500,[46,206]),
    (539800,[46,238]),
    (23081300,[47,107]),
    (4761900,[47,155]),
    (135382900,[48,58]),
    (76967200,[48,64]),
    (19242600,[48,66]),
    (7150800,[48,70]),
    (39933000,[48,84]),
    (236188300,[48,109]),
    (11850000,[48,110]),
    (1845100,[48,124]),
    (8693700,[48,132]),
    (12074500,[48,137]),
    (7964900,[48,145]),
    (3366700,[48,148]),
    (7964900,[48,162]),
    (8693700,[48,169]),
    (18058100,[48,173]),
    (70854000,[48,193]),
    (47641100,[48,209]),
    (313700,[48,212]),
    (2716300,[48,213]),
    (1412900,[48,216]),
    (22000,[48,219]),
    (1901800,[48,220]),
    (3802600,[48,226]),
    (11276100,[48,229]),
    (5726900,[48,230]),
    (13107300,[48,231]),
    (3439900,[48,235]),
    (247131600,[49,107]),
    (3358000,[49,120]),
    (31115900,[50,107]),
    (8693700,[51,107]),
    (752400,[51,165]),
    (37029700,[52,80]),
    (16658500,[52,138]),
    (5105900,[52,148]),
    (4371100,[52,159]),
    (47641100,[52,201]),
    (494000,[52,235]),
    (4745100,[53,182]),
    (344000,[54,159]),
    (44000,[54,194]),
    (23530100,[55,60]),
    (10513900,[55,61]),
    (12602600,[55,68]),
    (3169100,[55,81]),
    (3340700,[55,121]),
    (3917900,[55,122]),
    (18627800,[55,127]),
    (311800,[55,136]),
    (750700,[55,144]),
    (22917300,[55,147]),
    (601400,[55,149]),
    (5465800,[55,150]),
    (5283100,[55,161]),
    (5105900,[55,178]),
    (28246600,[55,200]),
    (66500,[55,202]),
    (82798700,[55,223]),
    (792700,[55,230]),
    (20323400,[55,232]),
    (302200,[55,239]),
    (3415200,[55,243]),
    (28106200,[56,120]),
    (494800,[57,63]),
    (12469200,[59,157]),
    (41844500,[59,212]),
    (36795300,[61,163]),
    (20136500,[61,173]),
    (5108700,[61,191]),
    (108300,[61,197]),
    (14119400,[61,216]),
    (16577200,[62,107]),
    (1932900,[63,73]),
    (338900,[63,76]),
    (792400,[63,109]),
    (22169800,[63,114]),
    (21703100,[63,118]),
    (20910700,[63,123]),
    (19523300,[63,141]),
    (2314400,[63,149]),
    (19808300,[63,152]),
    (1438200,[63,158]),
    (1400000,[63,168]),
    (16442800,[63,176]),
    (10281300,[63,204]),
    (218800,[63,208]),
    (24136500,[63,211]),
    (2830600,[63,214]),
    (10712800,[63,216]),
    (982500,[63,217]),
    (1739300,[63,220]),
    (34065800,[63,221]),
    (37290100,[63,222]),
    (691300,[63,223]),
    (28100,[63,230]),
    (7223700,[63,232]),
    (1272600,[63,236]),
    (4502700,[63,237]),
    (126560600,[63,242]),
    (13021900,[64,155]),
    (18114500,[64,165]),
    (378900,[65,107]),
    (18127800,[65,179]),
    (344000,[67,179]),
    (24362900,[67,212]),
    (792300,[68,107]),
    (4519700,[68,155]),
    (44300,[69,111]),
    (5090300,[69,147]),
    (93733900,[69,157]),
    (28315400,[69,196]),
    (10284100,[69,200]),
    (546700,[70,94]),
    (18093100,[70,107]),
    (874200,[70,142]),
    (6685500,[71,95]),
    (89300,[71,111]),
    (61493700,[71,113]),
    (33754600,[71,156]),
    (2281600,[71,191]),
    (6267200,[72,74]),
    (5132300,[72,98]),
    (1511500,[72,100]),
    (10377500,[72,111]),
    (13317300,[72,116]),
    (17258100,[72,122]),
    (36061300,[72,123]),
    (3297500,[72,132]),
    (574300,[72,134]),
    (2087000,[72,145]),
    (1681600,[72,155]),
    (6822700,[72,156]),
    (25598500,[72,170]),
    (38563700,[72,172]),
    (6916400,[72,174]),
    (16604700,[72,181]),
    (1671400,[72,183]),
    (1686600,[72,185]),
    (21065900,[72,205]),
    (3626900,[72,207]),
    (31600,[72,209]),
    (24900,[72,212]),
    (1516800,[72,214]),
    (112349800,[72,220]),
    (211600,[72,223]),
    (11666400,[72,225]),
    (590200,[72,227]),
    (7744600,[72,229]),
    (18313800,[72,232]),
    (2800,[72,238]),
    (18127800,[75,163]),
    (3302300,[75,165]),
    (6766700,[75,216]),
    (203200,[75,228]),
    (289200,[75,233]),
    (75472400,[76,142]),
    (92622900,[77,140]),
    (7816500,[77,163]),
    (116300,[77,173]),
    (3948700,[78,234]),
    (574300,[78,239]),
    (5597900,[79,196]),
    (1532400,[79,238]),
    (396200,[79,239]),
    (22762700,[80,155]),
    (2453200,[81,142]),
    (1819100,[83,182]),
    (12404900,[84,107]),
    (13551200,[84,120]),
    (33468800,[85,149]),
    (14631200,[86,120]),
    (2133900,[86,155]),
    (24586000,[87,107]),
    (5385900,[87,239]),
    (30593300,[88,155]),
    (10577200,[89,142]),
    (208700,[90,94]),
    (23402100,[91,107]),
    (38362700,[91,142]),
    (116300,[92,182]),
    (116300,[93,165]),
    (37437100,[94,115]),
    (3358000,[94,121]),
    (13357100,[94,137]),
    (23842900,[94,139]),
    (47254400,[94,172]),
    (3831900,[94,180]),
    (1261200,[94,205]),
    (6430600,[94,208]),
    (17596300,[94,216]),
    (777800,[94,217]),
    (676800,[94,220]),
    (55546800,[94,221]),
    (54231600,[94,222]),
    (13152800,[94,225]),
    (736400,[94,233]),
    (12694300,[95,136]),
    (12694300,[95,140]),
    (4091400,[95,163]),
    (1034700,[95,189]),
    (2261600,[95,196]),
    (40944700,[96,155]),
    (18277600,[97,120]),
    (4203600,[97,165]),
    (4721500,[98,207]),
    (344000,[99,120]),
    (574000,[101,126]),
    (18127800,[101,140]),
    (13221600,[101,207]),
    (296000,[102,142]),
    (312600,[103,165]),
    (33700,[103,191]),
    (2328200,[104,142]),
    (216900,[105,182]),
    (88305800,[105,191]),
    (4793400,[106,228]),
    (5620100,[107,116]),
    (316300,[107,122]),
    (344000,[107,130]),
    (287400,[107,152]),
    (6152600,[107,154]),
    (8079400,[107,160]),
    (3073500,[107,162]),
    (7964900,[107,169]),
    (2757200,[107,175]),
    (20497100,[107,204]),
    (47989500,[107,209]),
    (2776900,[107,213]),
    (2686000,[107,215]),
    (19982100,[107,220]),
    (10399900,[107,221]),
    (22083800,[107,222]),
    (22019500,[107,224]),
    (3961500,[107,225]),
    (377800,[107,229]),
    (2965300,[107,235]),
    (76195700,[107,242]),
    (18127800,[108,182]),
    (356900,[111,165]),
    (859000,[112,142]),
    (142704400,[112,182]),
    (951700,[112,212]),
    (15006000,[113,216]),
    (2453200,[114,142]),
    (24422300,[114,155]),
    (11771500,[114,182]),
    (16658500,[115,155]),
    (9180500,[115,212]),
    (4500,[115,228]),
    (4789500,[117,155]),
    (2500,[117,239]),
    (1662900,[118,196]),
    (142304100,[119,182]),
    (11223500,[119,207]),
    (720300,[119,239]),
    (12428100,[120,192]),
    (89300,[120,200]),
    (15800,[120,206]),
    (10757400,[120,208]),
    (5013100,[120,213]),
    (69871000,[120,223]),
    (18524700,[120,224]),
    (177500,[120,226]),
    (5637900,[120,233]),
    (20020900,[120,237]),
    (14833300,[121,142]),
    (316300,[123,155]),
    (136101800,[123,165]),
    (279900,[125,142]),
    (136004100,[125,163]),
    (146844000,[125,173]),
    (16659000,[126,139]),
    (18058000,[126,140]),
    (25322000,[126,163]),
    (2716000,[126,214]),
    (20131000,[126,228]),
    (5936000,[126,238]),
    (5936000,[126,239]),
    (259500,[128,165]),
    (12469200,[129,142]),
    (18127800,[131,157]),
    (1462600,[133,140]),
    (4260000,[133,142]),
    (4539900,[133,157]),
    (13486800,[133,212]),
    (142304100,[135,165]),
    (376400,[135,239]),
    (2357600,[136,210]),
    (11300,[140,191]),
    (2979100,[140,195]),
    (338600,[140,203]),
    (2185900,[140,207]),
    (287400,[140,238]),
    (14503900,[142,152]),
    (14646900,[142,175]),
    (3755100,[142,183]),
    (279900,[142,188]),
    (22404800,[142,194]),
    (8431700,[142,211]),
    (445300,[142,217]),
    (17164000,[142,219]),
    (31464000,[142,221]),
    (30038300,[142,222]),
    (5084100,[142,223]),
    (8845700,[142,230]),
    (8764300,[142,237]),
    (6094300,[142,238]),
    (5554400,[142,242]),
    (829700,[142,243]),
    (4410900,[146,212]),
    (92836300,[147,191]),
    (2387600,[147,197]),
    (18600,[148,149]),
    (48792400,[148,206]),
    (4595500,[149,170]),
    (12294500,[150,228]),
    (3774800,[150,234]),
    (2477800,[153,155]),
    (10119500,[155,159]),
    (44908300,[155,192]),
    (2201500,[155,196]),
    (6422300,[155,200]),
    (12808700,[155,203]),
    (4721500,[155,208]),
    (11450300,[155,216]),
    (488500,[155,233]),
    (205200,[156,173]),
    (1423600,[156,228]),
    (1407000,[156,233]),
    (279900,[157,165]),
    (23233700,[157,179]),
    (60332200,[157,191]),
    (461900,[157,197]),
    (1168300,[159,238]),
    (4789500,[163,187]),
    (7082300,[163,195]),
    (1100,[163,202]),
    (974000,[163,203]),
    (119200,[163,206]),
    (329900,[163,230]),
    (484800,[163,238]),
    (2100,[164,228]),
    (4745100,[165,187]),
    (4924400,[165,202]),
    (341700,[165,206]),
    (303500,[165,208]),
    (5930700,[165,211]),
    (3140000,[165,218]),
    (24887200,[165,220]),
    (37200,[165,222]),
    (461900,[165,229]),
    (124700,[165,230]),
    (1267000,[165,237]),
    (3662400,[165,239]),
    (1845100,[166,182]),
    (1412900,[171,203]),
    (466700,[171,234]),
    (16600,[171,235]),
    (6041800,[173,189]),
    (18958900,[173,195]),
    (17916600,[173,203]),
    (1414400,[173,207]),
    (50700,[173,230]),
    (13665400,[176,207]),
    (5930700,[179,216]),
    (66500,[182,202]),
    (461900,[182,217]),
    (41751200,[182,221]),
    (14135400,[182,222]),
    (22466500,[182,223]),
    (6587200,[182,232]),
    (678500,[182,239]),
    (3094900,[182,243]),
    (5573800,[186,207]),
    (741900,[186,238]),
    (741900,[186,239]),
    (14134600,[190,228]),
    (13892900,[191,212]),
    (3131700,[191,238]),
    (133300,[194,206]),
    (150658400,[194,207]),
    (66700,[194,233]),
    (87161700,[195,206]),
    (13465400,[196,197]),
    (1140000,[196,207]),
    (100430400,[196,210]),
    (18611000,[196,228]),
    (118134600,[198,212]),
    (2173600,[199,239]),
    (37100,[200,212]),
    (42864800,[200,228]),
    (1900,[202,206]),
    (2161600,[203,206]),
    (1700,[203,212]),
    (49400,[203,216]),
    (32293600,[204,228]),
    (1136900,[206,207]),
    (35774600,[206,226]),
    (1710900,[206,234]),
    (296200,[206,235]),
    (1272600,[206,239]),
    (16989000,[206,244]),
    (510900,[207,212]),
    (2677100,[207,216]),
    (2177400,[207,227]),
    (4721500,[207,238]),
    (4721500,[207,239]),
    (932700,[207,245]),
    (24483100,[208,228]),
    (3372200,[209,212]),
    (18904600,[210,216]),
    (11400,[210,228]),
    (19800,[210,233]),
    (1617100,[210,239]),
    (425100,[212,233]),
    (1591300,[212,236]),
    (551500,[212,240]),
    (3372160,[212,245]),
    (9844800,[213,234]),
    (24089300,[216,228]),
    (2684500,[216,230]),
    (14288200,[216,235]),
    (146800,[228,233]),
    (8873700,[230,239]),
    (296000,[233,233]),
    (5799500,[234,234]),
    (34091000,[239,240]),
    (501960,[239,245]),
    (298600,[244,245]),
    (451400,[212,248]),
    (7400,[212,249]),
    (1201200,[197,250]),
    (217722600,[206,250]),
    (2042000,[212,251]),
    (1381200,[207,252]),
    (1603000,[212,252]),
    (4067300,[207,253]),
    (8567100,[212,254]),
    (13835300,[212,255]),
    (713200,[191,256]),
    (45337200,[206,257]),
    (31240200,[212,258]),
    (6084000,[212,259]),
    (6743000,[212,260]),
    (2556900,[191,261]),
    (5582600,[196,262])]⟩

theorem combination_checked : combination.check factors Stage144Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context53.given) : False := by
  have hi := Stage144Coordinates.initial_holds S ht hg
  have hf := Stage144Coordinates.final_holds S ht hg
  have hs := Context53.facts_hold S ht hg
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
    factor249_nonneg S ht hg hi hf hs,
    factor250_nonneg S ht hg hi hf hs,
    factor251_nonneg S ht hg hi hf hs,
    factor252_nonneg S ht hg hi hf hs,
    factor253_nonneg S ht hg hi hf hs,
    factor254_nonneg S ht hg hi hf hs,
    factor255_nonneg S ht hg hi hf hs,
    factor256_nonneg S ht hg hi hf hs,
    factor257_nonneg S ht hg hi hf hs,
    factor258_nonneg S ht hg hi hf hs,
    factor259_nonneg S ht hg hi hf hs,
    factor260_nonneg S ht hg hi hf hs,
    factor261_nonneg S ht hg hi hf hs,
    factor262_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage144Weighted
