module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage161Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage161Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 161 of the triangular catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage161Weighted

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

theorem earlier161 (hg : AllHold (SFact.Holds W) Context57.given) :
    AllHold (SFact.Holds W) Context57.given := by
  have he : Context57.given.all (Context57.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage161Areas.bound0 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((57516605271/125000000000),[]),
    ((1),[0,1]),
    ((-1),[0,2])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage161Areas.bound1 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage161Areas.bound2 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor2,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor3 : Polynomial := [((325951057/500000000),[]),
    ((-1),[1,3]),
    ((1),[0,1]),
    ((-1),[0])]
theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage161Areas.bound3 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage161Areas.bound4 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((57301939859/125000000000),[]),
    ((-1),[1]),
    ((1),[0,1]),
    ((-1),[0,4])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage161Areas.bound5 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor5,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor6 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage161Areas.bound6 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor6,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor7 : Polynomial := [((7609247/25000000),[]),
    ((-1),[1,5]),
    ((1),[0,1])]
theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage161Areas.bound7 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage161Areas.bound8 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((86392724291/250000000000),[]),
    ((-1),[1,7]),
    ((1),[0,1]),
    ((-1),[0,6])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage161Areas.bound9 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8]),
    ((-63161/500000),[])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage161Areas.bound10 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((151383340693/250000000000),[]),
    ((-1),[1,9]),
    ((1),[0,1]),
    ((-1),[0,8])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage161Areas.bound11 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10]),
    ((-279/1000),[])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage161Areas.bound12 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0]),
    ((-304899/1000000),[])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage161Areas.bound16 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((1240599377/1562500000),[]),
    ((-1),[2]),
    ((1),[0,2]),
    ((-1),[0,4])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage161Areas.bound19 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-306273/1000000),[])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage161Areas.bound20 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((145447813/200000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage161Areas.bound21 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage161Areas.bound22 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage161Areas.bound24 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10]),
    ((-279/1000),[])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage161Areas.bound26 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((938984281/1000000000),[]),
    ((-1),[2,11]),
    ((1),[0,2]),
    ((-1),[0,10])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage161Areas.bound27 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((-39661734657/250000000000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage161Areas.bound31 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((21803/25000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage161Areas.bound33 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage161Areas.bound34 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-309859/1000000),[])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage161Areas.bound36 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((279909/500000),[]),
    ((1),[9]),
    ((-1),[0]),
    ((-1),[3,8]),
    ((1),[0,8])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage161Areas.bound37 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((140683831857/200000000000),[]),
    ((-1),[11]),
    ((1),[0]),
    ((1),[3,10]),
    ((-1),[0,10])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage161Areas.bound39 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((645297607519/1000000000000),[]),
    ((-1),[13]),
    ((1),[0]),
    ((1),[3,12]),
    ((-1),[0,12])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage161Areas.bound41 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage161Areas.bound42 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((11379661593/25000000000),[]),
    ((-1),[4,5]),
    ((1),[0,4])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage161Areas.bound43 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((-1),[4,7]),
    ((1),[0,4]),
    ((1),[6]),
    ((-1),[0,6]),
    ((-93/1000),[])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage161Areas.bound44 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((11889561567/25000000000),[]),
    ((1),[4,7]),
    ((-1),[0,4]),
    ((-1),[6]),
    ((1),[0,6])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage161Areas.bound45 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((21803/25000),[]),
    ((1),[4,9]),
    ((-1),[0,4]),
    ((-1),[8]),
    ((1),[0,8])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage161Areas.bound47 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-93/1000),[])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage161Areas.bound48 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((8080504253/10000000000),[]),
    ((1),[4,11]),
    ((-1),[0,4]),
    ((-1),[10]),
    ((1),[0,10])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage161Areas.bound49 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-93/1000),[])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage161Areas.bound50 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-120273/1000000),[])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage161Areas.bound52 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((12137490267/25000000000),[]),
    ((-1),[5,6]),
    ((1),[0,6])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage161Areas.bound53 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((1),[5,8]),
    ((-1),[0,8]),
    ((-306273/1000000),[])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage161Areas.bound54 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((21803/25000),[]),
    ((-1),[5,8]),
    ((1),[0,8])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage161Areas.bound55 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((21803/25000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage161Areas.bound57 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((4582140283/6250000000),[]),
    ((-1),[5,12]),
    ((1),[0,12])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage161Areas.bound59 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor41,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor42 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]
theorem factor42_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage161Areas.bound60 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor42,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor43 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-93/1000),[])]
theorem factor43_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage161Areas.bound62 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((35931/62500),[]),
    ((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage161Areas.bound63 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((21803/25000),[]),
    ((-1),[8,11]),
    ((1),[0,8]),
    ((1),[9,10]),
    ((-1),[0,10])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage161Areas.bound67 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((1),[2,3]),
    ((-1),[1,3]),
    ((-93/1000),[])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage161Areas.bound70 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((250060402911/500000000000),[]),
    ((-1),[2,3]),
    ((1),[1,3])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage161Areas.bound71 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((1),[2]),
    ((-1),[1]),
    ((-301201/1000000),[])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage161Areas.bound72 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((727239/1000000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage161Areas.bound73 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((1),[2,5]),
    ((-1),[1,5]),
    ((-301201/1000000),[])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage161Areas.bound74 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((727239/1000000),[]),
    ((-1),[2,5]),
    ((1),[1,5])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage161Areas.bound75 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-115201/1000000),[])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage161Areas.bound76 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((414761128197/1000000000000),[]),
    ((-1),[2,7]),
    ((1),[1,7])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage161Areas.bound77 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage161Areas.bound78 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((1),[2,11]),
    ((-1),[1,11]),
    ((-93/1000),[])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage161Areas.bound80 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((727239/1000000),[]),
    ((-1),[2,11]),
    ((1),[1,11])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage161Areas.bound81 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((-26659/250000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage161Areas.bound85 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-279/1000),[])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage161Areas.bound86 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((120837170491/125000000000),[]),
    ((-1),[5]),
    ((1),[1,5]),
    ((-1),[1,3])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage161Areas.bound87 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-93/1000),[])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage161Areas.bound88 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((209929/500000),[]),
    ((-1),[7]),
    ((1),[1,7]),
    ((1),[3,6]),
    ((-1),[1,3])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage161Areas.bound89 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((-1),[9]),
    ((1),[1,9]),
    ((1),[3,8]),
    ((-1),[1,3]),
    ((-93/1000),[])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage161Areas.bound90 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((62515155969/125000000000),[]),
    ((1),[9]),
    ((-1),[1,9]),
    ((-1),[3,8]),
    ((1),[1,3])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage161Areas.bound91 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((694294634193/1000000000000),[]),
    ((-1),[11]),
    ((1),[1,11]),
    ((1),[3,10]),
    ((-1),[1,3])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage161Areas.bound93 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage161Areas.bound96 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((521931/1000000),[]),
    ((-1),[4,5]),
    ((1),[1,5]),
    ((-1),[1])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage161Areas.bound97 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage161Areas.bound98 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((450053/1000000),[]),
    ((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage161Areas.bound99 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((-1),[4,9]),
    ((1),[1,9]),
    ((1),[8]),
    ((-1),[1]),
    ((-306273/1000000),[])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage161Areas.bound100 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage161Areas.bound101 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((223341/250000),[]),
    ((1),[4,11]),
    ((-1),[1,11]),
    ((-1),[10]),
    ((1),[1])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage161Areas.bound103 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage161Areas.bound106 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage161Areas.bound108 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-312367/1000000),[])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage161Areas.bound110 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((-1),[6,9]),
    ((1),[1,9]),
    ((1),[7,8]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage161Areas.bound114 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((121857/250000),[]),
    ((1),[6,9]),
    ((-1),[1,9]),
    ((-1),[7,8]),
    ((1),[1,7])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage161Areas.bound115 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage161Areas.bound116 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((238359/500000),[]),
    ((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage161Areas.bound117 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9]),
    ((-93/1000),[])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage161Areas.bound118 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((215591/250000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage161Areas.bound122 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage161Areas.bound124 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage161Areas.bound125 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((1),[7]),
    ((-1),[2,7]),
    ((-1),[3,6]),
    ((1),[2,3]),
    ((-118899/1000000),[])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage161Areas.bound126 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage161Areas.bound128 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((32049300591/125000000000),[]),
    ((1),[9]),
    ((-1),[2,9]),
    ((-1),[3,8]),
    ((1),[2,3])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage161Areas.bound129 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage161Areas.bound130 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage161Areas.bound134 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage161Areas.bound135 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage161Areas.bound136 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((122967/250000),[]),
    ((-1),[4,7]),
    ((1),[2,7]),
    ((1),[6]),
    ((-1),[2])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage161Areas.bound137 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((-1),[4,9]),
    ((1),[2,9]),
    ((1),[8]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage161Areas.bound138 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((77811876219/125000000000),[]),
    ((1),[4,9]),
    ((-1),[2,9]),
    ((-1),[8]),
    ((1),[2])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage161Areas.bound139 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-158941/1000000),[])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage161Areas.bound140 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((223341/250000),[]),
    ((1),[4,11]),
    ((-1),[2,11]),
    ((-1),[10]),
    ((1),[2])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage161Areas.bound141 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage161Areas.bound142 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage161Areas.bound144 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((45005269/100000000),[]),
    ((1),[2,7]),
    ((1),[5,6]),
    ((-1),[2,5])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage161Areas.bound145 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((1),[2,9]),
    ((1),[5,8]),
    ((-1),[2,5]),
    ((-93/1000),[])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage161Areas.bound146 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((165696562339/250000000000),[]),
    ((-1),[2,9]),
    ((-1),[5,8]),
    ((1),[2,5])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage161Areas.bound147 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-93989/1000000),[])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage161Areas.bound148 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((1),[]),
    ((-1),[2,11]),
    ((-1),[5,10]),
    ((1),[2,5])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage161Areas.bound149 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((1960553459/2500000000),[]),
    ((-1),[2,13]),
    ((-1),[5,12]),
    ((1),[2,5])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage161Areas.bound151 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((-1),[6,9]),
    ((1),[2,9]),
    ((1),[7,8]),
    ((-1),[2,7]),
    ((-93/1000),[])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage161Areas.bound152 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor103,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor104 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-93/1000),[])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage161Areas.bound154 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((596107/1000000),[]),
    ((1),[6,11]),
    ((-1),[2,11]),
    ((-1),[7,10]),
    ((1),[2,7])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage161Areas.bound155 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor105,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor106 : Polynomial := [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage161Areas.bound158 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((11313384903/25000000000),[]),
    ((-1),[8,11]),
    ((1),[2,11]),
    ((1),[9,10]),
    ((-1),[2,9])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage161Areas.bound159 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((1),[4,5]),
    ((-1),[3,4]),
    ((-1),[5]),
    ((907/1000),[])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage161Areas.bound162 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((-528069878951/1000000000000),[]),
    ((-1),[4,5]),
    ((1),[3,4]),
    ((1),[5])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage161Areas.bound163 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor109,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor110 : Polynomial := [((-342777/1000000),[]),
    ((-1),[4,7]),
    ((1),[3,4]),
    ((1),[7]),
    ((1),[6]),
    ((-1),[3,6])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage161Areas.bound165 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((1),[4,9]),
    ((-1),[3,4]),
    ((-1),[9]),
    ((-1),[8]),
    ((860397/1000000),[]),
    ((1),[3,8])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage161Areas.bound166 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor111,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor112 : Polynomial := [((-212838366977/500000000000),[]),
    ((-1),[4,9]),
    ((1),[3,4]),
    ((1),[9]),
    ((1),[8]),
    ((-1),[3,8])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage161Areas.bound167 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage161Areas.bound168 S ht (earlier161 hg)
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
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage161Areas.bound170 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((137537/200000),[]),
    ((1),[7]),
    ((1),[5,6]),
    ((-1),[5]),
    ((-1),[3,6])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage161Areas.bound173 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((317010009147/500000000000),[]),
    ((1),[9]),
    ((1),[5,8]),
    ((-1),[5]),
    ((-1),[3,8])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage161Areas.bound175 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10]),
    ((-107529/1000000),[])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage161Areas.bound176 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((583597/1000000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage161Areas.bound177 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((110568696219/250000000000),[]),
    ((-1),[13]),
    ((-1),[5,12]),
    ((1),[5]),
    ((1),[3,12])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage161Areas.bound179 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((186909/500000),[]),
    ((-1),[6,9]),
    ((1),[3,6]),
    ((1),[9]),
    ((1),[7,8]),
    ((-1),[7]),
    ((-1),[3,8])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage161Areas.bound181 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage161Areas.bound186 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage161Areas.bound190 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor122,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor123 : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6]),
    ((-93/1000),[])]
theorem factor123_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage161Areas.bound192 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((311259609481/500000000000),[]),
    ((1),[4,9]),
    ((1),[5,8]),
    ((-1),[4,5]),
    ((-1),[8])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage161Areas.bound195 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage161Areas.bound196 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((85405823543/250000000000),[]),
    ((1),[4,11]),
    ((1),[5,10]),
    ((-1),[4,5]),
    ((-1),[10])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor126.eval phys := by
  have he := Stage161Areas.bound197 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor126,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor127 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor127.eval phys := by
  have he := Stage161Areas.bound198 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor127,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor128 : Polynomial := [((4869503823/6250000000),[]),
    ((-1),[8,11]),
    ((1),[8]),
    ((1),[4,11]),
    ((1),[9,10]),
    ((-1),[4,9]),
    ((-1),[10])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor128.eval phys := by
  have he := Stage161Areas.bound207 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor128,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor129 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor129.eval phys := by
  have he := Stage161Areas.bound210 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor129,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor130 : Polynomial := [((1),[6,9]),
    ((-1),[5,6]),
    ((-1),[7,8]),
    ((1),[5,8]),
    ((-93/1000),[])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor130.eval phys := by
  have he := Stage161Areas.bound212 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor130,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor131 : Polynomial := [((141727/250000),[]),
    ((-1),[6,9]),
    ((1),[5,6]),
    ((1),[7,8]),
    ((-1),[5,8])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor131.eval phys := by
  have he := Stage161Areas.bound213 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor131,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor132 : Polynomial := [((21803/25000),[]),
    ((-1),[8,11]),
    ((1),[5,8]),
    ((1),[9,10]),
    ((-1),[5,10])]
theorem factor132_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor132.eval phys := by
  have he := Stage161Areas.bound219 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor132,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor133 : Polynomial := [((141727/250000),[]),
    ((-1),[8,11]),
    ((1),[7,8]),
    ((1),[6,11]),
    ((1),[9,10]),
    ((-1),[6,9]),
    ((-1),[7,10])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor133.eval phys := by
  have he := Stage161Areas.bound223 S ht (earlier161 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor133,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor134 : Polynomial := [((1),[0]),
    ((-3197/25000),[])]
theorem factor134_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor134.eval phys := by
  have he : (((3197/25000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor134,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor135 : Polynomial := [((79089/125000),[]),
    ((-1),[0])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor135.eval phys := by
  have he : phys 0 ≤ (((79089/125000) : ℚ) : ℝ) := (hf 0).2
  norm_num [factor135,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor136 : Polynomial := [((1),[1]),
    ((-26659/250000),[])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor136.eval phys := by
  have he : (((26659/250000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor136,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor137 : Polynomial := [((1),[2]),
    ((-135501/250000),[])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor137.eval phys := by
  have he : (((135501/250000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor137,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor138 : Polynomial := [((6671/8000),[]),
    ((-1),[2])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor138.eval phys := by
  have he : phys 2 ≤ (((6671/8000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor138,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor139 : Polynomial := [((1),[3]),
    ((-416403/1000000),[])]
theorem factor139_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor139.eval phys := by
  have he : (((416403/1000000) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor139,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor140 : Polynomial := [((343849/500000),[]),
    ((-1),[3])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor140.eval phys := by
  have he : phys 3 ≤ (((343849/500000) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor140,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor141 : Polynomial := [((1),[4]),
    ((-26659/250000),[])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor141.eval phys := by
  have he : (((26659/250000) : ℚ) : ℝ) ≤ phys 4 := (hf 4).1
  norm_num [factor141,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor142 : Polynomial := [((521931/1000000),[]),
    ((-1),[4])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor142.eval phys := by
  have he : phys 4 ≤ (((521931/1000000) : ℚ) : ℝ) := (hf 4).2
  norm_num [factor142,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor143 : Polynomial := [((1),[5]),
    ((-324991/500000),[])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor143.eval phys := by
  have he : (((324991/500000) : ℚ) : ℝ) ≤ phys 5 := (hf 5).1
  norm_num [factor143,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor144 : Polynomial := [((1),[]),
    ((-1),[5])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor144.eval phys := by
  have he : phys 5 ≤ (((1) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor144,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor145 : Polynomial := [((1),[6]),
    ((-49909/250000),[])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor145.eval phys := by
  have he : (((49909/250000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor145,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor146 : Polynomial := [((556689/1000000),[]),
    ((-1),[6])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor146.eval phys := by
  have he : phys 6 ≤ (((556689/1000000) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor146,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor147 : Polynomial := [((1),[7]),
    ((-2761/12500),[])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor147.eval phys := by
  have he : (((2761/12500) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor147,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor148 : Polynomial := [((570323/1000000),[]),
    ((-1),[7])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor148.eval phys := by
  have he : phys 7 ≤ (((570323/1000000) : ℚ) : ℝ) := (hf 7).2
  norm_num [factor148,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor149 : Polynomial := [((1),[8]),
    ((-762403/1000000),[])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor149.eval phys := by
  have he : (((762403/1000000) : ℚ) : ℝ) ≤ phys 8 := (hf 8).1
  norm_num [factor149,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor150 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor150.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor150,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor151 : Polynomial := [((1),[9]),
    ((-3197/25000),[])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor151.eval phys := by
  have he : (((3197/25000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor151,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor152 : Polynomial := [((377839/1000000),[]),
    ((-1),[9])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor152.eval phys := by
  have he : phys 9 ≤ (((377839/1000000) : ℚ) : ℝ) := (hf 9).2
  norm_num [factor152,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor153 : Polynomial := [((1),[10]),
    ((-116941/200000),[])]
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor153.eval phys := by
  have he : (((116941/200000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor153,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor154 : Polynomial := [((1),[]),
    ((-1),[10])]
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor154.eval phys := by
  have he : phys 10 ≤ (((1) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor154,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor155 : Polynomial := [((1),[11]),
    ((-145741/200000),[])]
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor155.eval phys := by
  have he : (((145741/200000) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor155,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor156 : Polynomial := [((1),[]),
    ((-1),[11])]
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor156.eval phys := by
  have he : phys 11 ≤ (((1) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor156,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor157 : Polynomial := Stage161Coordinates.factor0
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor157.eval phys := by
  exact Stage161Coordinates.factor0_nonneg S ht hi hs

def factor158 : Polynomial := Stage161Coordinates.factor1
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor158.eval phys := by
  exact Stage161Coordinates.factor1_nonneg S ht hi hs

def factor159 : Polynomial := Stage161Coordinates.factor2
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor159.eval phys := by
  exact Stage161Coordinates.factor2_nonneg S ht hi hs

def factor160 : Polynomial := Stage161Coordinates.factor3
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor160.eval phys := by
  exact Stage161Coordinates.factor3_nonneg S ht hi hs

def factor161 : Polynomial := Stage161Coordinates.factor4
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor161.eval phys := by
  exact Stage161Coordinates.factor4_nonneg S ht hi hs

def factor162 : Polynomial := Stage161Coordinates.factor5
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor162.eval phys := by
  exact Stage161Coordinates.factor5_nonneg S ht hi hs

def factor163 : Polynomial := Stage161Coordinates.factor6
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor163.eval phys := by
  exact Stage161Coordinates.factor6_nonneg S ht hi hs

def factor164 : Polynomial := Stage161Coordinates.factor7
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor164.eval phys := by
  exact Stage161Coordinates.factor7_nonneg S ht hi hs

def factor165 : Polynomial := Stage161Coordinates.factor8
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor165.eval phys := by
  exact Stage161Coordinates.factor8_nonneg S ht hi hs

def factor166 : Polynomial := Stage161Coordinates.factor9
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor166.eval phys := by
  exact Stage161Coordinates.factor9_nonneg S ht hi hs

def factor167 : Polynomial := Stage161Coordinates.factor10
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor167.eval phys := by
  exact Stage161Coordinates.factor10_nonneg S ht hi hs

def factor168 : Polynomial := Stage161Coordinates.factor11
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor168.eval phys := by
  exact Stage161Coordinates.factor11_nonneg S ht hi hs

def factor169 : Polynomial := Stage161Coordinates.factor12
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor169.eval phys := by
  exact Stage161Coordinates.factor12_nonneg S ht hi hs

def factor170 : Polynomial := Stage161Coordinates.factor13
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor170.eval phys := by
  exact Stage161Coordinates.factor13_nonneg S ht hi hs

def factor171 : Polynomial := Stage161Coordinates.factor14
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor171.eval phys := by
  exact Stage161Coordinates.factor14_nonneg S ht hi hs

def factor172 : Polynomial := Stage161Coordinates.factor15
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor172.eval phys := by
  exact Stage161Coordinates.factor15_nonneg S ht hi hs

def factor173 : Polynomial := Stage161Coordinates.factor16
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor173.eval phys := by
  exact Stage161Coordinates.factor16_nonneg S ht hi hs

def factor174 : Polynomial := Stage161Coordinates.factor17
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor174.eval phys := by
  exact Stage161Coordinates.factor17_nonneg S ht hi hs

def factor175 : Polynomial := Stage161Coordinates.factor18
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor175.eval phys := by
  exact Stage161Coordinates.factor18_nonneg S ht hi hs

def factor176 : Polynomial := Stage161Coordinates.factor19
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor176.eval phys := by
  exact Stage161Coordinates.factor19_nonneg S ht hi hs

def factor177 : Polynomial := Stage161Coordinates.factor20
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor177.eval phys := by
  exact Stage161Coordinates.factor20_nonneg S ht hi hs

def factor178 : Polynomial := Stage161Coordinates.factor21
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor178.eval phys := by
  exact Stage161Coordinates.factor21_nonneg S ht hi hs

def factor179 : Polynomial := Stage161Coordinates.factor22
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor179.eval phys := by
  exact Stage161Coordinates.factor22_nonneg S ht hi hs

def factor180 : Polynomial := Stage161Coordinates.factor23
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor180.eval phys := by
  exact Stage161Coordinates.factor23_nonneg S ht hi hs

def factor181 : Polynomial := Stage161Coordinates.factor24
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor181.eval phys := by
  exact Stage161Coordinates.factor24_nonneg S ht hi hs

def factor182 : Polynomial := Stage161Coordinates.factor25
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor182.eval phys := by
  exact Stage161Coordinates.factor25_nonneg S ht hi hs

def factor183 : Polynomial := Stage161Coordinates.factor26
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor183.eval phys := by
  exact Stage161Coordinates.factor26_nonneg S ht hi hs

def factor184 : Polynomial := Stage161Coordinates.factor27
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor184.eval phys := by
  exact Stage161Coordinates.factor27_nonneg S ht hi hs

def factor185 : Polynomial := Stage161Coordinates.factor28
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor185.eval phys := by
  exact Stage161Coordinates.factor28_nonneg S ht hi hs

def factor186 : Polynomial := Stage161Coordinates.factor29
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor186.eval phys := by
  exact Stage161Coordinates.factor29_nonneg S ht hi hs

def factor187 : Polynomial := Stage161Coordinates.factor30
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor187.eval phys := by
  exact Stage161Coordinates.factor30_nonneg S ht hi hs

def factor188 : Polynomial := Stage161Coordinates.factor31
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor188.eval phys := by
  exact Stage161Coordinates.factor31_nonneg S ht hi hs

def factor189 : Polynomial := Stage161Coordinates.factor32
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor189.eval phys := by
  exact Stage161Coordinates.factor32_nonneg S ht hi hs

def factor190 : Polynomial := Stage161Coordinates.factor33
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor190.eval phys := by
  exact Stage161Coordinates.factor33_nonneg S ht hi hs

def factor191 : Polynomial := Stage161Coordinates.factor34
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor191.eval phys := by
  exact Stage161Coordinates.factor34_nonneg S ht hi hs

def factor192 : Polynomial := Stage161Coordinates.factor35
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor192.eval phys := by
  exact Stage161Coordinates.factor35_nonneg S ht hi hs

def factor193 : Polynomial := Stage161Coordinates.factor36
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor193.eval phys := by
  exact Stage161Coordinates.factor36_nonneg S ht hi hs

def factor194 : Polynomial := Stage161Coordinates.factor37
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given)
    (hi : Box.Holds Stage161Coordinates.initial phys) (hf : Box.Holds Stage161Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context57.facts) : 0 ≤ factor194.eval phys := by
  exact Stage161Coordinates.factor37_nonneg S ht hi hs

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
    factor194]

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
    .physical 194], [(2477600,[0,46]),
    (290700,[0,50]),
    (2127700,[0,72]),
    (892100,[0,89]),
    (6283700,[0,108]),
    (19057000,[0,144]),
    (13179000,[0,149]),
    (667300,[1,96]),
    (235900,[1,169]),
    (4953100,[2,52]),
    (1021100,[2,54]),
    (19426500,[2,84]),
    (5379200,[2,132]),
    (820600,[2,136]),
    (3004900,[3,96]),
    (525300,[3,169]),
    (6271300,[4,120]),
    (10087700,[5,96]),
    (779500,[6,36]),
    (25710400,[6,151]),
    (1264600,[6,179]),
    (892100,[7,77]),
    (989700,[7,156]),
    (9500,[8,8]),
    (1021100,[8,10]),
    (12824200,[8,25]),
    (2702600,[8,50]),
    (666000,[8,52]),
    (690000,[8,57]),
    (4195700,[8,84]),
    (1909000,[8,113]),
    (78078600,[8,116]),
    (7096200,[8,120]),
    (904500,[8,132]),
    (10406700,[8,136]),
    (2047300,[8,147]),
    (40621500,[8,149]),
    (2288400,[8,167]),
    (6789000,[8,171]),
    (1559000,[8,172]),
    (18106100,[8,175]),
    (1590600,[9,125]),
    (5266800,[10,113]),
    (4693100,[11,125]),
    (34531800,[12,84]),
    (1601200,[12,179]),
    (3110500,[13,54]),
    (2955500,[13,113]),
    (224800,[13,121]),
    (3126100,[14,156]),
    (6757600,[15,121]),
    (33327800,[15,180]),
    (80619200,[16,84]),
    (3804000,[16,125]),
    (1950800,[17,133]),
    (16544100,[17,140]),
    (337200,[18,113]),
    (857700,[19,96]),
    (224800,[19,121]),
    (632900,[20,103]),
    (89900,[20,138]),
    (201000,[21,54]),
    (18875300,[21,129]),
    (99293000,[22,23]),
    (139570000,[22,42]),
    (49206700,[22,54]),
    (22380600,[22,77]),
    (12285500,[22,96]),
    (116599300,[22,121]),
    (652000,[23,37]),
    (60388800,[23,38]),
    (2597700,[23,58]),
    (9693800,[23,68]),
    (50688100,[23,70]),
    (101114300,[23,73]),
    (799500,[23,74]),
    (23237100,[23,81]),
    (18055100,[23,88]),
    (8395000,[23,90]),
    (51580200,[23,91]),
    (13031200,[23,93]),
    (16320800,[23,98]),
    (23649500,[23,100]),
    (1298800,[23,110]),
    (24535900,[23,116]),
    (3488200,[23,132]),
    (3983600,[23,153]),
    (11394300,[23,155]),
    (10442800,[23,157]),
    (196888500,[23,160]),
    (97194300,[23,161]),
    (92866300,[23,162]),
    (104642200,[23,163]),
    (140200,[23,165]),
    (53666500,[23,171]),
    (15664900,[23,172]),
    (4787000,[23,173]),
    (112564800,[23,177]),
    (28024100,[23,179]),
    (4187800,[23,184]),
    (632900,[24,52]),
    (17072100,[24,125]),
    (74234100,[25,36]),
    (2267800,[25,113]),
    (84682600,[25,145]),
    (3713000,[26,42]),
    (390500,[26,77]),
    (224800,[26,121]),
    (1416300,[27,125]),
    (5379200,[28,103]),
    (14296100,[28,140]),
    (9323900,[28,151]),
    (1638400,[28,168]),
    (16220300,[28,179]),
    (1804000,[29,114]),
    (1416300,[29,125]),
    (412700,[29,156]),
    (1093100,[30,54]),
    (936800,[30,180]),
    (15454800,[31,84]),
    (501600,[32,77]),
    (9437700,[32,113]),
    (7633700,[33,114]),
    (19897200,[33,180]),
    (892100,[34,54]),
    (390500,[34,77]),
    (28313000,[34,127]),
    (26896600,[35,125]),
    (642400,[36,36]),
    (1093100,[36,101]),
    (9047000,[36,120]),
    (1838000,[36,138]),
    (9782200,[36,174]),
    (9981900,[36,180]),
    (1950800,[37,77]),
    (58944400,[37,84]),
    (131200,[39,77]),
    (16256700,[39,113]),
    (3713000,[40,42]),
    (1093100,[40,96]),
    (1804000,[40,122]),
    (1804000,[40,129]),
    (9437700,[41,113]),
    (33936000,[42,46]),
    (259200,[42,55]),
    (84362300,[42,58]),
    (7096200,[42,68]),
    (29359900,[42,81]),
    (26145500,[42,88]),
    (7096200,[42,90]),
    (11801000,[42,93]),
    (25478200,[42,100]),
    (3983600,[42,153]),
    (11394300,[42,155]),
    (30044600,[42,158]),
    (41528400,[42,160]),
    (200957600,[42,161]),
    (226568000,[42,162]),
    (62977000,[42,163]),
    (19227600,[42,171]),
    (13845300,[42,172]),
    (4380300,[42,173]),
    (2140500,[42,184]),
    (632900,[43,96]),
    (1023200,[43,151]),
    (1804000,[44,113]),
    (892100,[45,67]),
    (192100,[45,138]),
    (6163500,[46,96]),
    (2998100,[47,54]),
    (608400,[48,125]),
    (352200,[49,54]),
    (24401400,[49,156]),
    (109400,[50,52]),
    (570800,[50,121]),
    (20325900,[51,54]),
    (15505500,[51,156]),
    (642400,[52,72]),
    (8277900,[52,108]),
    (13411200,[52,140]),
    (17555800,[53,84]),
    (21500,[53,169]),
    (20325900,[54,58]),
    (5734500,[54,71]),
    (998900,[54,78]),
    (14196000,[54,90]),
    (112400,[54,92]),
    (5209800,[54,94]),
    (7361000,[54,97]),
    (40500,[54,100]),
    (1357100,[54,105]),
    (1926500,[54,109]),
    (2766600,[54,126]),
    (112400,[54,128]),
    (12575700,[54,153]),
    (123033400,[54,155]),
    (15532400,[54,160]),
    (146494100,[54,161]),
    (135048900,[54,162]),
    (87879200,[54,165]),
    (24345100,[54,175]),
    (2239900,[54,176]),
    (12950000,[54,183]),
    (946300,[56,113]),
    (318200,[57,67]),
    (87300,[57,140]),
    (1058700,[58,77]),
    (236500,[59,59]),
    (11133200,[59,89]),
    (242500,[59,96]),
    (1298800,[60,60]),
    (1264600,[60,125]),
    (20422700,[60,137]),
    (140200,[60,140]),
    (8395000,[61,96]),
    (67110700,[62,96]),
    (112400,[63,84]),
    (259200,[64,77]),
    (19595000,[64,96]),
    (16386000,[65,103]),
    (104139400,[65,140]),
    (27044700,[65,151]),
    (1109700,[65,180]),
    (537000,[66,96]),
    (1606600,[66,156]),
    (388900,[67,138]),
    (74918000,[67,156]),
    (6271300,[67,167]),
    (387900,[67,171]),
    (144300,[67,177]),
    (1953800,[67,179]),
    (421100,[67,180]),
    (2055800,[68,121]),
    (642400,[69,96]),
    (2096700,[70,77]),
    (259200,[71,77]),
    (224800,[71,121]),
    (59852600,[72,180]),
    (112400,[73,121]),
    (224800,[74,121]),
    (8404500,[75,96]),
    (8543300,[76,156]),
    (36680700,[77,81]),
    (12690800,[77,92]),
    (1317900,[77,97]),
    (21634000,[77,99]),
    (108746900,[77,158]),
    (22771000,[77,161]),
    (19352000,[77,162]),
    (2127900,[77,163]),
    (15046700,[77,171]),
    (614900,[77,174]),
    (12690800,[77,177]),
    (38674400,[77,178]),
    (296600,[78,113]),
    (18277000,[79,96]),
    (6204500,[80,96]),
    (7959000,[80,156]),
    (14179900,[81,96]),
    (2497100,[81,113]),
    (29063200,[82,122]),
    (1626100,[82,123]),
    (132900,[82,149]),
    (857700,[83,125]),
    (27112200,[83,169]),
    (1192300,[84,89]),
    (15995500,[84,109]),
    (3056100,[84,134]),
    (1005100,[84,138]),
    (16031700,[84,142]),
    (217266200,[84,148]),
    (464500,[84,152]),
    (656000,[84,153]),
    (266450800,[84,155]),
    (37896800,[84,168]),
    (19538900,[84,175]),
    (16220300,[84,176]),
    (112400,[84,179]),
    (112400,[84,180]),
    (16464300,[84,182]),
    (17072100,[85,125]),
    (224800,[86,103]),
    (224800,[86,113]),
    (224800,[86,132]),
    (2268900,[86,140]),
    (224800,[87,154]),
    (224800,[88,121]),
    (17537000,[89,144]),
    (15274800,[89,154]),
    (318200,[89,169]),
    (318200,[89,174]),
    (61900,[89,175]),
    (16452900,[90,121]),
    (16335200,[95,113]),
    (642400,[96,124]),
    (642400,[96,131]),
    (3877400,[96,150]),
    (31949300,[96,153]),
    (9450600,[96,156]),
    (45418300,[96,158]),
    (2757500,[96,160]),
    (36089600,[96,164]),
    (2802800,[96,170]),
    (15468800,[96,171]),
    (1179500,[96,173]),
    (3597900,[96,174]),
    (61759300,[96,178]),
    (9204200,[96,180]),
    (112400,[99,121]),
    (1804000,[100,113]),
    (106383200,[101,140]),
    (533000,[101,171]),
    (16335200,[102,113]),
    (1605300,[103,136]),
    (16674500,[103,154]),
    (228100,[104,169]),
    (857700,[105,113]),
    (167356300,[105,151]),
    (15661700,[105,174]),
    (150209000,[106,140]),
    (224800,[107,125]),
    (24624900,[108,122]),
    (10583600,[108,137]),
    (118056900,[111,156]),
    (9437700,[112,113]),
    (16256700,[113,116]),
    (53688200,[113,119]),
    (3488200,[113,120]),
    (2540100,[113,127]),
    (44585900,[113,148]),
    (15894600,[113,152]),
    (16335200,[113,157]),
    (26202800,[113,161]),
    (73244300,[113,162]),
    (6500,[113,163]),
    (15589700,[113,171]),
    (25772900,[113,173]),
    (16335200,[113,174]),
    (509400,[113,177]),
    (16354100,[113,178]),
    (31675100,[113,179]),
    (16674500,[113,183]),
    (53688200,[114,117]),
    (25092700,[114,126]),
    (3488200,[115,121]),
    (11019000,[116,136]),
    (224800,[118,174]),
    (12690800,[121,146]),
    (2025200,[121,158]),
    (16979800,[121,160]),
    (112304800,[121,161]),
    (61417100,[121,162]),
    (1009500,[121,163]),
    (509400,[121,164]),
    (1322200,[121,171]),
    (7742000,[121,181]),
    (207053900,[121,184]),
    (29063200,[122,173]),
    (52925800,[123,140]),
    (1017200,[123,151]),
    (31634400,[125,137]),
    (43505600,[125,139]),
    (31949300,[125,146]),
    (11627700,[125,147]),
    (3568300,[125,167]),
    (3594200,[125,171]),
    (1416300,[125,173]),
    (44291900,[125,178]),
    (15110700,[125,180]),
    (696600,[129,161]),
    (696600,[129,162]),
    (27616400,[129,166]),
    (2177100,[130,156]),
    (682700,[132,140]),
    (4268000,[134,144]),
    (12085000,[135,169]),
    (31634300,[136,140]),
    (448600,[136,169]),
    (162100,[136,174]),
    (48579100,[137,144]),
    (264449900,[138,151]),
    (118007400,[138,156]),
    (35316100,[138,159]),
    (16822100,[139,156]),
    (34179900,[140,141]),
    (11555300,[140,145]),
    (113041200,[140,149]),
    (191602500,[140,154]),
    (34036000,[140,171]),
    (37624700,[142,156]),
    (8804000,[143,179]),
    (27932300,[144,169]),
    (2431500,[144,171]),
    (770600,[145,169]),
    (1179400,[145,174]),
    (1013000,[145,179]),
    (56024300,[148,169]),
    (335300,[149,174]),
    (2054600,[150,156]),
    (31581500,[150,159]),
    (212573800,[150,167]),
    (17648500,[150,175]),
    (9047000,[150,185]),
    (2032900,[151,156]),
    (464500,[151,179]),
    (464500,[151,180]),
    (72490300,[152,169]),
    (219500,[154,169]),
    (284600,[154,174]),
    (76745600,[155,169]),
    (5582000,[156,171]),
    (19270200,[156,174]),
    (7696900,[159,174]),
    (7894200,[159,180]),
    (68400,[167,174]),
    (280500,[169,177]),
    (885700,[169,181]),
    (16359000,[169,185]),
    (269600,[171,177]),
    (32251600,[171,180]),
    (1707000,[174,181]),
    (153700,[175,175]),
    (60487700,[180,181]),
    (73236800,[140,186]),
    (9114200,[151,187]),
    (25300,[144,188]),
    (712000,[150,189]),
    (209181800,[151,190]),
    (4093700,[147,191]),
    (166882100,[156,191]),
    (5012500,[144,192]),
    (19205000,[156,193]),
    (95483900,[156,194])]⟩

theorem combination_checked : combination.check factors Stage161Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context57.given) : False := by
  have hi := Stage161Coordinates.initial_holds S ht hg
  have hf := Stage161Coordinates.final_holds S ht hg
  have hs := Context57.facts_hold S ht hg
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
    factor194_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage161Weighted
