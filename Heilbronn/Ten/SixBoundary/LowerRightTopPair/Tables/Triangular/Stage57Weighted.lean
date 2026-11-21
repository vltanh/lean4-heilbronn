module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage57Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage57Areas
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted contradiction in stage 57 of the triangular catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage57Weighted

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

theorem earlier57 (hg : AllHold (SFact.Holds W) Context17.given) :
    AllHold (SFact.Holds W) Context17.given := by
  have he : Context17.given.all (Context17.given.contains) = true := by decide +kernel
  exact fun f hf => hg f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]
theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor0.eval phys := by
  have he := Stage57Areas.bound0 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor0,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor1 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-27703/250000),[])]
theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor1.eval phys := by
  have he := Stage57Areas.bound2 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor1,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor2 : Polynomial := [((161182349/250000000),[]),
    ((-1),[1,3]),
    ((1),[0,1]),
    ((-1),[0])]
theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor2.eval phys := by
  have he := Stage57Areas.bound3 S ht (earlier57 hg)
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
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor3.eval phys := by
  have he := Stage57Areas.bound4 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor3,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor4 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]
theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor4.eval phys := by
  have he := Stage57Areas.bound6 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor4,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor5 : Polynomial := [((7609247/25000000),[]),
    ((-1),[1,5]),
    ((1),[0,1])]
theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor5.eval phys := by
  have he := Stage57Areas.bound7 S ht (earlier57 hg)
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
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor6.eval phys := by
  have he := Stage57Areas.bound8 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor6,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor7 : Polynomial := [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8]),
    ((-93/1000),[])]
theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor7.eval phys := by
  have he := Stage57Areas.bound10 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor7,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor8 : Polynomial := [((1),[1,11]),
    ((-1),[0,1]),
    ((1),[0,10]),
    ((-297107/1000000),[])]
theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor8.eval phys := by
  have he := Stage57Areas.bound12 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor8,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor9 : Polynomial := [((376861397/500000000),[]),
    ((-1),[1,11]),
    ((1),[0,1]),
    ((-1),[0,10])]
theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor9.eval phys := by
  have he := Stage57Areas.bound13 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor9,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor10 : Polynomial := [((1),[1,13]),
    ((-1),[0,1]),
    ((1),[0,12]),
    ((-279/1000),[])]
theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor10.eval phys := by
  have he := Stage57Areas.bound14 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor10,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor11 : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0]),
    ((-117763/1000000),[])]
theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor11.eval phys := by
  have he := Stage57Areas.bound16 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor11,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor12 : Polynomial := [((1353466171/2000000000),[]),
    ((-1),[2,3]),
    ((1),[0,2]),
    ((-1),[0])]
theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor12.eval phys := by
  have he := Stage57Areas.bound17 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor12,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor13 : Polynomial := [((1),[2]),
    ((-1),[0,2]),
    ((1),[0,4]),
    ((-280629/1000000),[])]
theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor13.eval phys := by
  have he := Stage57Areas.bound18 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor13,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor14 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-3087/10000),[])]
theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor14.eval phys := by
  have he := Stage57Areas.bound20 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor14,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor15 : Polynomial := [((145447813/200000000),[]),
    ((-1),[2,5]),
    ((1),[0,2])]
theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor15.eval phys := by
  have he := Stage57Areas.bound21 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor15,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor16 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor16.eval phys := by
  have he := Stage57Areas.bound22 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor16,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor17 : Polynomial := [((99930090959/200000000000),[]),
    ((-1),[2,7]),
    ((1),[0,2]),
    ((-1),[0,6])]
theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor17.eval phys := by
  have he := Stage57Areas.bound23 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor17,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor18 : Polynomial := [((1),[2,11]),
    ((-1),[0,2]),
    ((1),[0,10]),
    ((-63149/200000),[])]
theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor18.eval phys := by
  have he := Stage57Areas.bound26 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor18,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor19 : Polynomial := [((3748615663/4000000000),[]),
    ((-1),[2,11]),
    ((1),[0,2]),
    ((-1),[0,10])]
theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor19.eval phys := by
  have he := Stage57Areas.bound27 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor19,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor20 : Polynomial := [((1),[2,13]),
    ((-1),[0,2]),
    ((1),[0,12]),
    ((-286821/1000000),[])]
theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor20.eval phys := by
  have he := Stage57Areas.bound28 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor20,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor21 : Polynomial := [((375638429593/500000000000),[]),
    ((-1),[2,13]),
    ((1),[0,2]),
    ((-1),[0,12])]
theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor21.eval phys := by
  have he := Stage57Areas.bound29 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor21,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor22 : Polynomial := [((659893/1000000),[]),
    ((-1),[0]),
    ((-1),[3,4]),
    ((1),[0,4])]
theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor22.eval phys := by
  have he := Stage57Areas.bound30 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor22,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor23 : Polynomial := [((-39661734657/250000000000),[]),
    ((1),[0]),
    ((1),[3,4]),
    ((-1),[0,4])]
theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor23.eval phys := by
  have he := Stage57Areas.bound31 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor23,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor24 : Polynomial := [((1),[5]),
    ((-1),[0]),
    ((-14297/40000),[])]
theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor24.eval phys := by
  have he := Stage57Areas.bound32 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor24,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor25 : Polynomial := [((21803/25000),[]),
    ((-1),[5]),
    ((1),[0])]
theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor25.eval phys := by
  have he := Stage57Areas.bound33 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor25,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor26 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]
theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor26.eval phys := by
  have he := Stage57Areas.bound34 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor26,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor27 : Polynomial := [((1),[11]),
    ((-1),[0]),
    ((-1),[3,10]),
    ((1),[0,10]),
    ((-333547/1000000),[])]
theorem factor27_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor27.eval phys := by
  have he := Stage57Areas.bound38 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor27,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor28 : Polynomial := [((320724950411/500000000000),[]),
    ((-1),[11]),
    ((1),[0]),
    ((1),[3,10]),
    ((-1),[0,10])]
theorem factor28_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor28.eval phys := by
  have he := Stage57Areas.bound39 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor28,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor29 : Polynomial := [((1),[13]),
    ((-1),[0]),
    ((-1),[3,12]),
    ((1),[0,12]),
    ((-62107/200000),[])]
theorem factor29_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor29.eval phys := by
  have he := Stage57Areas.bound40 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor29,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor30 : Polynomial := [((645297607519/1000000000000),[]),
    ((-1),[13]),
    ((1),[0]),
    ((1),[3,12]),
    ((-1),[0,12])]
theorem factor30_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor30.eval phys := by
  have he := Stage57Areas.bound41 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor30,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor31 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]
theorem factor31_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor31.eval phys := by
  have he := Stage57Areas.bound42 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor31,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor32 : Polynomial := [((8324407203/25000000000),[]),
    ((-1),[4,5]),
    ((1),[0,4])]
theorem factor32_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor32.eval phys := by
  have he := Stage57Areas.bound43 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor32,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor33 : Polynomial := [((106888103029/250000000000),[]),
    ((1),[4,7]),
    ((-1),[0,4]),
    ((-1),[6]),
    ((1),[0,6])]
theorem factor33_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor33.eval phys := by
  have he := Stage57Areas.bound45 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor33,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor34 : Polynomial := [((-1),[4,11]),
    ((1),[0,4]),
    ((1),[10]),
    ((-1),[0,10]),
    ((-154503/500000),[])]
theorem factor34_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor34.eval phys := by
  have he := Stage57Areas.bound48 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor34,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor35 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-61503/500000),[])]
theorem factor35_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor35.eval phys := by
  have he := Stage57Areas.bound50 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor35,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor36 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-1227/10000),[])]
theorem factor36_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor36.eval phys := by
  have he := Stage57Areas.bound52 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor36,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor37 : Polynomial := [((11090292177/25000000000),[]),
    ((-1),[5,6]),
    ((1),[0,6])]
theorem factor37_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor37.eval phys := by
  have he := Stage57Areas.bound53 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor37,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor38 : Polynomial := [((1),[5,10]),
    ((-1),[0,10]),
    ((-189153/500000),[])]
theorem factor38_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor38.eval phys := by
  have he := Stage57Areas.bound56 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor38,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor39 : Polynomial := [((21803/25000),[]),
    ((-1),[5,10]),
    ((1),[0,10])]
theorem factor39_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor39.eval phys := by
  have he := Stage57Areas.bound57 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor39,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor40 : Polynomial := [((1),[5,12]),
    ((-1),[0,12]),
    ((-96153/500000),[])]
theorem factor40_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor40.eval phys := by
  have he := Stage57Areas.bound58 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor40,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor41 : Polynomial := [((17153/25000),[]),
    ((-1),[5,12]),
    ((1),[0,12])]
theorem factor41_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor41.eval phys := by
  have he := Stage57Areas.bound59 S ht (earlier57 hg)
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
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor42.eval phys := by
  have he := Stage57Areas.bound60 S ht (earlier57 hg)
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
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor43.eval phys := by
  have he := Stage57Areas.bound62 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor43,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor44 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-93/1000),[])]
theorem factor44_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor44.eval phys := by
  have he := Stage57Areas.bound64 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor44,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor45 : Polynomial := [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10]),
    ((-170029/500000),[])]
theorem factor45_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor45.eval phys := by
  have he := Stage57Areas.bound66 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor45,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor46 : Polynomial := [((1),[10,13]),
    ((-1),[0,10]),
    ((-1),[11,12]),
    ((1),[0,12]),
    ((-93/1000),[])]
theorem factor46_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor46.eval phys := by
  have he := Stage57Areas.bound70 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor46,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor47 : Polynomial := [((82349/200000),[]),
    ((-1),[10,13]),
    ((1),[0,10]),
    ((1),[11,12]),
    ((-1),[0,12])]
theorem factor47_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor47.eval phys := by
  have he := Stage57Areas.bound71 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor47,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor48 : Polynomial := [((1),[2,3]),
    ((-1),[1,3]),
    ((-93/1000),[])]
theorem factor48_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor48.eval phys := by
  have he := Stage57Areas.bound72 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor48,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor49 : Polynomial := [((250060402911/500000000000),[]),
    ((-1),[2,3]),
    ((1),[1,3])]
theorem factor49_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor49.eval phys := by
  have he := Stage57Areas.bound73 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor49,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor50 : Polynomial := [((1),[2]),
    ((-1),[1]),
    ((-151057/500000),[])]
theorem factor50_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor50.eval phys := by
  have he := Stage57Areas.bound74 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor50,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor51 : Polynomial := [((727239/1000000),[]),
    ((-1),[2]),
    ((1),[1])]
theorem factor51_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor51.eval phys := by
  have he := Stage57Areas.bound75 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor51,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor52 : Polynomial := [((1),[2,5]),
    ((-1),[1,5]),
    ((-151057/500000),[])]
theorem factor52_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor52.eval phys := by
  have he := Stage57Areas.bound76 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor52,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor53 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-58057/500000),[])]
theorem factor53_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor53.eval phys := by
  have he := Stage57Areas.bound78 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor53,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor54 : Polynomial := [((94405076307/200000000000),[]),
    ((-1),[2,7]),
    ((1),[1,7])]
theorem factor54_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor54.eval phys := by
  have he := Stage57Areas.bound79 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor54,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor55 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]
theorem factor55_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor55.eval phys := by
  have he := Stage57Areas.bound80 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor55,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor56 : Polynomial := [((727239/1000000),[]),
    ((-1),[2,11]),
    ((1),[1,11])]
theorem factor56_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor56.eval phys := by
  have he := Stage57Areas.bound83 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor56,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor57 : Polynomial := [((1),[2,13]),
    ((-1),[1,13]),
    ((-141847/1000000),[])]
theorem factor57_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor57.eval phys := by
  have he := Stage57Areas.bound84 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor57,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor58 : Polynomial := [((651533/1000000),[]),
    ((-1),[2,13]),
    ((1),[1,13])]
theorem factor58_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor58.eval phys := by
  have he := Stage57Areas.bound85 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor58,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor59 : Polynomial := [((20633/31250),[]),
    ((-1),[1]),
    ((-1),[3,4]),
    ((1),[1,3])]
theorem factor59_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor59.eval phys := by
  have he := Stage57Areas.bound86 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor59,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor60 : Polynomial := [((-26659/250000),[]),
    ((1),[1]),
    ((1),[3,4]),
    ((-1),[1,3])]
theorem factor60_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor60.eval phys := by
  have he := Stage57Areas.bound87 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor60,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor61 : Polynomial := [((1),[5]),
    ((-1),[1,5]),
    ((1),[1,3]),
    ((-13109/40000),[])]
theorem factor61_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor61.eval phys := by
  have he := Stage57Areas.bound88 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor61,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor62 : Polynomial := [((120837170491/125000000000),[]),
    ((-1),[5]),
    ((1),[1,5]),
    ((-1),[1,3])]
theorem factor62_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor62.eval phys := by
  have he := Stage57Areas.bound89 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor62,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor63 : Polynomial := [((1),[7]),
    ((-1),[1,7]),
    ((-1),[3,6]),
    ((1),[1,3]),
    ((-93/1000),[])]
theorem factor63_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor63.eval phys := by
  have he := Stage57Areas.bound90 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor63,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor64 : Polynomial := [((1),[11]),
    ((-1),[1,11]),
    ((-1),[3,10]),
    ((1),[1,3]),
    ((-125493/1000000),[])]
theorem factor64_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor64.eval phys := by
  have he := Stage57Areas.bound94 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor64,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor65 : Polynomial := [((12097183629/20000000000),[]),
    ((-1),[11]),
    ((1),[1,11]),
    ((1),[3,10]),
    ((-1),[1,3])]
theorem factor65_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor65.eval phys := by
  have he := Stage57Areas.bound95 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor65,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor66 : Polynomial := [((1),[13]),
    ((-1),[1,13]),
    ((-1),[3,12]),
    ((1),[1,3]),
    ((-27879/200000),[])]
theorem factor66_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor66.eval phys := by
  have he := Stage57Areas.bound96 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor66,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor67 : Polynomial := [((667652591067/1000000000000),[]),
    ((-1),[13]),
    ((1),[1,13]),
    ((1),[3,12]),
    ((-1),[1,3])]
theorem factor67_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor67.eval phys := by
  have he := Stage57Areas.bound97 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor67,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor68 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-93/1000),[])]
theorem factor68_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor68.eval phys := by
  have he := Stage57Areas.bound98 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor68,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor69 : Polynomial := [((381801/1000000),[]),
    ((-1),[4,5]),
    ((1),[1,5]),
    ((-1),[1])]
theorem factor69_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor69.eval phys := by
  have he := Stage57Areas.bound99 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor69,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor70 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]
theorem factor70_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor70.eval phys := by
  have he := Stage57Areas.bound100 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor70,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor71 : Polynomial := [((402023/1000000),[]),
    ((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1])]
theorem factor71_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor71.eval phys := by
  have he := Stage57Areas.bound101 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor71,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor72 : Polynomial := [((223341/250000),[]),
    ((1),[4,9]),
    ((-1),[1,9]),
    ((-1),[8]),
    ((1),[1])]
theorem factor72_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor72.eval phys := by
  have he := Stage57Areas.bound103 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor72,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor73 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-13857/20000),[])]
theorem factor73_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor73.eval phys := by
  have he := Stage57Areas.bound104 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor73,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor74 : Polynomial := [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1]),
    ((-310953/1000000),[])]
theorem factor74_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor74.eval phys := by
  have he := Stage57Areas.bound106 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor74,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor75 : Polynomial := [((677023/1000000),[]),
    ((1),[4,13]),
    ((-1),[1,13]),
    ((-1),[12]),
    ((1),[1])]
theorem factor75_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor75.eval phys := by
  have he := Stage57Areas.bound107 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor75,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor76 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]
theorem factor76_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor76.eval phys := by
  have he := Stage57Areas.bound108 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,6) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor76,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor77 : Polynomial := [((1),[1,9]),
    ((1),[5,8]),
    ((-1),[1,5]),
    ((-61199/200000),[])]
theorem factor77_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor77.eval phys := by
  have he := Stage57Areas.bound110 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor77,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor78 : Polynomial := [((1),[1,11]),
    ((1),[5,10]),
    ((-1),[1,5]),
    ((-13857/20000),[])]
theorem factor78_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor78.eval phys := by
  have he := Stage57Areas.bound112 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor78,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor79 : Polynomial := [((1),[1,13]),
    ((1),[5,12]),
    ((-1),[1,5]),
    ((-329959/1000000),[])]
theorem factor79_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor79.eval phys := by
  have he := Stage57Areas.bound114 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor79,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor80 : Polynomial := [((77681/100000),[]),
    ((-1),[1,13]),
    ((-1),[5,12]),
    ((1),[1,5])]
theorem factor80_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor80.eval phys := by
  have he := Stage57Areas.bound115 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor80,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor81 : Polynomial := [((-1),[6,11]),
    ((1),[1,11]),
    ((1),[7,10]),
    ((-1),[1,7]),
    ((-111107/1000000),[])]
theorem factor81_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor81.eval phys := by
  have he := Stage57Areas.bound118 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor81,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor82 : Polynomial := [((489411/1000000),[]),
    ((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7])]
theorem factor82_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor82.eval phys := by
  have he := Stage57Areas.bound119 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor82,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor83 : Polynomial := [((-1),[6,13]),
    ((1),[1,13]),
    ((1),[7,12]),
    ((-1),[1,7]),
    ((-93/1000),[])]
theorem factor83_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor83.eval phys := by
  have he := Stage57Areas.bound120 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor83,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor84 : Polynomial := [((1),[8,11]),
    ((-1),[1,11]),
    ((-1),[9,10]),
    ((1),[1,9]),
    ((-119497/1000000),[])]
theorem factor84_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor84.eval phys := by
  have he := Stage57Areas.bound122 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor84,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor85 : Polynomial := [((1),[8,13]),
    ((-1),[1,13]),
    ((-1),[9,12]),
    ((1),[1,9]),
    ((-75491/500000),[])]
theorem factor85_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor85.eval phys := by
  have he := Stage57Areas.bound124 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor85,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor86 : Polynomial := [((18990201123/25000000000),[]),
    ((-1),[8,13]),
    ((1),[1,13]),
    ((1),[9,12]),
    ((-1),[1,9])]
theorem factor86_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor86.eval phys := by
  have he := Stage57Areas.bound125 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor86,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor87 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-57997/500000),[])]
theorem factor87_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor87.eval phys := by
  have he := Stage57Areas.bound126 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor87,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor88 : Polynomial := [((489411/1000000),[]),
    ((-1),[10,13]),
    ((1),[1,13]),
    ((1),[11,12]),
    ((-1),[1,11])]
theorem factor88_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor88.eval phys := by
  have he := Stage57Areas.bound127 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor88,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor89 : Polynomial := [((863191/1000000),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
theorem factor89_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor89.eval phys := by
  have he := Stage57Areas.bound128 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor89,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor90 : Polynomial := [((-15162643571/62500000000),[]),
    ((1),[2]),
    ((1),[3,4]),
    ((-1),[2,3])]
theorem factor90_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor90.eval phys := by
  have he := Stage57Areas.bound129 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor90,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor91 : Polynomial := [((1),[5]),
    ((-1),[2,5]),
    ((1),[2,3]),
    ((-5669/40000),[])]
theorem factor91_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor91.eval phys := by
  have he := Stage57Areas.bound130 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor91,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor92 : Polynomial := [((103841383349/125000000000),[]),
    ((-1),[5]),
    ((1),[2,5]),
    ((-1),[2,3])]
theorem factor92_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor92.eval phys := by
  have he := Stage57Areas.bound131 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor92,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor93 : Polynomial := [((1),[7]),
    ((-1),[2,7]),
    ((-1),[3,6]),
    ((1),[2,3]),
    ((-100101/1000000),[])]
theorem factor93_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor93.eval phys := by
  have he := Stage57Areas.bound132 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor93,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor94 : Polynomial := [((3321/6250),[]),
    ((-1),[7]),
    ((1),[2,7]),
    ((1),[3,6]),
    ((-1),[2,3])]
theorem factor94_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor94.eval phys := by
  have he := Stage57Areas.bound133 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor94,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor95 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]
theorem factor95_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor95.eval phys := by
  have he := Stage57Areas.bound134 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor95,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor96 : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3]),
    ((-93/1000),[])]
theorem factor96_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor96.eval phys := by
  have he := Stage57Areas.bound136 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor96,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor97 : Polynomial := [((175389861377/500000000000),[]),
    ((-1),[11]),
    ((1),[2,11]),
    ((1),[3,10]),
    ((-1),[2,3])]
theorem factor97_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor97.eval phys := by
  have he := Stage57Areas.bound137 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor97,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor98 : Polynomial := [((1),[13]),
    ((-1),[2,13]),
    ((-1),[3,12]),
    ((1),[2,3]),
    ((-25223/250000),[])]
theorem factor98_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor98.eval phys := by
  have he := Stage57Areas.bound138 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor98,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor99 : Polynomial := [((245271700993/500000000000),[]),
    ((-1),[13]),
    ((1),[2,13]),
    ((1),[3,12]),
    ((-1),[2,3])]
theorem factor99_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor99.eval phys := by
  have he := Stage57Areas.bound139 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor99,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor100 : Polynomial := [((1),[4,5]),
    ((-1),[2,5]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor100_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor100.eval phys := by
  have he := Stage57Areas.bound140 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor100,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor101 : Polynomial := [((135008759333/250000000000),[]),
    ((-1),[4,5]),
    ((1),[2,5]),
    ((-1),[2])]
theorem factor101_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor101.eval phys := by
  have he := Stage57Areas.bound141 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor101,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor102 : Polynomial := [((1),[4,7]),
    ((-1),[2,7]),
    ((-1),[6]),
    ((1),[2]),
    ((-93/1000),[])]
theorem factor102_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor102.eval phys := by
  have he := Stage57Areas.bound142 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor102,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor103 : Polynomial := [((98149/200000),[]),
    ((-1),[4,7]),
    ((1),[2,7]),
    ((1),[6]),
    ((-1),[2])]
theorem factor103_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor103.eval phys := by
  have he := Stage57Areas.bound143 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor103,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor104 : Polynomial := [((-1),[4,11]),
    ((1),[2,11]),
    ((1),[10]),
    ((-1),[2]),
    ((-279/1000),[])]
theorem factor104_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor104.eval phys := by
  have he := Stage57Areas.bound146 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor104,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor105 : Polynomial := [((223341/250000),[]),
    ((1),[4,11]),
    ((-1),[2,11]),
    ((-1),[10]),
    ((1),[2])]
theorem factor105_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor105.eval phys := by
  have he := Stage57Areas.bound147 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor105,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor106 : Polynomial := [((-1),[4,13]),
    ((1),[2,13]),
    ((1),[12]),
    ((-1),[2]),
    ((-93/1000),[])]
theorem factor106_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor106.eval phys := by
  have he := Stage57Areas.bound148 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor106,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor107 : Polynomial := [((311079/500000),[]),
    ((1),[4,13]),
    ((-1),[2,13]),
    ((-1),[12]),
    ((1),[2])]
theorem factor107_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor107.eval phys := by
  have he := Stage57Areas.bound149 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor107,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor108 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]
theorem factor108_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor108.eval phys := by
  have he := Stage57Areas.bound150 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor108,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor109 : Polynomial := [((1),[2,11]),
    ((1),[5,10]),
    ((-1),[2,5]),
    ((-329959/1000000),[])]
theorem factor109_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor109.eval phys := by
  have he := Stage57Areas.bound154 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor109,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor110 : Polynomial := [((1),[]),
    ((-1),[2,11]),
    ((-1),[5,10]),
    ((1),[2,5])]
theorem factor110_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor110.eval phys := by
  have he := Stage57Areas.bound155 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor110,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor111 : Polynomial := [((14469/20000),[]),
    ((-1),[2,13]),
    ((-1),[5,12]),
    ((1),[2,5])]
theorem factor111_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor111.eval phys := by
  have he := Stage57Areas.bound157 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor111,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor112 : Polynomial := [((-1),[6,9]),
    ((1),[2,9]),
    ((1),[7,8]),
    ((-1),[2,7]),
    ((-93/1000),[])]
theorem factor112_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor112.eval phys := by
  have he := Stage57Areas.bound158 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor112,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor113 : Polynomial := [((23159720063/50000000000),[]),
    ((1),[6,9]),
    ((-1),[2,9]),
    ((-1),[7,8]),
    ((1),[2,7])]
theorem factor113_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor113.eval phys := by
  have he := Stage57Areas.bound159 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor113,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor114 : Polynomial := [((-1),[6,11]),
    ((1),[2,11]),
    ((1),[7,10]),
    ((-1),[2,7]),
    ((-25949/200000),[])]
theorem factor114_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor114.eval phys := by
  have he := Stage57Areas.bound160 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor114,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor115 : Polynomial := [((325963/500000),[]),
    ((1),[6,11]),
    ((-1),[2,11]),
    ((-1),[7,10]),
    ((1),[2,7])]
theorem factor115_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor115.eval phys := by
  have he := Stage57Areas.bound161 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor115,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor116 : Polynomial := [((-1),[6,13]),
    ((1),[2,13]),
    ((1),[7,12]),
    ((-1),[2,7]),
    ((-100821/1000000),[])]
theorem factor116_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor116.eval phys := by
  have he := Stage57Areas.bound162 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor116,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor117 : Polynomial := [((12633/25000),[]),
    ((1),[6,13]),
    ((-1),[2,13]),
    ((-1),[7,12]),
    ((1),[2,7])]
theorem factor117_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor117.eval phys := by
  have he := Stage57Areas.bound163 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor117,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor118 : Polynomial := [((1),[8,11]),
    ((-1),[2,11]),
    ((-1),[9,10]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor118_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor118.eval phys := by
  have he := Stage57Areas.bound164 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor118,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor119 : Polynomial := [((1),[8,13]),
    ((-1),[2,13]),
    ((-1),[9,12]),
    ((1),[2,9]),
    ((-93/1000),[])]
theorem factor119_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor119.eval phys := by
  have he := Stage57Areas.bound166 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor119,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor120 : Polynomial := [((5835690811/12500000000),[]),
    ((-1),[8,13]),
    ((1),[2,13]),
    ((1),[9,12]),
    ((-1),[2,9])]
theorem factor120_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor120.eval phys := by
  have he := Stage57Areas.bound167 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor120,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor121 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-93/1000),[])]
theorem factor121_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor121.eval phys := by
  have he := Stage57Areas.bound168 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor121,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor122 : Polynomial := [((44588751/80000000),[]),
    ((-1),[10,13]),
    ((1),[2,13]),
    ((1),[11,12]),
    ((-1),[2,11])]
theorem factor122_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor122.eval phys := by
  have he := Stage57Areas.bound169 S ht (earlier57 hg)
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
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor123.eval phys := by
  have he := Stage57Areas.bound170 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor123,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor124 : Polynomial := [((-560801304221/1000000000000),[]),
    ((-1),[4,5]),
    ((1),[3,4]),
    ((1),[5])]
theorem factor124_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor124.eval phys := by
  have he := Stage57Areas.bound171 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor124,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor125 : Polynomial := [((1),[4,7]),
    ((-1),[3,4]),
    ((-1),[7]),
    ((-1),[6]),
    ((423761/500000),[]),
    ((1),[3,6])]
theorem factor125_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor125.eval phys := by
  have he := Stage57Areas.bound172 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor125,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor126 : Polynomial := [((-443063/1000000),[]),
    ((-1),[4,7]),
    ((1),[3,4]),
    ((1),[7]),
    ((1),[6]),
    ((-1),[3,6])]
theorem factor126_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor126.eval phys := by
  have he := Stage57Areas.bound173 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor126,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor127 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]
theorem factor127_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor127.eval phys := by
  have he := Stage57Areas.bound176 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor127,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor128 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]
theorem factor128_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor128.eval phys := by
  have he := Stage57Areas.bound178 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,4,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor128,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor129 : Polynomial := [((-1),[7]),
    ((-1),[5,6]),
    ((1),[5]),
    ((1),[3,6]),
    ((-5669/40000),[])]
theorem factor129_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor129.eval phys := by
  have he := Stage57Areas.bound180 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor129,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor130 : Polynomial := [((578783/1000000),[]),
    ((1),[7]),
    ((1),[5,6]),
    ((-1),[5]),
    ((-1),[3,6])]
theorem factor130_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor130.eval phys := by
  have he := Stage57Areas.bound181 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor130,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor131 : Polynomial := [((317010009147/500000000000),[]),
    ((1),[9]),
    ((1),[5,8]),
    ((-1),[5]),
    ((-1),[3,8])]
theorem factor131_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor131.eval phys := by
  have he := Stage57Areas.bound183 S ht (earlier57 hg)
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
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor132.eval phys := by
  have he := Stage57Areas.bound184 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor132,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor133 : Polynomial := [((583597/1000000),[]),
    ((-1),[11]),
    ((-1),[5,10]),
    ((1),[5]),
    ((1),[3,10])]
theorem factor133_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor133.eval phys := by
  have he := Stage57Areas.bound185 S ht (earlier57 hg)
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
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor134.eval phys := by
  have he := Stage57Areas.bound186 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor134,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor135 : Polynomial := [((397597/1000000),[]),
    ((-1),[13]),
    ((-1),[5,12]),
    ((1),[5]),
    ((1),[3,12])]
theorem factor135_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor135.eval phys := by
  have he := Stage57Areas.bound187 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,5,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor135,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor136 : Polynomial := [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10]),
    ((-147547/1000000),[])]
theorem factor136_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor136.eval phys := by
  have he := Stage57Areas.bound190 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor136,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor137 : Polynomial := [((9109/20000),[]),
    ((1),[6,11]),
    ((-1),[3,6]),
    ((-1),[11]),
    ((-1),[7,10]),
    ((1),[7]),
    ((1),[3,10])]
theorem factor137_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor137.eval phys := by
  have he := Stage57Areas.bound191 S ht (earlier57 hg)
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
    ((-24907/200000),[])]
theorem factor138_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor138.eval phys := by
  have he := Stage57Areas.bound192 S ht (earlier57 hg)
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
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor139.eval phys := by
  have he := Stage57Areas.bound194 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor139,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor140 : Polynomial := [((196513797231/1000000000000),[]),
    ((1),[8,11]),
    ((-1),[3,8]),
    ((-1),[11]),
    ((-1),[9,10]),
    ((1),[9]),
    ((1),[3,10])]
theorem factor140_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor140.eval phys := by
  have he := Stage57Areas.bound195 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor140,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor141 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]
theorem factor141_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor141.eval phys := by
  have he := Stage57Areas.bound198 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor141,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor142 : Polynomial := [((-1),[4,7]),
    ((-1),[5,6]),
    ((1),[4,5]),
    ((1),[6]),
    ((-93/1000),[])]
theorem factor142_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor142.eval phys := by
  have he := Stage57Areas.bound200 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor142,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor143 : Polynomial := [((316569/1000000),[]),
    ((1),[4,7]),
    ((1),[5,6]),
    ((-1),[4,5]),
    ((-1),[6])]
theorem factor143_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor143.eval phys := by
  have he := Stage57Areas.bound201 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor143,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor144 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]
theorem factor144_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor144.eval phys := by
  have he := Stage57Areas.bound204 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor144,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor145 : Polynomial := [((85405823543/250000000000),[]),
    ((1),[4,11]),
    ((1),[5,10]),
    ((-1),[4,5]),
    ((-1),[10])]
theorem factor145_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor145.eval phys := by
  have he := Stage57Areas.bound205 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor145,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor146 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]
theorem factor146_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor146.eval phys := by
  have he := Stage57Areas.bound206 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor146,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor147 : Polynomial := [((1),[6,11]),
    ((-1),[6]),
    ((-1),[4,11]),
    ((-1),[7,10]),
    ((1),[4,7]),
    ((1),[10]),
    ((-310953/1000000),[])]
theorem factor147_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor147.eval phys := by
  have he := Stage57Areas.bound210 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor147,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor148 : Polynomial := [((1),[6,13]),
    ((-1),[6]),
    ((-1),[4,13]),
    ((-1),[7,12]),
    ((1),[4,7]),
    ((1),[12]),
    ((-124953/1000000),[])]
theorem factor148_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor148.eval phys := by
  have he := Stage57Areas.bound212 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor148,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor149 : Polynomial := [((458581/1000000),[]),
    ((-1),[6,13]),
    ((1),[6]),
    ((1),[4,13]),
    ((1),[7,12]),
    ((-1),[4,7]),
    ((-1),[12])]
theorem factor149_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor149.eval phys := by
  have he := Stage57Areas.bound213 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,6,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor149,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor150 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]
theorem factor150_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor150.eval phys := by
  have he := Stage57Areas.bound218 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor150,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor151 : Polynomial := [((67073/200000),[]),
    ((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12])]
theorem factor151_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor151.eval phys := by
  have he := Stage57Areas.bound219 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor151,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor152 : Polynomial := [((1),[6,9]),
    ((-1),[5,6]),
    ((-1),[7,8]),
    ((1),[5,8]),
    ((-93/1000),[])]
theorem factor152_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor152.eval phys := by
  have he := Stage57Areas.bound220 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor152,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor153 : Polynomial := [((1),[6,11]),
    ((-1),[5,6]),
    ((-1),[7,10]),
    ((1),[5,10]),
    ((-329959/1000000),[])]
theorem factor153_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor153.eval phys := by
  have he := Stage57Areas.bound222 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor153,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor154 : Polynomial := [((351923/500000),[]),
    ((-1),[6,11]),
    ((1),[5,6]),
    ((1),[7,10]),
    ((-1),[5,10])]
theorem factor154_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor154.eval phys := by
  have he := Stage57Areas.bound223 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor154,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor155 : Polynomial := [((21803/25000),[]),
    ((-1),[8,11]),
    ((1),[5,8]),
    ((1),[9,10]),
    ((-1),[5,10])]
theorem factor155_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor155.eval phys := by
  have he := Stage57Areas.bound227 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor155,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor156 : Polynomial := [((-1),[10,13]),
    ((1),[5,10]),
    ((1),[11,12]),
    ((-1),[5,12]),
    ((-93/1000),[])]
theorem factor156_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor156.eval phys := by
  have he := Stage57Areas.bound230 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor156,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor157 : Polynomial := [((358807/1000000),[]),
    ((1),[10,13]),
    ((-1),[5,10]),
    ((-1),[11,12]),
    ((1),[5,12])]
theorem factor157_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor157.eval phys := by
  have he := Stage57Areas.bound231 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)] at he
  norm_num [factor157,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor158 : Polynomial := [((2423/4000),[]),
    ((-1),[8,11]),
    ((1),[7,8]),
    ((1),[6,11]),
    ((1),[9,10]),
    ((-1),[6,9]),
    ((-1),[7,10])]
theorem factor158_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor158.eval phys := by
  have he := Stage57Areas.bound233 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor158,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor159 : Polynomial := [((1),[10,13]),
    ((-1),[7,10]),
    ((-1),[6,13]),
    ((-1),[11,12]),
    ((1),[6,11]),
    ((1),[7,12]),
    ((-93/1000),[])]
theorem factor159_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor159.eval phys := by
  have he := Stage57Areas.bound236 S ht (earlier57 hg)
  simp [Endpoint.Holds] at he
  rw [← signed_areaVars_index (6,8,9) true hs (by decide) (by decide +kernel)] at he
  norm_num [factor159,IntervalCertificate.Polynomial.eval,pointAt,cloud,physical,Bracket.eval,sgArea,sarea] at he ⊢
  nlinarith only [he]

def factor160 : Polynomial := [((1),[0]),
    ((-3197/25000),[])]
theorem factor160_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor160.eval phys := by
  have he : (((3197/25000) : ℚ) : ℝ) ≤ phys 0 := (hf 0).1
  norm_num [factor160,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor161 : Polynomial := [((310847/500000),[]),
    ((-1),[0])]
theorem factor161_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor161.eval phys := by
  have he : phys 0 ≤ (((310847/500000) : ℚ) : ℝ) := (hf 0).2
  norm_num [factor161,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor162 : Polynomial := [((1),[1]),
    ((-26659/250000),[])]
theorem factor162_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor162.eval phys := by
  have he : (((26659/250000) : ℚ) : ℝ) ≤ phys 1 := (hf 1).1
  norm_num [factor162,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor163 : Polynomial := [((349/1000),[]),
    ((-1),[1])]
theorem factor163_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor163.eval phys := by
  have he : phys 1 ≤ (((349/1000) : ℚ) : ℝ) := (hf 1).2
  norm_num [factor163,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor164 : Polynomial := [((1),[2]),
    ((-135501/250000),[])]
theorem factor164_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor164.eval phys := by
  have he : (((135501/250000) : ℚ) : ℝ) ≤ phys 2 := (hf 2).1
  norm_num [factor164,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor165 : Polynomial := [((6671/8000),[]),
    ((-1),[2])]
theorem factor165_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor165.eval phys := by
  have he : phys 2 ≤ (((6671/8000) : ℚ) : ℝ) := (hf 2).2
  norm_num [factor165,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor166 : Polynomial := [((1),[3]),
    ((-416403/1000000),[])]
theorem factor166_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor166.eval phys := by
  have he : (((416403/1000000) : ℚ) : ℝ) ≤ phys 3 := (hf 3).1
  norm_num [factor166,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor167 : Polynomial := [((343849/500000),[]),
    ((-1),[3])]
theorem factor167_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor167.eval phys := by
  have he : phys 3 ≤ (((343849/500000) : ℚ) : ℝ) := (hf 3).2
  norm_num [factor167,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor168 : Polynomial := [((381801/1000000),[]),
    ((-1),[4])]
theorem factor168_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor168.eval phys := by
  have he : phys 4 ≤ (((381801/1000000) : ℚ) : ℝ) := (hf 4).2
  norm_num [factor168,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor169 : Polynomial := [((1),[]),
    ((-1),[5])]
theorem factor169_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor169.eval phys := by
  have he : phys 5 ≤ (((1) : ℚ) : ℝ) := (hf 5).2
  norm_num [factor169,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor170 : Polynomial := [((1),[6]),
    ((-49909/250000),[])]
theorem factor170_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor170.eval phys := by
  have he : (((49909/250000) : ℚ) : ℝ) ≤ phys 6 := (hf 6).1
  norm_num [factor170,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor171 : Polynomial := [((508659/1000000),[]),
    ((-1),[6])]
theorem factor171_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor171.eval phys := by
  have he : phys 6 ≤ (((508659/1000000) : ℚ) : ℝ) := (hf 6).2
  norm_num [factor171,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor172 : Polynomial := [((1),[7]),
    ((-278479/1000000),[])]
theorem factor172_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor172.eval phys := by
  have he : (((278479/1000000) : ℚ) : ℝ) ≤ phys 7 := (hf 7).1
  norm_num [factor172,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor173 : Polynomial := [((1),[]),
    ((-1),[8])]
theorem factor173_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor173.eval phys := by
  have he : phys 8 ≤ (((1) : ℚ) : ℝ) := (hf 8).2
  norm_num [factor173,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor174 : Polynomial := [((1),[9]),
    ((-3197/25000),[])]
theorem factor174_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor174.eval phys := by
  have he : (((3197/25000) : ℚ) : ℝ) ≤ phys 9 := (hf 9).1
  norm_num [factor174,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor175 : Polynomial := [((3029/6250),[]),
    ((-1),[9])]
theorem factor175_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor175.eval phys := by
  have he : phys 9 ≤ (((3029/6250) : ℚ) : ℝ) := (hf 9).2
  norm_num [factor175,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor176 : Polynomial := [((1),[10]),
    ((-399743/500000),[])]
theorem factor176_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor176.eval phys := by
  have he : (((399743/500000) : ℚ) : ℝ) ≤ phys 10 := (hf 10).1
  norm_num [factor176,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor177 : Polynomial := [((1),[]),
    ((-1),[10])]
theorem factor177_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor177.eval phys := by
  have he : phys 10 ≤ (((1) : ℚ) : ℝ) := (hf 10).2
  norm_num [factor177,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor178 : Polynomial := [((1),[11]),
    ((-145741/200000),[])]
theorem factor178_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor178.eval phys := by
  have he : (((145741/200000) : ℚ) : ℝ) ≤ phys 11 := (hf 11).1
  norm_num [factor178,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor179 : Polynomial := [((1),[]),
    ((-1),[11])]
theorem factor179_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor179.eval phys := by
  have he : phys 11 ≤ (((1) : ℚ) : ℝ) := (hf 11).2
  norm_num [factor179,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor180 : Polynomial := [((1),[12]),
    ((-425347/1000000),[])]
theorem factor180_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor180.eval phys := by
  have he : (((425347/1000000) : ℚ) : ℝ) ≤ phys 12 := (hf 12).1
  norm_num [factor180,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor181 : Polynomial := [((210161/250000),[]),
    ((-1),[12])]
theorem factor181_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor181.eval phys := by
  have he : phys 12 ≤ (((210161/250000) : ℚ) : ℝ) := (hf 12).2
  norm_num [factor181,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor182 : Polynomial := [((1),[13]),
    ((-156151/250000),[])]
theorem factor182_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor182.eval phys := by
  have he : (((156151/250000) : ℚ) : ℝ) ≤ phys 13 := (hf 13).1
  norm_num [factor182,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor183 : Polynomial := [((8959/10000),[]),
    ((-1),[13])]
theorem factor183_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor183.eval phys := by
  have he : phys 13 ≤ (((8959/10000) : ℚ) : ℝ) := (hf 13).2
  norm_num [factor183,IntervalCertificate.Polynomial.eval,physical] at he ⊢
  linarith only [he]

def factor184 : Polynomial := Stage57Coordinates.factor0
theorem factor184_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor184.eval phys := by
  exact Stage57Coordinates.factor0_nonneg S ht hi hs

def factor185 : Polynomial := Stage57Coordinates.factor1
theorem factor185_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor185.eval phys := by
  exact Stage57Coordinates.factor1_nonneg S ht hi hs

def factor186 : Polynomial := Stage57Coordinates.factor2
theorem factor186_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor186.eval phys := by
  exact Stage57Coordinates.factor2_nonneg S ht hi hs

def factor187 : Polynomial := Stage57Coordinates.factor3
theorem factor187_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor187.eval phys := by
  exact Stage57Coordinates.factor3_nonneg S ht hi hs

def factor188 : Polynomial := Stage57Coordinates.factor4
theorem factor188_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor188.eval phys := by
  exact Stage57Coordinates.factor4_nonneg S ht hi hs

def factor189 : Polynomial := Stage57Coordinates.factor5
theorem factor189_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor189.eval phys := by
  exact Stage57Coordinates.factor5_nonneg S ht hi hs

def factor190 : Polynomial := Stage57Coordinates.factor6
theorem factor190_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor190.eval phys := by
  exact Stage57Coordinates.factor6_nonneg S ht hi hs

def factor191 : Polynomial := Stage57Coordinates.factor7
theorem factor191_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor191.eval phys := by
  exact Stage57Coordinates.factor7_nonneg S ht hi hs

def factor192 : Polynomial := Stage57Coordinates.factor8
theorem factor192_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor192.eval phys := by
  exact Stage57Coordinates.factor8_nonneg S ht hi hs

def factor193 : Polynomial := Stage57Coordinates.factor9
theorem factor193_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor193.eval phys := by
  exact Stage57Coordinates.factor9_nonneg S ht hi hs

def factor194 : Polynomial := Stage57Coordinates.factor10
theorem factor194_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor194.eval phys := by
  exact Stage57Coordinates.factor10_nonneg S ht hi hs

def factor195 : Polynomial := Stage57Coordinates.factor11
theorem factor195_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor195.eval phys := by
  exact Stage57Coordinates.factor11_nonneg S ht hi hs

def factor196 : Polynomial := Stage57Coordinates.factor12
theorem factor196_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor196.eval phys := by
  exact Stage57Coordinates.factor12_nonneg S ht hi hs

def factor197 : Polynomial := Stage57Coordinates.factor13
theorem factor197_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor197.eval phys := by
  exact Stage57Coordinates.factor13_nonneg S ht hi hs

def factor198 : Polynomial := Stage57Coordinates.factor14
theorem factor198_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor198.eval phys := by
  exact Stage57Coordinates.factor14_nonneg S ht hi hs

def factor199 : Polynomial := Stage57Coordinates.factor15
theorem factor199_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor199.eval phys := by
  exact Stage57Coordinates.factor15_nonneg S ht hi hs

def factor200 : Polynomial := Stage57Coordinates.factor16
theorem factor200_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor200.eval phys := by
  exact Stage57Coordinates.factor16_nonneg S ht hi hs

def factor201 : Polynomial := Stage57Coordinates.factor17
theorem factor201_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor201.eval phys := by
  exact Stage57Coordinates.factor17_nonneg S ht hi hs

def factor202 : Polynomial := Stage57Coordinates.factor18
theorem factor202_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor202.eval phys := by
  exact Stage57Coordinates.factor18_nonneg S ht hi hs

def factor203 : Polynomial := Stage57Coordinates.factor19
theorem factor203_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor203.eval phys := by
  exact Stage57Coordinates.factor19_nonneg S ht hi hs

def factor204 : Polynomial := Stage57Coordinates.factor20
theorem factor204_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor204.eval phys := by
  exact Stage57Coordinates.factor20_nonneg S ht hi hs

def factor205 : Polynomial := Stage57Coordinates.factor21
theorem factor205_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor205.eval phys := by
  exact Stage57Coordinates.factor21_nonneg S ht hi hs

def factor206 : Polynomial := Stage57Coordinates.factor22
theorem factor206_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor206.eval phys := by
  exact Stage57Coordinates.factor22_nonneg S ht hi hs

def factor207 : Polynomial := Stage57Coordinates.factor23
theorem factor207_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor207.eval phys := by
  exact Stage57Coordinates.factor23_nonneg S ht hi hs

def factor208 : Polynomial := Stage57Coordinates.factor24
theorem factor208_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor208.eval phys := by
  exact Stage57Coordinates.factor24_nonneg S ht hi hs

def factor209 : Polynomial := Stage57Coordinates.factor25
theorem factor209_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor209.eval phys := by
  exact Stage57Coordinates.factor25_nonneg S ht hi hs

def factor210 : Polynomial := Stage57Coordinates.factor26
theorem factor210_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor210.eval phys := by
  exact Stage57Coordinates.factor26_nonneg S ht hi hs

def factor211 : Polynomial := Stage57Coordinates.factor27
theorem factor211_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor211.eval phys := by
  exact Stage57Coordinates.factor27_nonneg S ht hi hs

def factor212 : Polynomial := Stage57Coordinates.factor28
theorem factor212_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor212.eval phys := by
  exact Stage57Coordinates.factor28_nonneg S ht hi hs

def factor213 : Polynomial := Stage57Coordinates.factor29
theorem factor213_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor213.eval phys := by
  exact Stage57Coordinates.factor29_nonneg S ht hi hs

def factor214 : Polynomial := Stage57Coordinates.factor30
theorem factor214_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor214.eval phys := by
  exact Stage57Coordinates.factor30_nonneg S ht hi hs

def factor215 : Polynomial := Stage57Coordinates.factor31
theorem factor215_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor215.eval phys := by
  exact Stage57Coordinates.factor31_nonneg S ht hi hs

def factor216 : Polynomial := Stage57Coordinates.factor32
theorem factor216_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor216.eval phys := by
  exact Stage57Coordinates.factor32_nonneg S ht hi hs

def factor217 : Polynomial := Stage57Coordinates.factor33
theorem factor217_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor217.eval phys := by
  exact Stage57Coordinates.factor33_nonneg S ht hi hs

def factor218 : Polynomial := Stage57Coordinates.factor34
theorem factor218_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor218.eval phys := by
  exact Stage57Coordinates.factor34_nonneg S ht hi hs

def factor219 : Polynomial := Stage57Coordinates.factor35
theorem factor219_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor219.eval phys := by
  exact Stage57Coordinates.factor35_nonneg S ht hi hs

def factor220 : Polynomial := Stage57Coordinates.factor36
theorem factor220_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given)
    (hi : Box.Holds Stage57Coordinates.initial phys) (hf : Box.Holds Stage57Coordinates.final phys)
    (hs : AllHold (SFact.Holds W) Context17.facts) : 0 ≤ factor220.eval phys := by
  exact Stage57Coordinates.factor36_nonneg S ht hi hs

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
    factor220]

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
    .physical 220], [(22175900,[0,27]),
    (31544500,[0,41]),
    (5454900,[0,64]),
    (3331600,[0,75]),
    (9491400,[0,80]),
    (5739500,[0,136]),
    (955700,[0,138]),
    (7000200,[0,149]),
    (5919300,[0,162]),
    (6405600,[0,167]),
    (72196800,[0,171]),
    (5449700,[0,172]),
    (19244200,[0,177]),
    (3771700,[0,181]),
    (832300,[0,183]),
    (2894400,[0,201]),
    (9491400,[1,108]),
    (8438300,[1,150]),
    (16417100,[1,159]),
    (161900,[2,83]),
    (361000,[2,139]),
    (38969500,[3,159]),
    (120305800,[3,183]),
    (31544500,[4,21]),
    (16190400,[4,28]),
    (1218500,[4,65]),
    (6076800,[4,67]),
    (87600,[4,70]),
    (4236400,[4,73]),
    (4887000,[4,74]),
    (2021100,[4,86]),
    (2021100,[4,95]),
    (8894100,[4,137]),
    (4378100,[4,147]),
    (2021100,[4,158]),
    (9895500,[4,176]),
    (28058700,[4,179]),
    (352700,[4,183]),
    (2021100,[5,55]),
    (1660000,[5,139]),
    (2781800,[6,14]),
    (3562000,[6,28]),
    (1142500,[6,63]),
    (3625900,[6,93]),
    (6484800,[6,102]),
    (4071500,[6,126]),
    (26307000,[6,133]),
    (2277000,[6,135]),
    (34650000,[6,150]),
    (8581500,[6,156]),
    (8503500,[6,164]),
    (6085500,[6,177]),
    (6271200,[6,181]),
    (8054000,[6,183]),
    (408000,[6,194]),
    (2839100,[6,200]),
    (2021100,[7,156]),
    (563800,[8,121]),
    (2192000,[8,126]),
    (218500,[8,164]),
    (25121000,[8,183]),
    (2635900,[9,128]),
    (28762700,[10,14]),
    (2423400,[10,28]),
    (8598400,[10,63]),
    (9491400,[10,76]),
    (3850100,[10,93]),
    (3771700,[10,102]),
    (419479300,[10,137]),
    (62900,[10,150]),
    (2499700,[10,167]),
    (3178200,[10,200]),
    (22175900,[11,26]),
    (22534200,[11,43]),
    (4950800,[11,156]),
    (3997500,[12,73]),
    (711700,[12,83]),
    (2669000,[12,139]),
    (6754000,[13,156]),
    (1381100,[15,146]),
    (2781800,[16,46]),
    (4077300,[16,150]),
    (7569100,[16,159]),
    (8328100,[16,179]),
    (7569100,[17,83]),
    (2669000,[18,139]),
    (6213500,[18,159]),
    (2021100,[19,73]),
    (2990500,[19,128]),
    (2021100,[19,152]),
    (5644900,[19,174]),
    (2423400,[20,43]),
    (16985700,[20,70]),
    (1979100,[20,156]),
    (1196700,[20,159]),
    (1196700,[21,83]),
    (1979100,[21,146]),
    (1017000,[22,139]),
    (64435800,[23,87]),
    (2339000,[23,164]),
    (7456600,[23,196]),
    (60368400,[24,73]),
    (3530900,[24,195]),
    (109566600,[25,26]),
    (3668200,[25,108]),
    (27605600,[25,159]),
    (358400,[26,30]),
    (154854500,[26,38]),
    (1382800,[26,56]),
    (1280200,[26,57]),
    (242300,[26,75]),
    (26492400,[26,78]),
    (8839800,[26,81]),
    (1737700,[26,85]),
    (481447000,[26,87]),
    (6957700,[26,92]),
    (1814500,[26,101]),
    (18686400,[26,104]),
    (27809200,[26,109]),
    (1737700,[26,120]),
    (10472300,[26,132]),
    (52926000,[26,140]),
    (25622100,[26,176]),
    (6271200,[26,180]),
    (282100,[26,182]),
    (97964400,[26,187]),
    (132100800,[26,188]),
    (127961600,[26,189]),
    (108002100,[26,190]),
    (4430800,[26,192]),
    (3511400,[26,196]),
    (1737700,[27,55]),
    (403769100,[27,83]),
    (161198400,[28,36]),
    (2639500,[28,166]),
    (19536500,[28,170]),
    (619100,[29,70]),
    (5092500,[29,73]),
    (413500,[31,73]),
    (767900,[31,128]),
    (482200,[31,137]),
    (612900,[31,200]),
    (767900,[31,201]),
    (5578500,[32,108]),
    (413500,[32,150]),
    (24718100,[32,179]),
    (3134500,[32,183]),
    (1017000,[33,139]),
    (1181500,[34,146]),
    (4206400,[34,156]),
    (2385900,[35,108]),
    (25121000,[35,179]),
    (25926700,[36,73]),
    (51261000,[37,139]),
    (13129600,[38,70]),
    (2021100,[38,95]),
    (1405000,[38,128]),
    (4819500,[38,200]),
    (16038500,[39,83]),
    (30762900,[39,108]),
    (10983700,[39,150]),
    (3178200,[40,200]),
    (14120900,[41,144]),
    (15601600,[41,150]),
    (16446900,[41,159]),
    (4080500,[42,179]),
    (17948300,[43,61]),
    (2021100,[43,65]),
    (427357900,[43,66]),
    (2413300,[43,71]),
    (1737700,[43,85]),
    (14764800,[43,91]),
    (8839800,[43,93]),
    (1576300,[43,98]),
    (1834600,[43,105]),
    (1270800,[43,114]),
    (283400,[43,119]),
    (4553700,[43,124]),
    (648000,[43,140]),
    (5225200,[43,145]),
    (8435000,[43,187]),
    (180170500,[43,188]),
    (178914200,[43,189]),
    (4435700,[43,190]),
    (2610700,[43,192]),
    (611000,[43,200]),
    (787900,[44,61]),
    (59400,[44,73]),
    (2021100,[44,77]),
    (5735200,[44,78]),
    (6271200,[44,163]),
    (2021100,[45,83]),
    (2021100,[45,108]),
    (4335400,[46,52]),
    (767900,[46,59]),
    (27039300,[46,70]),
    (17643600,[46,74]),
    (1902900,[46,147]),
    (1018800,[46,153]),
    (2021100,[46,158]),
    (7771900,[46,172]),
    (2781800,[46,193]),
    (16446900,[47,83]),
    (5667500,[48,70]),
    (6684200,[49,108]),
    (9258100,[49,144]),
    (2767800,[49,146]),
    (4296600,[49,179]),
    (1329700,[50,70]),
    (543400,[51,128]),
    (20536100,[51,179]),
    (211000,[52,139]),
    (1312500,[53,87]),
    (2541600,[54,83]),
    (361400,[55,96]),
    (2021100,[55,153]),
    (5450600,[55,162]),
    (34886500,[55,167]),
    (8102200,[55,177]),
    (144697600,[55,178]),
    (1297300,[55,185]),
    (103332400,[55,192]),
    (21242000,[56,108]),
    (2377600,[57,70]),
    (333700,[58,179]),
    (226900,[59,146]),
    (37272100,[59,159]),
    (7202200,[60,83]),
    (2634800,[60,121]),
    (3533800,[60,166]),
    (2210600,[60,169]),
    (1325200,[60,200]),
    (1325200,[60,201]),
    (574670,[60,210]),
    (5441500,[61,159]),
    (6820,[62,210]),
    (361400,[64,95]),
    (6754300,[64,108]),
    (1737700,[64,159]),
    (2204700,[64,179]),
    (62900,[66,159]),
    (3493600,[68,83]),
    (1297300,[69,150]),
    (14255500,[69,179]),
    (3581200,[70,78]),
    (922300,[70,100]),
    (725600,[70,123]),
    (5135700,[70,134]),
    (17514700,[70,164]),
    (7264000,[70,176]),
    (10099500,[70,179]),
    (6224500,[70,180]),
    (922300,[70,196]),
    (18500,[70,208]),
    (1438320,[70,209]),
    (2413300,[71,83]),
    (151000,[71,139]),
    (128300,[71,159]),
    (1737700,[72,137]),
    (18397000,[73,94]),
    (6787200,[73,99]),
    (1953000,[73,106]),
    (4918500,[73,110]),
    (4342200,[73,115]),
    (1387500,[73,122]),
    (3342600,[73,142]),
    (129700,[73,146]),
    (4918500,[73,156]),
    (9230700,[73,165]),
    (8237300,[73,172]),
    (8102200,[73,173]),
    (22297400,[73,182]),
    (104113200,[73,193]),
    (503660,[73,209]),
    (9882300,[74,108]),
    (2419000,[76,160]),
    (7295300,[78,200]),
    (151000,[79,139]),
    (1270800,[81,81]),
    (8367300,[81,121]),
    (6026000,[81,146]),
    (49238500,[82,128]),
    (10967400,[83,90]),
    (1957400,[83,92]),
    (1196700,[83,109]),
    (43765700,[83,127]),
    (2021100,[83,131]),
    (25916000,[83,132]),
    (1871000,[83,139]),
    (62900,[83,141]),
    (5529700,[83,185]),
    (18665400,[83,187]),
    (31900600,[83,188]),
    (32197600,[83,189]),
    (14665000,[83,190]),
    (2021100,[84,159]),
    (1297300,[84,195]),
    (1196700,[87,121]),
    (150971400,[87,160]),
    (62900,[88,128]),
    (62900,[88,159]),
    (1264500,[89,156]),
    (9857900,[89,159]),
    (1430600,[90,144]),
    (1393200,[91,195]),
    (361400,[92,95]),
    (34292000,[92,139]),
    (17810500,[92,159]),
    (37323000,[93,139]),
    (361400,[95,109]),
    (1016900,[95,126]),
    (14225200,[95,130]),
    (1016900,[95,147]),
    (12204100,[95,153]),
    (5033600,[95,175]),
    (8252700,[95,176]),
    (339029000,[95,178]),
    (5644900,[95,188]),
    (5074500,[95,190]),
    (17501700,[95,191]),
    (323202600,[95,192]),
    (13504400,[96,152]),
    (2819900,[96,155]),
    (228800,[96,156]),
    (52266300,[96,199]),
    (150500,[96,202]),
    (720800,[97,144]),
    (242614500,[97,166]),
    (682500,[97,183]),
    (361400,[97,200]),
    (80100,[99,201]),
    (120932800,[101,156]),
    (25458800,[101,179]),
    (915400,[102,144]),
    (2541600,[103,159]),
    (21242000,[104,108]),
    (151000,[104,139]),
    (12015700,[104,156]),
    (2717500,[104,159]),
    (31104500,[106,156]),
    (6092600,[107,144]),
    (3549300,[108,128]),
    (38678100,[108,132]),
    (50978000,[108,140]),
    (6060800,[108,176]),
    (390700,[108,180]),
    (583000,[108,182]),
    (21242000,[108,187]),
    (36554100,[108,188]),
    (37428800,[108,189]),
    (4404500,[108,190]),
    (20777100,[108,191]),
    (6684200,[108,196]),
    (6684200,[108,198]),
    (8354500,[108,199]),
    (126026500,[109,146]),
    (1376200,[110,127]),
    (1659200,[110,156]),
    (151000,[111,139]),
    (105625200,[111,144]),
    (33083500,[111,150]),
    (1737700,[112,123]),
    (1737700,[113,144]),
    (1183900,[115,128]),
    (151000,[116,139]),
    (3330300,[116,195]),
    (4174500,[117,133]),
    (720800,[118,127]),
    (16660200,[118,167]),
    (18282900,[121,144]),
    (31104500,[121,146]),
    (732500,[125,146]),
    (1508900,[127,156]),
    (1380900,[127,160]),
    (206600,[127,177]),
    (8102200,[127,202]),
    (1694700,[128,147]),
    (332700,[128,153]),
    (7130800,[128,165]),
    (6067800,[128,171]),
    (38100,[128,172]),
    (129800,[128,205]),
    (3487500,[129,146]),
    (15283000,[129,179]),
    (15080700,[129,195]),
    (4427700,[133,142]),
    (1737700,[133,158]),
    (2535800,[133,179]),
    (361000,[137,139]),
    (5518200,[137,162]),
    (570000,[139,147]),
    (1738000,[139,153]),
    (323203000,[139,184]),
    (1297000,[139,185]),
    (43234000,[139,188]),
    (48879000,[139,189]),
    (9550000,[139,190]),
    (76300,[141,160]),
    (998900,[141,195]),
    (1088300,[142,195]),
    (3683300,[142,200]),
    (2427200,[143,150]),
    (464600,[144,145]),
    (35221900,[144,164]),
    (4819300,[144,169]),
    (6331200,[144,171]),
    (4506100,[144,172]),
    (1731100,[144,177]),
    (15861100,[144,196]),
    (4805900,[144,199]),
    (566900,[146,146]),
    (3487500,[146,169]),
    (421500,[146,185]),
    (5998600,[146,186]),
    (5611900,[146,187]),
    (4162900,[146,188]),
    (4868600,[146,196]),
    (52900,[146,198]),
    (281000,[146,206]),
    (16446900,[148,156]),
    (566900,[150,151]),
    (111849300,[150,160]),
    (7771900,[150,172]),
    (2074300,[150,196]),
    (13083600,[150,197]),
    (3005900,[150,200]),
    (1648300,[153,200]),
    (3487500,[154,156]),
    (566900,[156,157]),
    (4662600,[156,165]),
    (2390000,[156,190]),
    (955800,[156,191]),
    (612500,[159,184]),
    (4847400,[159,187]),
    (46820800,[159,188]),
    (38169000,[159,189]),
    (11538500,[159,190]),
    (2663200,[159,191]),
    (18571200,[159,198]),
    (294200,[159,201]),
    (23830200,[160,177]),
    (5888500,[160,181]),
    (172853000,[161,195]),
    (1215500,[163,195]),
    (73645100,[164,169]),
    (97292100,[165,174]),
    (42031200,[165,179]),
    (10125300,[165,206]),
    (4273500,[166,169]),
    (113242900,[166,173]),
    (1819300,[166,200]),
    (5033600,[166,204]),
    (112788100,[168,179]),
    (2294600,[169,196]),
    (2826800,[170,179]),
    (57675400,[170,200]),
    (5760500,[171,195]),
    (2259100,[172,196]),
    (52826200,[173,179]),
    (5457000,[173,193]),
    (14474000,[173,200]),
    (52826200,[174,177]),
    (5033600,[174,203]),
    (5033600,[174,204]),
    (8040700,[175,195]),
    (151346000,[176,200]),
    (335700,[177,177]),
    (56200700,[177,195]),
    (76964500,[177,199]),
    (358700,[178,179]),
    (8349400,[179,193]),
    (782700,[181,195]),
    (754500,[183,195]),
    (352400,[183,200]),
    (11987300,[193,195]),
    (248700,[195,195]),
    (2402700,[195,199]),
    (8102200,[195,202]),
    (376100,[195,204]),
    (2233600,[195,205]),
    (2021100,[195,207]),
    (20908700,[196,200]),
    (1325200,[199,199]),
    (8102200,[199,202]),
    (1557200,[179,211]),
    (91700,[179,212]),
    (2992000,[179,213]),
    (1450200,[179,214]),
    (19726800,[179,215]),
    (58504100,[179,216]),
    (28071200,[167,217]),
    (467333100,[174,217]),
    (667200,[179,218]),
    (10641200,[179,219]),
    (853600,[166,220])]⟩

theorem combination_checked : combination.check factors Stage57Coordinates.final = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hg : AllHold (SFact.Holds W) Context17.given) : False := by
  have hi := Stage57Coordinates.initial_holds S ht hg
  have hf := Stage57Coordinates.final_holds S ht hg
  have hs := Context17.facts_hold S ht hg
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
    factor220_nonneg S ht hg hi hf hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage57Weighted
