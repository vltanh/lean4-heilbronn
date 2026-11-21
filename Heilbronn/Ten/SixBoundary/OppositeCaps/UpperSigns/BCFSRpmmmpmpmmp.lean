module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmpmpmm

/-! The scalar contradiction of the BC/FS route Rpmmmpmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmpmpmmp

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.CentralPairThreeCaps (Combination)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.BC_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (5,6,2) false, Bracket.fact (7,3,9) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (6,0,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-191776692531/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-13611522893/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-58628941841/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-27265025753/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((274721023/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-136584539699/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-7145698047/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-87755438633/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((35365173951/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (7,3,9) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (6,0,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: (Bracket.fact (5,6,2) false) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨459, false, (381998103011/1000000000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (745879/1000000)⟩, ⟨135, false, (54711/62500)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨128, false, (826745473851/1000000000000)⟩, ⟨259, false, (745879/1000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨248, false, (324802949863/500000000000)⟩, ⟨245, false, (653895705371/1000000000000)⟩, ⟨239, false, (745879/1000000)⟩, ⟨123, false, (326442149019/500000000000)⟩, ⟨235, false, (745879/1000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨45, false, (3206276027/5000000000)⟩, ⟨39, false, (12850202187/15625000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨34, false, (1303197267/1562500000)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (4222985289/15625000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131396521509/1000000000000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨345, true, (7789/62500)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (346104294629/1000000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨245, true, (898115259/5000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (366356969829/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (105380977049/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (10304439323/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((10304439323/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (466357/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((466357/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (381998103011/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((381998103011/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (466357/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((466357/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (745879/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((745879/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (54711/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((54711/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (263666041777/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((263666041777/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (826745473851/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((826745473851/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (745879/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((745879/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (409947912883/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((409947912883/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (82225257437/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((82225257437/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (324802949863/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((324802949863/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (653895705371/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((653895705371/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (745879/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((745879/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (326442149019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((326442149019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (745879/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((745879/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (16240023467/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((16240023467/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (3206276027/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((3206276027/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (12850202187/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((12850202187/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (106692020493/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((106692020493/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (54711/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((54711/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (1303197267/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1303197267/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (113069818401/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((113069818401/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (4222985289/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-4222985289/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (131396521509/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-131396521509/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (533643/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-533643/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (7789/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-7789/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (346104294629/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-346104294629/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (533643/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-533643/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (898115259/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-898115259/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (366356969829/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-366356969829/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (105380977049/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-105380977049/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,8⟩
def clause : Clause := [[(-1,[124, 268]), (-1,[246, 128]), (1,[248, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,8,9⟩
def clause : Clause := [[(1,[35, 389]), (-1,[38, 359]), (-1,[39, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,5,8⟩
def clause : Clause := [[(-1,[24, 458]), (-1,[45, 248]), (1,[48, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,3,4,5,6⟩
def clause : Clause := [[(-1,[349, 569]), (1,[359, 469]), (-1,[369, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 5 1 9
def clause : Clause := [[(1,[135, 249]), (-1,[159, 234]), (-1,[139, 245]), (-1,[359, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (1,[168, 35]), (-1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 5 2 4 1 6
def clause : Clause := [[(-1,[124, 356]), (1,[146, 235]), (-1,[126, 345]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 4 5 7 9
def clause : Clause := [[(-1,[457, 139]), (-1,[579, 134]), (-1,[479, 135]), (1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 4 5 1 9
def clause : Clause := [[(-1,[145, 369]), (-1,[159, 346]), (1,[149, 356]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 2 4 6 8
def clause : Clause := [[(-1,[246, 389]), (1,[468, 239]), (-1,[268, 349]), (-1,[248, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 5 3 1 6 9
def clause : Clause := [[(-1,[136, 459]), (-1,[169, 345]), (-1,[369, 145]), (1,[139, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(-1,[35, 479]), (1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(-1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 9 0 5 6 7
def clause : Clause := [[(-1,[56, 479]), (-1,[567, 49]), (1,[67, 459]), (-1,[57, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (9,1,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (2,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C54

namespace C55
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C55

namespace C56
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C56

namespace C57
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [((249/1000),[]), (-1,[(5,9,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := earSupportTerms (1,9,5,4,3) false (56169/40000)
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,0,2,3,7⟩
def clause : Clause := [[(-1,[12, 137]), (1,[13, 127]), (-1,[17, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(-1,[123, 156]), (-1,[125, 136]), (1,[126, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 6 2 4 5 8
def clause : Clause := [[(-1,[245, 68]), (-1,[458, 26]), (1,[258, 46]), (-1,[248, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 3 1 0 4 5 9
def clause : Clause := [[(-1,[45, 139]), (-1,[459, 13]), (-1,[59, 134]), (1,[49, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 1 2 5 6 7
def clause : Clause := [[(-1,[256, 137]), (-1,[567, 123]), (1,[267, 135]), (-1,[257, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 3 7 2 4 1 6
def clause : Clause := [[(-1,[124, 367]), (1,[146, 237]), (-1,[126, 347]), (-1,[246, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 9 0 2 5 7
def clause : Clause := [[(-1,[25, 479]), (-1,[257, 49]), (-1,[57, 249]), (1,[27, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 5 6 3 4 1 8
def clause : Clause := [[(1,[134, 568]), (-1,[148, 356]), (-1,[138, 456]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 1 9 0 2 3 5
def clause : Clause := [[(1,[23, 159]), (-1,[235, 19]), (1,[35, 129]), (-1,[25, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(1,[23]), (1,[13]), (-1,[12]), (-1,[123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(-1,[123]), (1,[126]), (1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(1,[135]), (-1,[139]), (-1,[359]), (1,[159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(1,[36, 156]), (-1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (1,[256, 146]), (-1,[126, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (-1,[137, 479]), (1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 9 4 1 6 7
def clause : Clause := [[(-1,[146, 79]), (1,[167, 49]), (-1,[467, 19]), (-1,[147, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 5 0 3 1 7
def clause : Clause := [[(-1,[13, 257]), (-1,[137, 25]), (-1,[17, 235]), (1,[37, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(1,[137, 259]), (-1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 3 1 2 4 5 9
def clause : Clause := [[(-1,[245, 139]), (-1,[459, 123]), (-1,[259, 134]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,2,3,7)
def clause : Clause := [[(1,[23]), (1,[37]), (-1,[27]), (-1,[237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C53.terms (by simpa [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C54.terms (by simpa [C54.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C55.terms (by
      have h := p.upper_area.1
      norm_num [C55.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C56.terms (by
      have h := p.upper_area.2
      norm_num [C56.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C57.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C57.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C58.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have hO := p.occupied_ear 4 1 (by decide) (triangleTests_sound (a := 4) (b := 5) (c := 9) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 4) (j := 5) (by decide) hO
      change sarea (W 5) (W 9) (W 1) < 249/1000 at hcap
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 9 5 4 3 false (38/125) (66/125) (353/1000) (56169/40000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (353/1000) (7789/62500) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (7789/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmmpmpmm.Stage1.terminalBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-7789/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 65, 52], ⟨25, true, (14569/50000)⟩⟩, ⟨.polynomial 1, [79, 68, 78, 73, 25], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [79, 56, 76, 58, 10], ⟨24, true, (211471/1000000)⟩⟩, ⟨.polynomial 3, [59, 52, 58, 54, 15], ⟨126, true, (5817/50000)⟩⟩, ⟨.polynomial 4, [76, 49, 74, 52, 26], ⟨358, true, (3721/31250)⟩⟩, ⟨.polynomial 5, [75, 47, 74, 0, 26], ⟨389, true, (126873/1000000)⟩⟩, ⟨.polynomial 6, [53, 43, 50, 47, 10], ⟨346, true, (108353/1000000)⟩⟩, ⟨.polynomial 7, [50, 44, 49, 48, 11], ⟨356, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (131143/1000000)⟩, ⟨346, true, (108353/1000000)⟩, ⟨389, true, (126873/1000000)⟩, ⟨358, true, (3721/31250)⟩, ⟨126, true, (5817/50000)⟩, ⟨24, true, (211471/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨25, true, (14569/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [5, 42, 76, 62, 21], ⟨48, true, (74559/500000)⟩⟩, ⟨.polynomial 9, [57, 41, 56, 42, 12], ⟨349, true, (172053/500000)⟩⟩, ⟨.polynomial 10, [82, 62, 75, 69, 34], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 11, [79, 40, 78, 44, 14], ⟨59, true, (4451/40000)⟩⟩, ⟨.polynomial 12, [60, 41, 55, 45, 15], ⟨359, true, (11001/25000)⟩⟩, ⟨.polynomial 13, [90, 45, 75, 69, 20], ⟨14, true, (55257/500000)⟩⟩, ⟨.polynomial 14, [12, 43, 76, 57, 18], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 15, [5, 44, 55, 48, 20], ⟨149, true, (73633/500000)⟩⟩]
def state1 : List Endpoint := [⟨149, true, (73633/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (55257/500000)⟩, ⟨359, true, (11001/25000)⟩, ⟨59, true, (4451/40000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨349, true, (172053/500000)⟩, ⟨48, true, (74559/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [6, 43, 53, 49, 21], ⟨469, true, (163501/1000000)⟩⟩, ⟨.polynomial 17, [46, 88, 57, 83, 4, 81, 23], ⟨69, true, (145553/1000000)⟩⟩, ⟨.polynomial 18, [47, 78, 58, 75, 5, 74, 24], ⟨249, true, (71029/200000)⟩⟩, ⟨.polynomial 19, [60, 0, 56, 75, 59, 74, 36], ⟨169, true, (83593/500000)⟩⟩, ⟨.polynomial 20, [55, 70, 46, 76, 51, 73, 22], ⟨127, true, (236821/1000000)⟩⟩, ⟨.polynomial 21, [69, 97, 89, 79, 93, 76, 43], ⟨256, true, (12239/100000)⟩⟩, ⟨.polynomial 22, [86, 17, 83, 65, 85, 14, 43], ⟨168, true, (100313/1000000)⟩⟩, ⟨.polynomial 23, [79, 15, 19, 71, 78, 66, 39], ⟨146, true, (49949/250000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (49949/250000)⟩, ⟨168, true, (100313/1000000)⟩, ⟨256, true, (12239/100000)⟩, ⟨127, true, (236821/1000000)⟩, ⟨169, true, (83593/500000)⟩, ⟨249, true, (71029/200000)⟩, ⟨69, true, (145553/1000000)⟩, ⟨469, true, (163501/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [49, 72, 55, 67, 8, 13, 29], ⟨147, true, (127963/1000000)⟩⟩, ⟨.polynomial 25, [60, 65, 51, 72, 56, 68, 27], ⟨137, true, (183401/500000)⟩⟩, ⟨.polynomial 26, [62, 63, 55, 19, 59, 67, 27], ⟨356, true, (66441/500000)⟩⟩, ⟨.polynomial 27, [82, 21, 76, 17, 81, 64, 41], ⟨468, true, (93511/1000000)⟩⟩, ⟨.polynomial 28, [69, 61, 8, 76, 65, 64, 32], ⟨456, true, (26351/250000)⟩⟩, ⟨.polynomial 29, [28, 4, 81, 15, 94, 85, 32], ⟨27, true, (208407/1000000)⟩⟩, ⟨.polynomial 30, [108, 1, 102, 85, 29, 23, 46], ⟨46, true, (71001/500000)⟩⟩, ⟨.polynomial 31, [103, 62, 19, 77, 100, 66, 36], ⟨47, true, (140921/1000000)⟩⟩]
def state3 : List Endpoint := [⟨47, true, (140921/1000000)⟩, ⟨46, true, (71001/500000)⟩, ⟨27, true, (208407/1000000)⟩, ⟨456, true, (26351/250000)⟩, ⟨468, true, (93511/1000000)⟩, ⟨356, true, (66441/500000)⟩, ⟨137, true, (183401/500000)⟩, ⟨147, true, (127963/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨47, true, (140921/1000000)⟩, ⟨46, true, (71001/500000)⟩, ⟨27, true, (208407/1000000)⟩, ⟨468, true, (93511/1000000)⟩, ⟨356, true, (66441/500000)⟩, ⟨137, true, (183401/500000)⟩, ⟨146, true, (49949/250000)⟩, ⟨168, true, (100313/1000000)⟩, ⟨256, true, (12239/100000)⟩, ⟨127, true, (236821/1000000)⟩, ⟨169, true, (83593/500000)⟩, ⟨69, true, (145553/1000000)⟩, ⟨469, true, (163501/1000000)⟩, ⟨149, true, (73633/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (55257/500000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨349, true, (172053/500000)⟩, ⟨48, true, (74559/500000)⟩, ⟨346, true, (108353/1000000)⟩, ⟨126, true, (5817/50000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨459, false, (381998103011/1000000000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (745879/1000000)⟩, ⟨135, false, (54711/62500)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨259, false, (745879/1000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨239, false, (745879/1000000)⟩, ⟨123, false, (326442149019/500000000000)⟩, ⟨235, false, (745879/1000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨45, false, (3206276027/5000000000)⟩, ⟨39, false, (12850202187/15625000000)⟩, ⟨38, false, (106692020493/200000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131396521509/1000000000000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨345, true, (7789/62500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (366356969829/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23, 25, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 84, 87, 88, 90, 93, 94, 95, 97, 98, 103, 104, 105, 108, 109, 110] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [57, 48, 46, 59, 55, 51, 27], ⟨147, true, (137701/1000000)⟩⟩, ⟨.polynomial 33, [74, 14, 15, 18, 22, 50, 29], ⟨49, true, (192949/1000000)⟩⟩, ⟨.polynomial 34, [73, 50, 47, 0, 72, 14, 26], ⟨67, true, (9669/62500)⟩⟩, ⟨.polynomial 35, [64, 46, 60, 51, 63, 47, 28], ⟨379, true, (134833/500000)⟩⟩, ⟨.polynomial 36, [6, 74, 67], ⟨25, true, (394407/1000000)⟩⟩, ⟨.polynomial 37, [77, 2, 59], ⟨37, true, (10647/31250)⟩⟩, ⟨.polynomial 38, [78, 17, 58], ⟨39, true, (331553/1000000)⟩⟩, ⟨.polynomial 39, [7, 77, 58], ⟨45, true, (326921/1000000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (326921/1000000)⟩, ⟨39, true, (331553/1000000)⟩, ⟨37, true, (10647/31250)⟩, ⟨25, true, (394407/1000000)⟩, ⟨379, true, (134833/500000)⟩, ⟨67, true, (9669/62500)⟩, ⟨49, true, (192949/1000000)⟩, ⟨147, true, (137701/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [78, 5, 53], ⟨56, true, (10647/31250)⟩⟩, ⟨.polynomial 41, [75, 73, 28], ⟨234, true, (294353/1000000)⟩⟩, ⟨.polynomial 42, [76, 18, 14], ⟨235, true, (21767/62500)⟩⟩, ⟨.polynomial 43, [75, 73, 14], ⟨248, true, (279511/1000000)⟩⟩, ⟨.polynomial 44, [75, 21, 59], ⟨125, true, (422821/1000000)⟩⟩, ⟨.polynomial 45, [33, 75, 20], ⟨128, true, (309653/1000000)⟩⟩, ⟨.polynomial 46, [30, 10, 58], ⟨359, true, (493809/1000000)⟩⟩, ⟨.polynomial 47, [71, 68, 22], ⟨138, true, (286313/1000000)⟩⟩]
def state5 : List Endpoint := [⟨138, true, (286313/1000000)⟩, ⟨359, true, (493809/1000000)⟩, ⟨128, true, (309653/1000000)⟩, ⟨125, true, (422821/1000000)⟩, ⟨248, true, (279511/1000000)⟩, ⟨235, true, (21767/62500)⟩, ⟨234, true, (294353/1000000)⟩, ⟨56, true, (10647/31250)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [72, 68, 26], ⟨139, true, (176593/500000)⟩⟩, ⟨.polynomial 49, [68, 16, 64], ⟨145, true, (323701/1000000)⟩⟩, ⟨.polynomial 50, [1, 51], ⟨129, true, (47837/500000)⟩⟩, ⟨.polynomial 51, [14, 49], ⟨29, true, (106841/1000000)⟩⟩, ⟨.polynomial 52, [12, 44], ⟨49, true, (40969/200000)⟩⟩, ⟨.polynomial 53, [11], ⟨123, true, (294353/1000000)⟩⟩, ⟨.polynomial 54, [36], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 55, [5], ⟨134, false, (676299/1000000)⟩⟩]
def state6 : List Endpoint := [⟨134, false, (676299/1000000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (294353/1000000)⟩, ⟨49, true, (40969/200000)⟩, ⟨29, true, (106841/1000000)⟩, ⟨129, true, (47837/500000)⟩, ⟨145, true, (323701/1000000)⟩, ⟨139, true, (176593/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [81], ⟨345, false, (153/500)⟩⟩, ⟨.polynomial 57, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 58, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 59, [], ⟨159, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [70, 91, 98, 30, 105, 68], ⟨37, false, (626871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [71, 92, 99, 31, 3, 64], ⟨237, false, (578377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,1, false⟩, [72, 93, 100, 32, 106, 62], ⟨127, false, (147017/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 94, 101, 33, 104, 20], ⟨357, true, (439/3125)⟩⟩]
def state7 : List Endpoint := [⟨357, true, (439/3125)⟩, ⟨127, false, (147017/250000)⟩, ⟨237, false, (578377/1000000)⟩, ⟨37, false, (626871/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [74, 95, 102, 34, 9, 10, 60], ⟨137, false, (292599/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [75, 96, 103, 35, 51, 21, 83], ⟨478, true, (62851/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [76, 97, 104, 36, 103, 20, 56], ⟨178, false, (136967/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 39, 26, 107, 103, 18, 81], ⟨169, true, (97133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [76, 4, 106, 30, 104, 19, 82], ⟨179, true, (60321/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 2,1, false⟩, [8, 91, 34, 109, 113, 71, 6], ⟨126, false, (532613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,3, true⟩, [77, 91, 105, 110, 12, 11], ⟨236, false, (205591/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,5, false⟩, [77, 91, 50, 111, 112, 24], ⟨356, true, (134319/1000000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (134319/1000000)⟩, ⟨236, false, (205591/1000000)⟩, ⟨126, false, (532613/1000000)⟩, ⟨179, true, (60321/500000)⟩, ⟨169, true, (97133/500000)⟩, ⟨178, false, (136967/250000)⟩, ⟨478, true, (62851/500000)⟩, ⟨137, false, (292599/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨356, true, (134319/1000000)⟩, ⟨236, false, (205591/1000000)⟩, ⟨126, false, (532613/1000000)⟩, ⟨179, true, (60321/500000)⟩, ⟨169, true, (97133/500000)⟩, ⟨178, false, (136967/250000)⟩, ⟨478, true, (62851/500000)⟩, ⟨137, false, (292599/500000)⟩, ⟨357, true, (439/3125)⟩, ⟨127, false, (147017/250000)⟩, ⟨237, false, (578377/1000000)⟩, ⟨37, false, (626871/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (676299/1000000)⟩, ⟨13, true, (21567/200000)⟩, ⟨123, true, (294353/1000000)⟩, ⟨49, true, (40969/200000)⟩, ⟨29, true, (106841/1000000)⟩, ⟨129, true, (47837/500000)⟩, ⟨145, true, (323701/1000000)⟩, ⟨139, true, (176593/500000)⟩, ⟨138, true, (286313/1000000)⟩, ⟨359, true, (493809/1000000)⟩, ⟨125, true, (422821/1000000)⟩, ⟨248, true, (279511/1000000)⟩, ⟨234, true, (294353/1000000)⟩, ⟨45, true, (326921/1000000)⟩, ⟨39, true, (331553/1000000)⟩, ⟨25, true, (394407/1000000)⟩, ⟨379, true, (134833/500000)⟩, ⟨147, true, (137701/1000000)⟩, ⟨47, true, (140921/1000000)⟩, ⟨46, true, (71001/500000)⟩, ⟨137, true, (183401/500000)⟩, ⟨146, true, (49949/250000)⟩, ⟨256, true, (12239/100000)⟩, ⟨127, true, (236821/1000000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (55257/500000)⟩, ⟨349, true, (172053/500000)⟩, ⟨346, true, (108353/1000000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨459, false, (381998103011/1000000000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (745879/1000000)⟩, ⟨135, false, (54711/62500)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨234, false, (16240023467/25000000000)⟩, ⟨45, false, (3206276027/5000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨345, true, (7789/62500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (366356969829/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 32, 33, 35, 36, 39, 40, 41, 45, 46, 48, 49, 54, 55, 57, 59, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 76, 77, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 113, 114, 115, 116, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [54, 64, 80, 33, 83, 75, 37], ⟨267, true, (49729/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 43, 76, 78, 31, 82, 29], ⟨56, true, (39073/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [55, 44, 77, 79, 86, 18, 42], ⟨16, true, (97631/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,9, true⟩, [56, 45, 78, 80, 22, 32, 21], ⟨69, true, (76521/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [57, 46, 79, 81, 29, 73, 25], ⟨156, true, (393247/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [58, 47, 80, 82, 79, 13, 69], ⟨567, true, (99797/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [59, 48, 81, 83, 44, 41, 38], ⟨167, true, (187033/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [17, 74, 6, 84, 33, 77, 13], ⟨468, true, (16031/125000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (16031/125000)⟩, ⟨167, true, (187033/1000000)⟩, ⟨567, true, (99797/1000000)⟩, ⟨156, true, (393247/1000000)⟩, ⟨69, true, (76521/500000)⟩, ⟨16, true, (97631/1000000)⟩, ⟨56, true, (39073/100000)⟩, ⟨267, true, (49729/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [60, 68, 46, 82, 35, 80, 79], ⟨347, true, (95041/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [58, 4, 77, 9, 94, 39, 93], ⟨26, true, (125021/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [59, 5, 78, 10, 27, 35], ⟨126, true, (177153/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [60, 71, 46, 19, 96, 41, 95], ⟨27, true, (6853/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [19, 5, 79, 80, 27, 44], ⟨146, false, (21973/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [60, 17, 78, 81, 84, 54], ⟨346, true, (23661/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [61, 18, 79, 82, 83, 38], ⟨356, true, (32019/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [62, 19, 80, 83, 87, 36, 77], ⟨456, true, (172263/1000000)⟩⟩]
def state10 : List Endpoint := [⟨456, true, (172263/1000000)⟩, ⟨356, true, (32019/200000)⟩, ⟨346, true, (23661/200000)⟩, ⟨146, false, (21973/50000)⟩, ⟨27, true, (6853/31250)⟩, ⟨126, true, (177153/1000000)⟩, ⟨26, true, (125021/1000000)⟩, ⟨347, true, (95041/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [62, 76, 48, 80, 91, 53, 5], ⟨267, true, (118459/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [62, 75, 78, 81, 99, 98, 46], ⟨37, true, (214133/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,1, true⟩, [63, 76, 79, 82, 58, 57, 97], ⟨17, true, (807/8000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [64, 77, 80, 83, 53, 17, 15], ⟨67, true, (51311/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [65, 78, 81, 84, 96, 45, 40], ⟨127, true, (140973/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [66, 79, 82, 85, 92, 90, 43], ⟨137, true, (120023/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [67, 80, 83, 86, 8, 7, 87], ⟨367, true, (23099/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [68, 81, 84, 87, 59, 18, 27], ⟨167, true, (48811/200000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (48811/200000)⟩, ⟨367, true, (23099/200000)⟩, ⟨137, true, (120023/250000)⟩, ⟨127, true, (140973/500000)⟩, ⟨67, true, (51311/250000)⟩, ⟨17, true, (807/8000)⟩, ⟨37, true, (214133/500000)⟩, ⟨267, true, (118459/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨167, true, (48811/200000)⟩, ⟨367, true, (23099/200000)⟩, ⟨137, true, (120023/250000)⟩, ⟨127, true, (140973/500000)⟩, ⟨67, true, (51311/250000)⟩, ⟨17, true, (807/8000)⟩, ⟨37, true, (214133/500000)⟩, ⟨267, true, (118459/1000000)⟩, ⟨456, true, (172263/1000000)⟩, ⟨356, true, (32019/200000)⟩, ⟨346, true, (23661/200000)⟩, ⟨146, false, (21973/50000)⟩, ⟨27, true, (6853/31250)⟩, ⟨26, true, (125021/1000000)⟩, ⟨347, true, (95041/500000)⟩, ⟨468, true, (16031/125000)⟩, ⟨567, true, (99797/1000000)⟩, ⟨16, true, (97631/1000000)⟩, ⟨236, false, (205591/1000000)⟩, ⟨126, false, (532613/1000000)⟩, ⟨179, true, (60321/500000)⟩, ⟨169, true, (97133/500000)⟩, ⟨178, false, (136967/250000)⟩, ⟨137, false, (292599/500000)⟩, ⟨357, true, (439/3125)⟩, ⟨127, false, (147017/250000)⟩, ⟨237, false, (578377/1000000)⟩, ⟨37, false, (626871/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (676299/1000000)⟩, ⟨123, true, (294353/1000000)⟩, ⟨145, true, (323701/1000000)⟩, ⟨139, true, (176593/500000)⟩, ⟨138, true, (286313/1000000)⟩, ⟨45, true, (326921/1000000)⟩, ⟨379, true, (134833/500000)⟩, ⟨256, true, (12239/100000)⟩, ⟨15, true, (21567/200000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨149, false, (466357/1000000)⟩, ⟨459, false, (381998103011/1000000000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨359, false, (745879/1000000)⟩, ⟨135, false, (54711/62500)⟩, ⟨129, false, (263666041777/500000000000)⟩, ⟨258, false, (409947912883/500000000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨345, true, (7789/62500)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (366356969829/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 21, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 45, 46, 47, 52, 55, 61, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,9, false⟩, [42, 53, 56, 59, 41, 28], ⟨179, false, (299903/1000000)⟩⟩, ⟨.polynomial 60, [35, 32], ⟨149, true, (36617/200000)⟩⟩, ⟨.polynomial 0, [14, 75, 69], ⟨25, true, (25331/62500)⟩⟩, ⟨.polynomial 61, [76, 7, 19], ⟨56, true, (398041/1000000)⟩⟩, ⟨.polynomial 62, [74, 72, 14], ⟨234, true, (60861/200000)⟩⟩, ⟨.polynomial 63, [75, 43, 14], ⟨235, true, (75097/200000)⟩⟩, ⟨.polynomial 64, [76, 13, 7], ⟨237, true, (163477/500000)⟩⟩, ⟨.polynomial 65, [75, 73, 22], ⟨248, true, (39281/125000)⟩⟩]
def state12 : List Endpoint := [⟨248, true, (39281/125000)⟩, ⟨237, true, (163477/500000)⟩, ⟨235, true, (75097/200000)⟩, ⟨234, true, (60861/200000)⟩, ⟨56, true, (398041/1000000)⟩, ⟨25, true, (25331/62500)⟩, ⟨149, true, (36617/200000)⟩, ⟨179, false, (299903/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 66, [75, 11, 63], ⟨125, true, (233973/500000)⟩⟩, ⟨.polynomial 67, [33, 11, 64], ⟨135, true, (178393/250000)⟩⟩, ⟨.polynomial 68, [34, 47, 63], ⟨359, true, (251573/500000)⟩⟩, ⟨.polynomial 69, [34, 73, 12], ⟨167, false, (376703/1000000)⟩⟩, ⟨.polynomial 70, [74, 72, 33], ⟨139, true, (190133/500000)⟩⟩, ⟨.polynomial 71, [68, 29, 13], ⟨156, true, (109213/250000)⟩⟩, ⟨.polynomial 1, [91, 53, 90, 88, 66], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 72, [89, 77, 0, 24, 61], ⟨36, true, (18699/200000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (18699/200000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨156, true, (109213/250000)⟩, ⟨139, true, (190133/500000)⟩, ⟨167, false, (376703/1000000)⟩, ⟨359, true, (251573/500000)⟩, ⟨135, true, (178393/250000)⟩, ⟨125, true, (233973/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [90, 3, 1, 5, 62], ⟨39, true, (363593/1000000)⟩⟩, ⟨.polynomial 74, [49, 18, 10, 79, 40], ⟨236, true, (110053/1000000)⟩⟩, ⟨.polynomial 75, [83, 53, 81, 8, 49], ⟨358, true, (30177/200000)⟩⟩, ⟨.polynomial 76, [83, 20, 33, 81, 42], ⟨346, true, (16941/125000)⟩⟩, ⟨.polynomial 7, [10, 80, 9, 82, 64], ⟨356, true, (20499/125000)⟩⟩, ⟨.polynomial 77, [96, 79, 57, 84, 51], ⟨48, true, (105351/500000)⟩⟩, ⟨.polynomial 78, [91, 30, 90, 55, 33], ⟨245, true, (69421/250000)⟩⟩, ⟨.polynomial 79, [87, 81, 86, 56, 53], ⟨148, true, (52113/200000)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (52113/200000)⟩, ⟨245, true, (69421/250000)⟩, ⟨48, true, (105351/500000)⟩, ⟨356, true, (20499/125000)⟩, ⟨346, true, (16941/125000)⟩, ⟨358, true, (30177/200000)⟩, ⟨236, true, (110053/1000000)⟩, ⟨39, true, (363593/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 10, [98, 91, 97, 18, 76], ⟨357, true, (144147/1000000)⟩⟩, ⟨.polynomial 80, [99, 79, 64, 14, 71], ⟨59, true, (135711/1000000)⟩⟩, ⟨.polynomial 81, [16, 84, 7, 59, 66], ⟨345, true, (559/4000)⟩⟩, ⟨.polynomial 82, [103, 29, 32, 59, 52], ⟨13, true, (7901/62500)⟩⟩, ⟨.polynomial 13, [104, 26, 100, 97, 75], ⟨14, true, (126401/1000000)⟩⟩, ⟨.polynomial 14, [1, 83, 101, 19, 73], ⟨15, true, (22643/200000)⟩⟩, ⟨.polynomial 83, [62, 16, 21, 92, 76], ⟨126, true, (196609/1000000)⟩⟩, ⟨.polynomial 84, [104, 33, 36, 6, 58], ⟨157, true, (4721/50000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (4721/50000)⟩, ⟨126, true, (196609/1000000)⟩, ⟨15, true, (22643/200000)⟩, ⟨14, true, (126401/1000000)⟩, ⟨13, true, (7901/62500)⟩, ⟨345, true, (559/4000)⟩, ⟨59, true, (135711/1000000)⟩, ⟨357, true, (144147/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [34, 48, 33, 0, 20], ⟨357, true, (31227/200000)⟩⟩, ⟨.polynomial 86, [65, 106, 35, 30, 26, 3, 83], ⟨127, true, (147919/500000)⟩⟩, ⟨.polynomial 87, [11, 105, 92, 47, 26, 30, 82], ⟨46, true, (99119/500000)⟩⟩, ⟨.polynomial 17, [89, 19, 22, 31, 24, 52, 81], ⟨69, true, (238959/1000000)⟩⟩, ⟨.polynomial 18, [90, 31, 23, 13, 25, 105, 82], ⟨249, true, (459681/1000000)⟩⟩, ⟨.polynomial 23, [106, 16, 6, 10, 105, 27, 48], ⟨235, true, (103167/250000)⟩⟩, ⟨.polynomial 88, [74, 25, 95, 10, 12, 102, 84], ⟨49, true, (132519/500000)⟩⟩, ⟨.polynomial 89, [16, 101, 47, 71, 107, 29, 70], ⟨256, true, (105643/500000)⟩⟩]
def state16 : List Endpoint := [⟨256, true, (105643/500000)⟩, ⟨49, true, (132519/500000)⟩, ⟨235, true, (103167/250000)⟩, ⟨249, true, (459681/1000000)⟩, ⟨69, true, (238959/1000000)⟩, ⟨46, true, (99119/500000)⟩, ⟨127, true, (147919/500000)⟩, ⟨357, true, (31227/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨256, true, (105643/500000)⟩, ⟨49, true, (132519/500000)⟩, ⟨235, true, (103167/250000)⟩, ⟨249, true, (459681/1000000)⟩, ⟨69, true, (238959/1000000)⟩, ⟨46, true, (99119/500000)⟩, ⟨127, true, (147919/500000)⟩, ⟨357, true, (31227/200000)⟩, ⟨157, true, (4721/50000)⟩, ⟨126, true, (196609/1000000)⟩, ⟨15, true, (22643/200000)⟩, ⟨14, true, (126401/1000000)⟩, ⟨13, true, (7901/62500)⟩, ⟨148, true, (52113/200000)⟩, ⟨245, true, (69421/250000)⟩, ⟨48, true, (105351/500000)⟩, ⟨356, true, (20499/125000)⟩, ⟨346, true, (16941/125000)⟩, ⟨358, true, (30177/200000)⟩, ⟨236, true, (110053/1000000)⟩, ⟨39, true, (363593/1000000)⟩, ⟨36, true, (18699/200000)⟩, ⟨156, true, (109213/250000)⟩, ⟨139, true, (190133/500000)⟩, ⟨359, true, (251573/500000)⟩, ⟨135, true, (178393/250000)⟩, ⟨248, true, (39281/125000)⟩, ⟨56, true, (398041/1000000)⟩, ⟨25, true, (25331/62500)⟩, ⟨179, false, (299903/1000000)⟩, ⟨167, true, (48811/200000)⟩, ⟨367, true, (23099/200000)⟩, ⟨137, true, (120023/250000)⟩, ⟨37, true, (214133/500000)⟩, ⟨456, true, (172263/1000000)⟩, ⟨26, true, (125021/1000000)⟩, ⟨347, true, (95041/500000)⟩, ⟨567, true, (99797/1000000)⟩, ⟨236, false, (205591/1000000)⟩, ⟨126, false, (532613/1000000)⟩, ⟨179, true, (60321/500000)⟩, ⟨178, false, (136967/250000)⟩, ⟨137, false, (292599/500000)⟩, ⟨127, false, (147017/250000)⟩, ⟨237, false, (578377/1000000)⟩, ⟨159, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨134, false, (676299/1000000)⟩, ⟨123, true, (294353/1000000)⟩, ⟨138, true, (286313/1000000)⟩, ⟨379, true, (134833/500000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨459, false, (381998103011/1000000000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨359, false, (745879/1000000)⟩, ⟨135, false, (54711/62500)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 32, 36, 37, 39, 40, 41, 42, 46, 48, 53, 54, 56, 58, 59, 60, 62, 63, 65, 66, 68, 69, 71, 72, 75, 77, 80, 82, 83, 85, 86, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 112, 113, 114, 116, 117] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 90, [14, 32, 65, 48, 72, 70, 55], ⟨247, true, (240259/1000000)⟩⟩, ⟨.polynomial 91, [1, 33, 38, 49, 73, 69, 56], ⟨267, true, (31863/200000)⟩⟩, ⟨.polynomial 92, [12, 52, 63, 35, 78, 9, 44], ⟨59, true, (36261/250000)⟩⟩, ⟨.polynomial 93, [77, 34, 12, 39, 76, 35, 47], ⟨146, true, (248373/1000000)⟩⟩, ⟨.polynomial 94, [65, 21, 27, 38, 28, 0, 59], ⟨469, true, (231989/1000000)⟩⟩, ⟨.polynomial 31, [83, 67, 2, 41, 25, 70, 59], ⟨47, true, (168829/1000000)⟩⟩, ⟨.polynomial 32, [31, 68, 67, 42, 29, 71, 60], ⟨147, true, (32017/200000)⟩⟩, ⟨.polynomial 95, [35, 69, 79, 8, 84, 10, 59], ⟨27, true, (275109/1000000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (275109/1000000)⟩, ⟨147, true, (32017/200000)⟩, ⟨47, true, (168829/1000000)⟩, ⟨469, true, (231989/1000000)⟩, ⟨146, true, (248373/1000000)⟩, ⟨59, true, (36261/250000)⟩, ⟨267, true, (31863/200000)⟩, ⟨247, true, (240259/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [35, 70, 45, 9, 85, 3, 60], ⟨67, true, (111313/500000)⟩⟩, ⟨.polynomial 96, [22, 25, 58, 43, 78, 31, 56], ⟨568, true, (196183/1000000)⟩⟩, ⟨.polynomial 97, [74, 42, 28, 3, 79, 18, 51], ⟨345, true, (14161/100000)⟩⟩, ⟨.polynomial 98, [13, 87, 39, 34, 57, 56, 68], ⟨129, true, (5963/40000)⟩⟩, ⟨.polynomial 99, [28, 88, 39, 35, 33, 73, 69], ⟨169, true, (40053/200000)⟩⟩, ⟨.polynomial 100, [38, 88, 23, 80, 25, 3, 70], ⟨168, true, (116169/1000000)⟩⟩, ⟨.polynomial 35, [3, 54, 39, 76, 84, 74, 67], ⟨379, true, (5707/20000)⟩⟩, ⟨.polynomial 101, [61, 43, 72], ⟨235, false, (17977/25000)⟩⟩]
def state18 : List Endpoint := [⟨235, false, (17977/25000)⟩, ⟨379, true, (5707/20000)⟩, ⟨168, true, (116169/1000000)⟩, ⟨169, true, (40053/200000)⟩, ⟨129, true, (5963/40000)⟩, ⟨345, true, (14161/100000)⟩, ⟨568, true, (196183/1000000)⟩, ⟨67, true, (111313/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 102, [62, 95, 64], ⟨13, true, (138353/1000000)⟩⟩, ⟨.polynomial 36, [9, 94, 89], ⟨25, true, (461109/1000000)⟩⟩, ⟨.polynomial 37, [39, 9, 49], ⟨37, true, (6744/15625)⟩⟩, ⟨.polynomial 39, [13, 96, 84], ⟨45, true, (354829/1000000)⟩⟩, ⟨.polynomial 40, [97, 11, 57], ⟨56, true, (415423/1000000)⟩⟩, ⟨.polynomial 41, [40, 94, 38], ⟨234, true, (338581/1000000)⟩⟩, ⟨.polynomial 42, [41, 22, 38], ⟨235, true, (485331/1000000)⟩⟩, ⟨.polynomial 103, [61, 62, 91], ⟨123, false, (161301/250000)⟩⟩]
def state19 : List Endpoint := [⟨123, false, (161301/250000)⟩, ⟨235, true, (485331/1000000)⟩, ⟨234, true, (338581/1000000)⟩, ⟨56, true, (415423/1000000)⟩, ⟨45, true, (354829/1000000)⟩, ⟨37, true, (6744/15625)⟩, ⟨25, true, (461109/1000000)⟩, ⟨13, true, (138353/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 104, [43, 22, 55], ⟨237, true, (384863/1000000)⟩⟩, ⟨.polynomial 44, [97, 31, 33], ⟨125, true, (241629/500000)⟩⟩, ⟨.polynomial 105, [33, 58, 34], ⟨135, true, (730647/1000000)⟩⟩, ⟨.polynomial 106, [82, 50, 72], ⟨359, false, (74411/100000)⟩⟩, ⟨.polynomial 46, [35, 13, 88], ⟨359, true, (106897/200000)⟩⟩, ⟨.polynomial 47, [97, 96, 15], ⟨138, true, (302169/1000000)⟩⟩, ⟨.polynomial 48, [98, 96, 17], ⟨139, true, (77253/200000)⟩⟩, ⟨.polynomial 107, [73, 16, 60], ⟨139, false, (599751/1000000)⟩⟩]
def state20 : List Endpoint := [⟨139, false, (599751/1000000)⟩, ⟨139, true, (77253/200000)⟩, ⟨138, true, (302169/1000000)⟩, ⟨359, true, (106897/200000)⟩, ⟨359, false, (74411/100000)⟩, ⟨135, true, (730647/1000000)⟩, ⟨125, true, (241629/500000)⟩, ⟨237, true, (384863/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨139, false, (599751/1000000)⟩, ⟨139, true, (77253/200000)⟩, ⟨138, true, (302169/1000000)⟩, ⟨359, true, (106897/200000)⟩, ⟨359, false, (74411/100000)⟩, ⟨135, true, (730647/1000000)⟩, ⟨125, true, (241629/500000)⟩, ⟨237, true, (384863/1000000)⟩, ⟨123, false, (161301/250000)⟩, ⟨235, true, (485331/1000000)⟩, ⟨234, true, (338581/1000000)⟩, ⟨56, true, (415423/1000000)⟩, ⟨45, true, (354829/1000000)⟩, ⟨37, true, (6744/15625)⟩, ⟨25, true, (461109/1000000)⟩, ⟨13, true, (138353/1000000)⟩, ⟨235, false, (17977/25000)⟩, ⟨379, true, (5707/20000)⟩, ⟨129, true, (5963/40000)⟩, ⟨345, true, (14161/100000)⟩, ⟨27, true, (275109/1000000)⟩, ⟨147, true, (32017/200000)⟩, ⟨47, true, (168829/1000000)⟩, ⟨146, true, (248373/1000000)⟩, ⟨247, true, (240259/1000000)⟩, ⟨256, true, (105643/500000)⟩, ⟨69, true, (238959/1000000)⟩, ⟨46, true, (99119/500000)⟩, ⟨127, true, (147919/500000)⟩, ⟨157, true, (4721/50000)⟩, ⟨15, true, (22643/200000)⟩, ⟨14, true, (126401/1000000)⟩, ⟨48, true, (105351/500000)⟩, ⟨356, true, (20499/125000)⟩, ⟨346, true, (16941/125000)⟩, ⟨236, true, (110053/1000000)⟩, ⟨36, true, (18699/200000)⟩, ⟨248, true, (39281/125000)⟩, ⟨167, true, (48811/200000)⟩, ⟨367, true, (23099/200000)⟩, ⟨137, true, (120023/250000)⟩, ⟨26, true, (125021/1000000)⟩, ⟨567, true, (99797/1000000)⟩, ⟨127, false, (147017/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨459, false, (381998103011/1000000000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨125, false, (82225257437/100000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨28, false, (113069818401/200000000000)⟩, ⟨25, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 24, 25, 26, 28, 31, 32, 36, 37, 38, 40, 42, 43, 47, 48, 49, 51, 53, 58, 62, 63, 64, 67, 69, 75, 78, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 49, [57, 21, 29], ⟨145, true, (69501/200000)⟩⟩, ⟨.polynomial 49, [48, 58, 22], ⟨157, false, (26659/125000)⟩⟩, ⟨.polynomial 108, [31, 44, 40], ⟨156, true, (6848/15625)⟩⟩, ⟨.polynomial 53, [13], ⟨123, true, (338581/1000000)⟩⟩, ⟨.polynomial 53, [12], ⟨234, false, (161301/250000)⟩⟩, ⟨.polynomial 55, [4], ⟨134, false, (130499/200000)⟩⟩, ⟨.polynomial 56, [25], ⟨135, false, (85839/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [58, 70, 75, 27, 76, 16], ⟨357, true, (158953/1000000)⟩⟩]
def state21 : List Endpoint := [⟨357, true, (158953/1000000)⟩, ⟨135, false, (85839/100000)⟩, ⟨134, false, (130499/200000)⟩, ⟨234, false, (161301/250000)⟩, ⟨123, true, (338581/1000000)⟩, ⟨156, true, (6848/15625)⟩, ⟨157, false, (26659/125000)⟩, ⟨145, true, (69501/200000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [59, 71, 76, 28, 23, 4, 1], ⟨137, false, (140679/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,1, false⟩, [60, 72, 77, 29, 40, 74, 56], ⟨147, false, (251681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [61, 73, 78, 30, 42, 47, 66], ⟨478, true, (34671/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [61, 73, 77, 52, 33, 35, 0], ⟨467, true, (160351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 45, 23, 48, 79, 13, 65], ⟨169, true, (232173/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [62, 5, 81, 26, 43, 18], ⟨157, true, (98181/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 6, 82, 27, 81, 15, 67], ⟨179, true, (31039/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [10, 49, 79, 50, 29, 84, 27], ⟨56, true, (426041/1000000)⟩⟩]
def state22 : List Endpoint := [⟨56, true, (426041/1000000)⟩, ⟨179, true, (31039/250000)⟩, ⟨157, true, (98181/1000000)⟩, ⟨169, true, (232173/1000000)⟩, ⟨467, true, (160351/1000000)⟩, ⟨478, true, (34671/250000)⟩, ⟨147, false, (251681/1000000)⟩, ⟨137, false, (140679/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [11, 50, 80, 51, 79, 8, 73], ⟨567, true, (51253/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,1, true⟩, [33, 50, 42, 52, 87, 32, 47], ⟨16, true, (109419/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 4, 46, 81, 28, 37, 79], ⟨347, true, (209469/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 16, 78, 52, 88, 34], ⟨36, true, (101621/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 2,1, true⟩, [13, 17, 79, 53, 16, 26], ⟨126, true, (56307/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 7, 61, 13, 92, 35, 91], ⟨27, true, (934/3125)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [26, 74, 39, 14, 37, 52, 89], ⟨17, true, (5321/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [14, 61, 62, 82, 19, 30], ⟨236, true, (66549/500000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (66549/500000)⟩, ⟨17, true, (5321/50000)⟩, ⟨27, true, (934/3125)⟩, ⟨126, true, (56307/250000)⟩, ⟨36, true, (101621/1000000)⟩, ⟨347, true, (209469/1000000)⟩, ⟨16, true, (109419/1000000)⟩, ⟨567, true, (51253/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨236, true, (66549/500000)⟩, ⟨17, true, (5321/50000)⟩, ⟨27, true, (934/3125)⟩, ⟨126, true, (56307/250000)⟩, ⟨36, true, (101621/1000000)⟩, ⟨347, true, (209469/1000000)⟩, ⟨16, true, (109419/1000000)⟩, ⟨567, true, (51253/500000)⟩, ⟨56, true, (426041/1000000)⟩, ⟨179, true, (31039/250000)⟩, ⟨157, true, (98181/1000000)⟩, ⟨169, true, (232173/1000000)⟩, ⟨467, true, (160351/1000000)⟩, ⟨147, false, (251681/1000000)⟩, ⟨137, false, (140679/250000)⟩, ⟨135, false, (85839/100000)⟩, ⟨134, false, (130499/200000)⟩, ⟨123, true, (338581/1000000)⟩, ⟨156, true, (6848/15625)⟩, ⟨157, false, (26659/125000)⟩, ⟨145, true, (69501/200000)⟩, ⟨139, false, (599751/1000000)⟩, ⟨139, true, (77253/200000)⟩, ⟨138, true, (302169/1000000)⟩, ⟨359, true, (106897/200000)⟩, ⟨359, false, (74411/100000)⟩, ⟨135, true, (730647/1000000)⟩, ⟨125, true, (241629/500000)⟩, ⟨235, false, (17977/25000)⟩, ⟨379, true, (5707/20000)⟩, ⟨129, true, (5963/40000)⟩, ⟨345, true, (14161/100000)⟩, ⟨147, true, (32017/200000)⟩, ⟨146, true, (248373/1000000)⟩, ⟨256, true, (105643/500000)⟩, ⟨69, true, (238959/1000000)⟩, ⟨46, true, (99119/500000)⟩, ⟨167, true, (48811/200000)⟩, ⟨367, true, (23099/200000)⟩, ⟨127, false, (147017/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨459, false, (381998103011/1000000000000)⟩, ⟨145, false, (466357/1000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 40, 41, 42, 43, 45, 47, 49, 50, 51, 62, 63, 67, 68, 69, 70, 71, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92, 94] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,5, false⟩, [14, 37, 38, 52, 28, 27, 55], ⟨256, false, (169047/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [15, 38, 39, 53, 55, 6], ⟨346, true, (72073/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [16, 39, 40, 54, 18, 34], ⟨146, false, (384279/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [17, 40, 41, 55, 18, 22], ⟨156, false, (575591/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [25, 15, 55, 56, 30, 28], ⟨356, true, (12261/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,5, false⟩, [26, 16, 56, 57, 36, 25, 53], ⟨456, true, (194841/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [49, 16, 38, 56, 62, 40, 9], ⟨267, true, (39993/250000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,6, false⟩, [49, 52, 54, 57, 43, 15, 42], ⟨67, true, (263611/1000000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (263611/1000000)⟩, ⟨267, true, (39993/250000)⟩, ⟨456, true, (194841/1000000)⟩, ⟨356, true, (12261/62500)⟩, ⟨156, false, (575591/1000000)⟩, ⟨146, false, (384279/1000000)⟩, ⟨346, true, (72073/500000)⟩, ⟨256, false, (169047/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [50, 53, 55, 58, 65, 35, 38], ⟨127, true, (324059/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [51, 54, 56, 59, 63, 35, 31], ⟨137, true, (505987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [52, 55, 57, 60, 8, 5, 61], ⟨367, true, (13057/100000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [53, 56, 58, 61, 44, 29, 22], ⟨167, true, (286293/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [8, 0, 19, 22, 43, 66, 10], ⟨347, true, (211859/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [9, 1, 20, 23, 39, 8], ⟨357, true, (81791/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,9, false⟩, [10, 2, 21, 24, 39, 36, 65], ⟨379, false, (80003/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [11, 3, 22, 25, 35, 9], ⟨457, true, (95121/1000000)⟩⟩]
def state25 : List Endpoint := [⟨457, true, (95121/1000000)⟩, ⟨379, false, (80003/200000)⟩, ⟨357, true, (81791/500000)⟩, ⟨347, true, (211859/1000000)⟩, ⟨167, true, (286293/1000000)⟩, ⟨367, true, (13057/100000)⟩, ⟨137, true, (505987/1000000)⟩, ⟨127, true, (324059/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 0, [18, 75, 71], ⟨25, true, (6061/12500)⟩⟩, ⟨.polynomial 109, [61, 76, 3], ⟨37, false, (309397/500000)⟩⟩, ⟨.polynomial 110, [22, 10, 7], ⟨37, true, (247901/500000)⟩⟩, ⟨.polynomial 61, [78, 11, 26], ⟨56, true, (459117/1000000)⟩⟩, ⟨.polynomial 63, [20, 54, 15], ⟨235, true, (6757/12500)⟩⟩, ⟨.polynomial 64, [21, 14, 10], ⟨237, true, (10591/25000)⟩⟩, ⟨.polynomial 66, [77, 13, 32], ⟨125, true, (12881/25000)⟩⟩, ⟨.polynomial 111, [38, 18, 75], ⟨156, false, (284607/500000)⟩⟩]
def state26 : List Endpoint := [⟨156, false, (284607/500000)⟩, ⟨125, true, (12881/25000)⟩, ⟨237, true, (10591/25000)⟩, ⟨235, true, (6757/12500)⟩, ⟨56, true, (459117/1000000)⟩, ⟨37, true, (247901/500000)⟩, ⟨37, false, (309397/500000)⟩, ⟨25, true, (6061/12500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 67, [10, 14, 34], ⟨135, true, (3071/4000)⟩⟩, ⟨.polynomial 68, [11, 54, 70], ⟨359, true, (135483/250000)⟩⟩, ⟨.polynomial 69, [78, 15, 14], ⟨137, true, (509863/1000000)⟩⟩, ⟨.polynomial 69, [41, 79, 16], ⟨167, false, (169573/500000)⟩⟩, ⟨.polynomial 70, [80, 79, 39], ⟨139, true, (418173/1000000)⟩⟩, ⟨.polynomial 112, [13, 61, 39], ⟨145, true, (353387/1000000)⟩⟩, ⟨.polynomial 113, [14, 77, 75], ⟨459, true, (281121/1000000)⟩⟩, ⟨.polynomial 71, [41, 38, 19], ⟨156, true, (24349/50000)⟩⟩]
def state27 : List Endpoint := [⟨156, true, (24349/50000)⟩, ⟨459, true, (281121/1000000)⟩, ⟨145, true, (353387/1000000)⟩, ⟨139, true, (418173/1000000)⟩, ⟨167, false, (169573/500000)⟩, ⟨137, true, (509863/1000000)⟩, ⟨359, true, (135483/250000)⟩, ⟨135, true, (3071/4000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨156, true, (24349/50000)⟩, ⟨459, true, (281121/1000000)⟩, ⟨145, true, (353387/1000000)⟩, ⟨139, true, (418173/1000000)⟩, ⟨167, false, (169573/500000)⟩, ⟨137, true, (509863/1000000)⟩, ⟨359, true, (135483/250000)⟩, ⟨135, true, (3071/4000)⟩, ⟨156, false, (284607/500000)⟩, ⟨125, true, (12881/25000)⟩, ⟨237, true, (10591/25000)⟩, ⟨235, true, (6757/12500)⟩, ⟨56, true, (459117/1000000)⟩, ⟨37, true, (247901/500000)⟩, ⟨37, false, (309397/500000)⟩, ⟨25, true, (6061/12500)⟩, ⟨379, false, (80003/200000)⟩, ⟨357, true, (81791/500000)⟩, ⟨347, true, (211859/1000000)⟩, ⟨367, true, (13057/100000)⟩, ⟨456, true, (194841/1000000)⟩, ⟨146, false, (384279/1000000)⟩, ⟨256, false, (169047/500000)⟩, ⟨17, true, (5321/50000)⟩, ⟨16, true, (109419/1000000)⟩, ⟨567, true, (51253/500000)⟩, ⟨179, true, (31039/250000)⟩, ⟨467, true, (160351/1000000)⟩, ⟨147, false, (251681/1000000)⟩, ⟨137, false, (140679/250000)⟩, ⟨135, false, (85839/100000)⟩, ⟨134, false, (130499/200000)⟩, ⟨123, true, (338581/1000000)⟩, ⟨139, false, (599751/1000000)⟩, ⟨138, true, (302169/1000000)⟩, ⟨345, true, (14161/100000)⟩, ⟨127, false, (147017/250000)⟩, ⟨23, false, (249/1000)⟩, ⟨158, false, (10304439323/12500000000)⟩, ⟨459, false, (381998103011/1000000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (533643/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 26, 29, 31, 33, 38, 39, 41, 44, 45, 46, 47, 48, 49, 53, 55, 63, 71, 72, 73, 74, 76, 78, 79, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 74, [32, 19, 10, 44, 29], ⟨236, true, (148577/1000000)⟩⟩, ⟨.polynomial 75, [36, 35, 46, 8, 32], ⟨358, true, (87503/500000)⟩⟩, ⟨.polynomial 114, [9, 21, 19, 46, 31], ⟨356, true, (10259/50000)⟩⟩, ⟨.polynomial 78, [52, 23, 51, 5, 24], ⟨245, true, (5564/15625)⟩⟩, ⟨.polynomial 81, [11, 47, 2, 6, 42], ⟨345, true, (40409/250000)⟩⟩, ⟨.polynomial 82, [57, 10, 28, 37, 41], ⟨13, true, (141903/1000000)⟩⟩, ⟨.polynomial 14, [0, 47, 56, 13, 39], ⟨15, true, (70527/500000)⟩⟩, ⟨.polynomial 115, [1, 33, 57, 12, 40], ⟨17, true, (108437/1000000)⟩⟩]
def state28 : List Endpoint := [⟨17, true, (108437/1000000)⟩, ⟨15, true, (70527/500000)⟩, ⟨13, true, (141903/1000000)⟩, ⟨345, true, (40409/250000)⟩, ⟨245, true, (5564/15625)⟩, ⟨356, true, (10259/50000)⟩, ⟨358, true, (87503/500000)⟩, ⟨236, true, (148577/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 83, [40, 8, 17, 52, 38], ⟨126, true, (49581/200000)⟩⟩, ⟨.polynomial 116, [21, 53, 33, 6, 17], ⟨36, true, (114453/1000000)⟩⟩, ⟨.polynomial 117, [58, 10, 1, 30, 31], ⟨256, true, (4871/20000)⟩⟩, ⟨.polynomial 117, [59, 11, 2, 31, 33], ⟨146, true, (13841/50000)⟩⟩, ⟨.polynomial 118, [56, 37, 31, 12, 16], ⟨356, true, (107797/500000)⟩⟩, ⟨.polynomial 119, [31, 39, 18, 55, 41], ⟨379, true, (292913/1000000)⟩⟩, ⟨.polynomial 119, [32, 40, 19, 56, 30], ⟨147, true, (36859/200000)⟩⟩, ⟨.polynomial 120, [47, 27, 59, 30, 14, 8, 55], ⟨126, true, (253033/1000000)⟩⟩]
def state29 : List Endpoint := [⟨126, true, (253033/1000000)⟩, ⟨147, true, (36859/200000)⟩, ⟨379, true, (292913/1000000)⟩, ⟨356, true, (107797/500000)⟩, ⟨146, true, (13841/50000)⟩, ⟨256, true, (4871/20000)⟩, ⟨36, true, (114453/1000000)⟩, ⟨126, true, (49581/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 17, [57, 6, 19, 28, 22, 40, 46], ⟨69, true, (305143/1000000)⟩⟩, ⟨.polynomial 121, [58, 30, 20, 68, 23, 9, 47], ⟨79, true, (83741/500000)⟩⟩, ⟨.polynomial 122, [6, 0, 45, 68, 3, 1, 22], ⟨49, true, (346491/1000000)⟩⟩, ⟨.polynomial 123, [13, 66, 24, 34, 11, 30, 33], ⟨125, true, (515577/1000000)⟩⟩, ⟨.polynomial 124, [64, 67, 39, 0, 25, 9, 24], ⟨235, true, (9221/15625)⟩⟩, ⟨.polynomial 125, [47, 0, 7, 1, 24, 68, 50], ⟨259, true, (233847/500000)⟩⟩, ⟨.polynomial 23, [71, 9, 6, 17, 70, 29, 43], ⟨235, true, (147907/250000)⟩⟩, ⟨.polynomial 126, [19, 26, 24, 55, 1, 69, 53], ⟨249, true, (115023/200000)⟩⟩]
def state30 : List Endpoint := [⟨249, true, (115023/200000)⟩, ⟨235, true, (147907/250000)⟩, ⟨259, true, (233847/500000)⟩, ⟨235, true, (9221/15625)⟩, ⟨125, true, (515577/1000000)⟩, ⟨49, true, (346491/1000000)⟩, ⟨79, true, (83741/500000)⟩, ⟨69, true, (305143/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨249, true, (115023/200000)⟩, ⟨235, true, (147907/250000)⟩, ⟨49, true, (346491/1000000)⟩, ⟨126, true, (253033/1000000)⟩, ⟨137, true, (509863/1000000)⟩, ⟨25, true, (6061/12500)⟩, ⟨347, true, (211859/1000000)⟩, ⟨367, true, (13057/100000)⟩, ⟨146, false, (384279/1000000)⟩, ⟨23, false, (249/1000)⟩, ⟨459, false, (381998103011/1000000000000)⟩, ⟨35, false, (54711/62500)⟩, ⟨479, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (533643/1000000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 5, 8, 29, 39, 42, 43, 45, 61, 63, 64, 66, 71, 72, 73, 75] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 93, [15, 7, 3, 6, 14, 4, 8], ⟨237, true, (222107/500000)⟩⟩, ⟨.polynomial 95, [6, 13, 14, 3, 17, 1, 11], ⟨27, true, (171209/500000)⟩⟩, ⟨.polynomial 101, [7, 13, 3], ⟨23, true, (50283/250000)⟩⟩, ⟨.polynomial 101, [12, 14, 4], ⟨25, false, (133187/250000)⟩⟩, ⟨.polynomial 127, [13, 2, 3], ⟨37, true, (16801/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [1, 18, 21, 3, 2, 16], ⟨37, false, (534643/1000000)⟩⟩]
def state31 : List Endpoint := [⟨37, false, (534643/1000000)⟩, ⟨37, true, (16801/31250)⟩, ⟨25, false, (133187/250000)⟩, ⟨23, true, (50283/250000)⟩, ⟨27, true, (171209/500000)⟩, ⟨237, true, (222107/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmmpmpmm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact false_of_endpoints (index := areaIndex (0,3,7))
    (l := 1) (u := 0) (low := (16801/31250)) (high := (534643/1000000))
    hstate31 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmmpmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFQ hBPR hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmpmpmmp
