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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmmpmmmm

/-! The scalar contradiction of the BC/FS route Rpmmmmpmmmml. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmml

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

def splitBox : Box := [((125377/1000000),(697831/2000000)), ((64961/500000),(106787/250000)), ((572903/1000000),(2719/3125)), ((126999/250000),(841191/1000000)), ((262203/500000),(2719/3125)), ((126999/250000),(841191/1000000)), ((84023/250000),(664403/1000000)), ((145817/500000),(598669/1000000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((373101/500000),1), ((125369/1000000),(69121/250000)), ((64961/500000),(477311/1000000)), ((823381/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-33714110353/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-484995872527/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2171520639/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-51798629677/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-37677861453/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-5996924017/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-67895146169/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-857805713/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-57186754721/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-26949677351/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((33432105631/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((40801452823/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb16 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    change sarea (W 0) (W 4) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (0,4,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (0,4,6) true) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (0,4,5)) (sg := true) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((336987650343/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (0,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41855106621/62500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((167638729769/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (9,3,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    apply Bracket.fact_intro (8,9,7) false
    change sarea (W 8) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (1,8,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
          [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((674636075997/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨148, false, (357911/500000)⟩, ⟨145, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨258, false, (205155483851/250000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨124, false, (841191/1000000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨239, false, (370079/500000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (109328352311/125000000000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨56, false, (493915976727/1000000000000)⟩, ⟨49, false, (412456187141/500000000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨39, false, (820835801087/1000000000000)⟩, ⟨38, false, (614838552711/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨34, false, (1214429011/1562500000)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (144975833311/1000000000000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (50840855611/500000000000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20644893379/62500000000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (181728775187/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (318161/2000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (344580572957/1000000000000)⟩, ⟨27, true, (48595258303/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (674636075997/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((674636075997/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (335155736089/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((335155736089/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (2577875313/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2577875313/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (331563190349/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((331563190349/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (123001/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((123001/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (357911/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((357911/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (123001/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((123001/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (167638729769/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((167638729769/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (2719/3125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((2719/3125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (469344664133/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((469344664133/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (205155483851/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((205155483851/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (435039/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((435039/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (841191/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((841191/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (41855106621/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((41855106621/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (370079/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((370079/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (370079/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((370079/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (109328352311/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((109328352311/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (2733218627/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((2733218627/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (493915976727/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((493915976727/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (412456187141/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((412456187141/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (357911/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((357911/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (820835801087/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((820835801087/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (614838552711/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((614838552711/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (2719/3125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((2719/3125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (1214429011/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1214429011/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (889301296453/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((889301296453/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (290846920123/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((290846920123/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (279594997637/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((279594997637/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (258252598649/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((258252598649/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (144975833311/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-144975833311/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (126999/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-126999/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (406/3125) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-406/3125))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (50840855611/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-50840855611/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (53907318349/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-53907318349/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (20644893379/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-20644893379/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (126999/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-126999/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (181728775187/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-181728775187/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (318161/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-318161/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (344580572957/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-344580572957/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (48595258303/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-48595258303/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [[(-1,[147, 789]), (1,[478, 179]), (-1,[479, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,5,1,6⟩
def clause : Clause := [[(-1,[58, 168]), (-1,[18, 568]), (1,[68, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,2,3,5,1⟩
def clause : Clause := [[(-1,[238, 158]), (1,[258, 138]), (-1,[128, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(1,[136, 58]), (-1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 6 5 1 8 9
def clause : Clause := [[(-1,[158, 369]), (1,[189, 356]), (-1,[589, 136]), (-1,[159, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 9 5 1 6 8
def clause : Clause := [[(-1,[156, 389]), (-1,[168, 359]), (1,[568, 139]), (-1,[158, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 8 0 4 1 6
def clause : Clause := [[(-1,[14, 568]), (1,[146, 58]), (-1,[16, 458]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 0 5 6 9
def clause : Clause := [[(-1,[56, 189]), (-1,[569, 18]), (1,[69, 158]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 8 2 5 6 9
def clause : Clause := [[(-1,[256, 189]), (-1,[569, 128]), (1,[269, 158]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(1,[346, 189]), (-1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(1,[356, 189]), (-1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (1,[178]), (-1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C75

namespace C76
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (1,7,8) 6
def clause : Clause := [[(1,[178]), (-1,[167]), (-1,[678]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 6 4 1 8 9
def clause : Clause := [[(-1,[148, 369]), (1,[189, 346]), (-1,[489, 136]), (-1,[149, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(1,[356, 178]), (-1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 6 8 2 3 1 7
def clause : Clause := [[(-1,[123, 678]), (1,[137, 268]), (-1,[127, 368]), (-1,[237, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C111

namespace C112
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 6 7 4 5 1 8
def clause : Clause := [[(-1,[145, 678]), (1,[158, 467]), (-1,[148, 567]), (-1,[458, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 6 8 0 3 1 7
def clause : Clause := [[(-1,[13, 678]), (1,[137, 68]), (-1,[17, 368]), (-1,[37, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(-1,[15, 578]), (-1,[57, 158]), (1,[58, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 5 6 0 4 1 7
def clause : Clause := [[(-1,[14, 567]), (-1,[147, 56]), (-1,[17, 456]), (1,[47, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨3,5,6,8,9⟩
def clause : Clause := [[(1,[356, 389]), (-1,[358, 369]), (-1,[359, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 3 6 0 2 5 7
def clause : Clause := [[(-1,[25, 367]), (-1,[257, 36]), (-1,[57, 236]), (1,[27, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (-1,[16, 568]), (1,[68, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(-1,[356, 168]), (1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨6,3,5,8,9⟩
def clause : Clause := [[(1,[356, 689]), (-1,[368, 569]), (-1,[369, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (1,[126, 35]), (-1,[236, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (-1,[168, 35]), (1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(-1,[234, 168]), (-1,[348, 126]), (1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.affine (0,2,3,7)
def clause : Clause := [[(1,[23]), (1,[37]), (-1,[27]), (-1,[237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(1,[16]), (1,[68]), (-1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.affine (5,1,8,9)
def clause : Clause := [[(1,[158]), (-1,[589]), (1,[159]), (-1,[189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.supportPent (0,3,8,6,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C168

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C74.terms (by simpa [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C75.terms (by
      have h := p.upper_area.1
      norm_num [C75.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C76.terms (by
      have h := p.upper_area.2
      norm_num [C76.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,6,1) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [96, 88, 73], ⟨25, true, (28319/100000)⟩⟩, ⟨.polynomial 0, [27, 89, 74], ⟨27, false, (197847/500000)⟩⟩, ⟨.polynomial 1, [66, 56, 46], ⟨349, true, (13239/40000)⟩⟩, ⟨.polynomial 2, [7, 52, 47], ⟨179, false, (76501/250000)⟩⟩, ⟨.polynomial 3, [103, 94, 101, 98, 30], ⟨13, true, (125823/1000000)⟩⟩, ⟨.polynomial 4, [104, 92, 4, 98, 28], ⟨28, true, (1632/15625)⟩⟩, ⟨.polynomial 5, [103, 93, 0, 96, 32], ⟨18, true, (63827/500000)⟩⟩, ⟨.polynomial 6, [105, 77, 104, 83, 19], ⟨29, true, (110451/1000000)⟩⟩]
def state0 : List Endpoint := [⟨29, true, (110451/1000000)⟩, ⟨18, true, (63827/500000)⟩, ⟨28, true, (1632/15625)⟩, ⟨13, true, (125823/1000000)⟩, ⟨179, false, (76501/250000)⟩, ⟨349, true, (13239/40000)⟩, ⟨27, false, (197847/500000)⟩, ⟨25, true, (28319/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [107, 71, 103, 88, 30], ⟨234, true, (16547/125000)⟩⟩, ⟨.polynomial 8, [108, 70, 103, 89, 24], ⟨38, true, (19777/200000)⟩⟩, ⟨.polynomial 9, [104, 73, 0, 76, 34], ⟨358, true, (99569/1000000)⟩⟩, ⟨.polynomial 10, [73, 66, 71, 70, 18], ⟨356, true, (67473/500000)⟩⟩, ⟨.polynomial 11, [77, 56, 9, 61, 16], ⟨347, true, (19823/125000)⟩⟩, ⟨.polynomial 12, [102, 2, 100, 1, 36], ⟨568, true, (34891/250000)⟩⟩, ⟨.polynomial 13, [104, 49, 101, 53, 16], ⟨59, true, (54847/500000)⟩⟩, ⟨.polynomial 14, [103, 1, 102, 53, 33], ⟨578, true, (19619/125000)⟩⟩]
def state1 : List Endpoint := [⟨578, true, (19619/125000)⟩, ⟨59, true, (54847/500000)⟩, ⟨568, true, (34891/250000)⟩, ⟨347, true, (19823/125000)⟩, ⟨356, true, (67473/500000)⟩, ⟨358, true, (99569/1000000)⟩, ⟨38, true, (19777/200000)⟩, ⟨234, true, (16547/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [11, 55, 100, 78, 23], ⟨15, true, (56851/500000)⟩⟩, ⟨.polynomial 16, [66, 46, 61, 50, 13], ⟨478, true, (113057/1000000)⟩⟩, ⟨.polynomial 17, [8, 68, 105, 81, 38], ⟨358, true, (25753/250000)⟩⟩, ⟨.polynomial 18, [106, 53, 12, 5, 21], ⟨68, true, (99837/1000000)⟩⟩, ⟨.polynomial 19, [100, 60, 91, 1, 30], ⟨138, true, (105717/1000000)⟩⟩, ⟨.polynomial 20, [84, 61, 0, 71, 26], ⟨358, true, (103899/1000000)⟩⟩, ⟨.polynomial 21, [14, 69, 106, 98, 41], ⟨129, true, (115597/1000000)⟩⟩, ⟨.polynomial 22, [99, 52, 90, 67, 26], ⟨279, true, (68229/500000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (68229/500000)⟩, ⟨129, true, (115597/1000000)⟩, ⟨358, true, (103899/1000000)⟩, ⟨138, true, (105717/1000000)⟩, ⟨68, true, (99837/1000000)⟩, ⟨358, true, (25753/250000)⟩, ⟨478, true, (113057/1000000)⟩, ⟨15, true, (56851/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [58, 118, 80, 7, 3, 113, 41], ⟨136, true, (59803/500000)⟩⟩, ⟨.polynomial 24, [62, 15, 80, 112, 85, 5, 41], ⟨356, true, (4287/31250)⟩⟩, ⟨.polynomial 25, [1, 98, 81, 101, 84, 100, 41], ⟨169, true, (24329/200000)⟩⟩, ⟨.polynomial 26, [119, 1, 113, 93, 118, 89, 50], ⟨146, true, (28287/250000)⟩⟩, ⟨.polynomial 27, [68, 83, 63, 3, 67, 84, 28], ⟨356, true, (157953/1000000)⟩⟩, ⟨.polynomial 28, [108, 84, 103, 26, 106, 89, 43], ⟨456, true, (55849/500000)⟩⟩, ⟨.polynomial 29, [72, 83, 64, 90, 70, 85, 37], ⟨568, true, (173641/1000000)⟩⟩, ⟨.polynomial 30, [30, 80, 104, 123, 119, 109, 37], ⟨27, true, (89811/500000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (89811/500000)⟩, ⟨568, true, (173641/1000000)⟩, ⟨456, true, (55849/500000)⟩, ⟨356, true, (157953/1000000)⟩, ⟨146, true, (28287/250000)⟩, ⟨169, true, (24329/200000)⟩, ⟨356, true, (4287/31250)⟩, ⟨136, true, (59803/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [121, 81, 70, 124, 120, 4, 38], ⟨67, true, (52097/500000)⟩⟩, ⟨.polynomial 32, [8, 76, 6, 96, 88, 81, 40], ⟨468, true, (10533/100000)⟩⟩, ⟨.polynomial 33, [126, 3, 120, 84, 125, 74, 51], ⟨146, true, (1801/15625)⟩⟩, ⟨.polynomial 34, [127, 19, 84, 122, 120, 85, 37], ⟨47, true, (7437/62500)⟩⟩, ⟨.polynomial 35, [130, 70, 7, 29, 125, 15, 38], ⟨36, true, (69219/500000)⟩⟩, ⟨.polynomial 36, [126, 68, 74, 30, 22, 71, 39], ⟨69, true, (149903/1000000)⟩⟩, ⟨.polynomial 37, [112, 69, 75, 109, 110, 72, 40], ⟨269, true, (33959/250000)⟩⟩, ⟨.polynomial 38, [84, 18, 94, 87, 36, 73, 39], ⟨346, true, (63903/500000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (63903/500000)⟩, ⟨269, true, (33959/250000)⟩, ⟨69, true, (149903/1000000)⟩, ⟨36, true, (69219/500000)⟩, ⟨47, true, (7437/62500)⟩, ⟨146, true, (1801/15625)⟩, ⟨468, true, (10533/100000)⟩, ⟨67, true, (52097/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨346, true, (63903/500000)⟩, ⟨269, true, (33959/250000)⟩, ⟨69, true, (149903/1000000)⟩, ⟨36, true, (69219/500000)⟩, ⟨47, true, (7437/62500)⟩, ⟨146, true, (1801/15625)⟩, ⟨468, true, (10533/100000)⟩, ⟨67, true, (52097/500000)⟩, ⟨27, true, (89811/500000)⟩, ⟨568, true, (173641/1000000)⟩, ⟨456, true, (55849/500000)⟩, ⟨136, true, (59803/500000)⟩, ⟨279, true, (68229/500000)⟩, ⟨129, true, (115597/1000000)⟩, ⟨358, true, (103899/1000000)⟩, ⟨138, true, (105717/1000000)⟩, ⟨478, true, (113057/1000000)⟩, ⟨15, true, (56851/500000)⟩, ⟨578, true, (19619/125000)⟩, ⟨347, true, (19823/125000)⟩, ⟨38, true, (19777/200000)⟩, ⟨234, true, (16547/125000)⟩, ⟨18, true, (63827/500000)⟩, ⟨28, true, (1632/15625)⟩, ⟨13, true, (125823/1000000)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨258, false, (205155483851/250000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨56, false, (493915976727/1000000000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨39, false, (820835801087/1000000000000)⟩, ⟨38, false, (614838552711/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨34, false, (1214429011/1562500000)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (181728775187/500000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (318161/2000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 22, 23, 24, 27, 30, 31, 33, 34, 35, 38, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 53, 55, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 76, 77, 78, 79, 80, 81, 84, 86, 87, 89, 90, 91, 92, 95, 96, 97, 98, 100, 102, 103, 105, 106, 108, 109, 111, 113, 114, 116, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 129, 131, 132, 134, 137, 139] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [55, 15, 67, 58, 71, 53, 26], ⟨356, true, (3557/20000)⟩⟩, ⟨.polynomial 40, [0, 89, 93, 71, 4, 58, 45], ⟨169, true, (123271/1000000)⟩⟩, ⟨.polynomial 41, [16, 9, 92, 71, 22, 58, 46], ⟨678, true, (97191/1000000)⟩⟩, ⟨.polynomial 42, [86, 54, 65, 80, 16, 64, 39], ⟨167, true, (3859/40000)⟩⟩, ⟨.polynomial 43, [79, 0, 70, 73, 78, 60, 37], ⟨467, true, (3941/40000)⟩⟩, ⟨.polynomial 44, [100, 58, 22, 73, 29, 14, 38], ⟨68, true, (55721/500000)⟩⟩, ⟨.polynomial 45, [20, 8, 96, 73, 26, 61, 50], ⟨689, true, (30947/250000)⟩⟩, ⟨.polynomial 46, [79, 57, 22, 61, 21, 59, 35], ⟨379, true, (6367/62500)⟩⟩]
def state5 : List Endpoint := [⟨379, true, (6367/62500)⟩, ⟨689, true, (30947/250000)⟩, ⟨68, true, (55721/500000)⟩, ⟨467, true, (3941/40000)⟩, ⟨167, true, (3859/40000)⟩, ⟨678, true, (97191/1000000)⟩, ⟨169, true, (123271/1000000)⟩, ⟨356, true, (3557/20000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [100, 58, 64, 95, 99, 1, 35], ⟨67, true, (10631/100000)⟩⟩, ⟨.polynomial 48, [17, 100, 88], ⟨25, true, (182811/500000)⟩⟩, ⟨.polynomial 49, [13, 1, 79], ⟨37, true, (84437/250000)⟩⟩, ⟨.polynomial 50, [14, 13, 78], ⟨39, true, (381341/1000000)⟩⟩, ⟨.polynomial 51, [16, 103, 77], ⟨45, true, (9531/31250)⟩⟩, ⟨.polynomial 52, [106, 7, 19], ⟨48, true, (77443/250000)⟩⟩, ⟨.polynomial 53, [105, 5, 70], ⟨56, true, (29231/100000)⟩⟩, ⟨.polynomial 54, [6, 9, 12], ⟨78, true, (314943/1000000)⟩⟩]
def state6 : List Endpoint := [⟨78, true, (314943/1000000)⟩, ⟨56, true, (29231/100000)⟩, ⟨48, true, (77443/250000)⟩, ⟨45, true, (9531/31250)⟩, ⟨39, true, (381341/1000000)⟩, ⟨37, true, (84437/250000)⟩, ⟨25, true, (182811/500000)⟩, ⟨67, true, (10631/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [102, 96, 15], ⟨235, true, (7277/20000)⟩⟩, ⟨.polynomial 56, [99, 97, 27], ⟨245, true, (148849/500000)⟩⟩, ⟨.polynomial 57, [100, 95, 13], ⟨247, true, (11381/40000)⟩⟩, ⟨.polynomial 58, [99, 95, 28], ⟨258, true, (359641/1000000)⟩⟩, ⟨.polynomial 59, [97, 96, 17], ⟨278, true, (283191/1000000)⟩⟩, ⟨.polynomial 60, [97, 22, 14], ⟨289, true, (22039/62500)⟩⟩, ⟨.polynomial 61, [41, 14, 82], ⟨349, true, (22091/62500)⟩⟩, ⟨.polynomial 62, [34, 92, 19], ⟨137, true, (309081/1000000)⟩⟩]
def state7 : List Endpoint := [⟨137, true, (309081/1000000)⟩, ⟨349, true, (22091/62500)⟩, ⟨289, true, (22039/62500)⟩, ⟨278, true, (283191/1000000)⟩, ⟨258, true, (359641/1000000)⟩, ⟨247, true, (11381/40000)⟩, ⟨245, true, (148849/500000)⟩, ⟨235, true, (7277/20000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [29, 30, 77], ⟨148, true, (156797/500000)⟩⟩, ⟨.polynomial 64, [20, 85, 76], ⟨469, true, (11381/40000)⟩⟩, ⟨.polynomial 65, [42, 86, 76], ⟨489, true, (299057/1000000)⟩⟩, ⟨.polynomial 66, [86, 83, 23], ⟨156, true, (11299/40000)⟩⟩, ⟨.polynomial 67, [56, 37, 81], ⟨156, false, (13957/25000)⟩⟩, ⟨.polynomial 68, [47, 83, 79], ⟨589, true, (42869/125000)⟩⟩, ⟨.polynomial 69, [26, 83, 27], ⟨178, true, (143333/500000)⟩⟩, ⟨.polynomial 70, [84, 29, 24], ⟨189, true, (340059/1000000)⟩⟩]
def state8 : List Endpoint := [⟨189, true, (340059/1000000)⟩, ⟨178, true, (143333/500000)⟩, ⟨589, true, (42869/125000)⟩, ⟨156, false, (13957/25000)⟩, ⟨156, true, (11299/40000)⟩, ⟨489, true, (299057/1000000)⟩, ⟨469, true, (11381/40000)⟩, ⟨148, true, (156797/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 71, [13, 80], ⟨47, true, (64499/500000)⟩⟩, ⟨.polynomial 72, [7, 63], ⟨146, true, (36921/250000)⟩⟩, ⟨.polynomial 73, [89, 74], ⟨59, true, (28859/200000)⟩⟩, ⟨.polynomial 74, [56], ⟨123, true, (16547/125000)⟩⟩, ⟨.polynomial 75, [102], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 76, [109], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [85, 117, 129, 46, 135, 82], ⟨37, false, (576999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [86, 118, 130, 47, 62, 78], ⟨78, false, (578263/1000000)⟩⟩]
def state9 : List Endpoint := [⟨78, false, (578263/1000000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (16547/125000)⟩, ⟨59, true, (28859/200000)⟩, ⟨146, true, (36921/250000)⟩, ⟨47, true, (64499/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [87, 119, 131, 48, 89, 78], ⟨237, false, (272389/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [88, 120, 132, 49, 89, 78], ⟨247, false, (10899/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [89, 121, 133, 50, 137, 25], ⟨357, true, (84563/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [90, 122, 134, 51, 67, 7, 76], ⟨137, false, (550587/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [91, 123, 135, 52, 64, 128, 58], ⟨378, true, (48653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [92, 124, 136, 53, 32, 27], ⟨457, true, (24089/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [93, 125, 137, 54, 136, 26], ⟨578, true, (168453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [94, 126, 138, 55, 69, 125, 75], ⟨178, false, (63283/125000)⟩⟩]
def state10 : List Endpoint := [⟨178, false, (63283/125000)⟩, ⟨578, true, (168453/1000000)⟩, ⟨457, true, (24089/250000)⟩, ⟨378, true, (48653/500000)⟩, ⟨137, false, (550587/1000000)⟩, ⟨357, true, (84563/500000)⟩, ⟨247, false, (10899/20000)⟩, ⟨237, false, (272389/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨178, false, (63283/125000)⟩, ⟨578, true, (168453/1000000)⟩, ⟨457, true, (24089/250000)⟩, ⟨378, true, (48653/500000)⟩, ⟨137, false, (550587/1000000)⟩, ⟨357, true, (84563/500000)⟩, ⟨247, false, (10899/20000)⟩, ⟨237, false, (272389/500000)⟩, ⟨78, false, (578263/1000000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (16547/125000)⟩, ⟨59, true, (28859/200000)⟩, ⟨146, true, (36921/250000)⟩, ⟨47, true, (64499/500000)⟩, ⟨189, true, (340059/1000000)⟩, ⟨178, true, (143333/500000)⟩, ⟨589, true, (42869/125000)⟩, ⟨156, false, (13957/25000)⟩, ⟨156, true, (11299/40000)⟩, ⟨489, true, (299057/1000000)⟩, ⟨469, true, (11381/40000)⟩, ⟨148, true, (156797/500000)⟩, ⟨137, true, (309081/1000000)⟩, ⟨349, true, (22091/62500)⟩, ⟨289, true, (22039/62500)⟩, ⟨278, true, (283191/1000000)⟩, ⟨78, true, (314943/1000000)⟩, ⟨56, true, (29231/100000)⟩, ⟨48, true, (77443/250000)⟩, ⟨45, true, (9531/31250)⟩, ⟨39, true, (381341/1000000)⟩, ⟨37, true, (84437/250000)⟩, ⟨25, true, (182811/500000)⟩, ⟨67, true, (10631/100000)⟩, ⟨379, true, (6367/62500)⟩, ⟨689, true, (30947/250000)⟩, ⟨68, true, (55721/500000)⟩, ⟨467, true, (3941/40000)⟩, ⟨356, true, (3557/20000)⟩, ⟨346, true, (63903/500000)⟩, ⟨36, true, (69219/500000)⟩, ⟨136, true, (59803/500000)⟩, ⟨279, true, (68229/500000)⟩, ⟨358, true, (103899/1000000)⟩, ⟨15, true, (56851/500000)⟩, ⟨38, true, (19777/200000)⟩, ⟨18, true, (63827/500000)⟩, ⟨13, true, (125823/1000000)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨258, false, (205155483851/250000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨56, false, (493915976727/1000000000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨39, false, (820835801087/1000000000000)⟩, ⟨38, false, (614838552711/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨34, false, (1214429011/1562500000)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (318161/2000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 47, 48, 51, 59, 60, 62, 65, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 108, 111, 112, 114, 115, 117, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 136, 137, 138, 139, 141, 142, 143, 144, 145] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [70, 41, 106, 42, 103, 24, 84], ⟨167, true, (23771/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,9, true⟩, [70, 41, 30, 43, 33, 14], ⟨69, true, (151073/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [71, 7, 107, 35, 48, 91], ⟨157, true, (2407/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [12, 91, 38, 45, 107, 48, 4], ⟨568, true, (214499/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [71, 91, 2, 46, 34, 94, 25], ⟨468, true, (19039/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [72, 92, 3, 47, 33, 8, 80], ⟨678, true, (59469/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [71, 86, 41, 111, 36, 91, 1], ⟨478, true, (18123/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [72, 87, 42, 112, 111, 3], ⟨578, true, (85531/500000)⟩⟩]
def state11 : List Endpoint := [⟨578, true, (85531/500000)⟩, ⟨478, true, (18123/125000)⟩, ⟨678, true, (59469/500000)⟩, ⟨468, true, (19039/125000)⟩, ⟨568, true, (214499/1000000)⟩, ⟨157, true, (2407/25000)⟩, ⟨69, true, (151073/1000000)⟩, ⟨167, true, (23771/200000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [72, 4, 46, 37, 110, 89, 24], ⟨169, true, (175569/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 1, 37, 114, 111, 90, 25], ⟨179, true, (119269/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [18, 4, 48, 45, 41, 12, 95], ⟨456, true, (137249/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [73, 0, 107, 109, 120, 118, 57], ⟨16, true, (105051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [74, 1, 108, 110, 112, 102, 57], ⟨368, true, (94513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [19, 52, 106, 111, 110, 57], ⟨269, true, (35431/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [72, 11, 38, 19, 124, 48, 123], ⟨27, true, (47461/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [72, 6, 102, 58, 106, 40], ⟨346, true, (267/2000)⟩⟩]
def state12 : List Endpoint := [⟨346, true, (267/2000)⟩, ⟨27, true, (47461/250000)⟩, ⟨269, true, (35431/250000)⟩, ⟨368, true, (94513/1000000)⟩, ⟨16, true, (105051/1000000)⟩, ⟨456, true, (137249/1000000)⟩, ⟨179, true, (119269/1000000)⟩, ⟨169, true, (175569/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [73, 7, 103, 59, 106, 39, 37], ⟨468, true, (40087/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [74, 8, 104, 60, 62, 99, 35], ⟨568, true, (11419/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [75, 9, 105, 61, 21, 35, 93], ⟨678, true, (120987/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [75, 16, 103, 21, 125, 48, 7], ⟨67, true, (66517/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [74, 95, 103, 13, 127, 68, 122], ⟨17, true, (107127/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [75, 96, 104, 14, 118, 47], ⟨279, true, (146783/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [41, 21, 102, 19, 114, 113, 6], ⟨347, true, (96759/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [76, 100, 5, 43, 131, 72, 70], ⟨36, true, (34687/200000)⟩⟩]
def state13 : List Endpoint := [⟨36, true, (34687/200000)⟩, ⟨347, true, (96759/500000)⟩, ⟨279, true, (146783/1000000)⟩, ⟨17, true, (107127/1000000)⟩, ⟨67, true, (66517/500000)⟩, ⟨678, true, (120987/1000000)⟩, ⟨568, true, (11419/50000)⟩, ⟨468, true, (40087/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨36, true, (34687/200000)⟩, ⟨347, true, (96759/500000)⟩, ⟨279, true, (146783/1000000)⟩, ⟨17, true, (107127/1000000)⟩, ⟨67, true, (66517/500000)⟩, ⟨678, true, (120987/1000000)⟩, ⟨568, true, (11419/50000)⟩, ⟨468, true, (40087/250000)⟩, ⟨346, true, (267/2000)⟩, ⟨27, true, (47461/250000)⟩, ⟨269, true, (35431/250000)⟩, ⟨368, true, (94513/1000000)⟩, ⟨179, true, (119269/1000000)⟩, ⟨169, true, (175569/1000000)⟩, ⟨578, true, (85531/500000)⟩, ⟨478, true, (18123/125000)⟩, ⟨157, true, (2407/25000)⟩, ⟨167, true, (23771/200000)⟩, ⟨178, false, (63283/125000)⟩, ⟨457, true, (24089/250000)⟩, ⟨137, false, (550587/1000000)⟩, ⟨247, false, (10899/20000)⟩, ⟨237, false, (272389/500000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (16547/125000)⟩, ⟨59, true, (28859/200000)⟩, ⟨146, true, (36921/250000)⟩, ⟨47, true, (64499/500000)⟩, ⟨589, true, (42869/125000)⟩, ⟨156, true, (11299/40000)⟩, ⟨469, true, (11381/40000)⟩, ⟨278, true, (283191/1000000)⟩, ⟨379, true, (6367/62500)⟩, ⟨689, true, (30947/250000)⟩, ⟨356, true, (3557/20000)⟩, ⟨136, true, (59803/500000)⟩, ⟨358, true, (103899/1000000)⟩, ⟨15, true, (56851/500000)⟩, ⟨38, true, (19777/200000)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨258, false, (205155483851/250000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨235, false, (370079/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨56, false, (493915976727/1000000000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨39, false, (820835801087/1000000000000)⟩, ⟨38, false, (614838552711/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 21, 23, 24, 26, 28, 30, 31, 33, 34, 35, 36, 37, 38, 39, 42, 44, 46, 51, 60, 61, 64, 67, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 132, 133, 134] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [44, 66, 6, 31, 24, 25, 78], ⟨346, false, (197739/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [45, 67, 7, 32, 45], ⟨156, false, (503541/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [46, 68, 8, 33, 32, 44], ⟨689, false, (164451/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [46, 67, 70, 17, 39, 14, 79], ⟨367, true, (52491/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [22, 9, 70, 21, 30, 93, 92], ⟨236, true, (68289/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,8, false⟩, [23, 10, 71, 22, 87, 38], ⟨268, true, (1618/15625)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 4,5, false⟩, [24, 11, 72, 23, 81, 25, 80], ⟨456, true, (69033/500000)⟩⟩, ⟨.polynomial 0, [16, 99, 90], ⟨25, true, (93961/250000)⟩⟩]
def state14 : List Endpoint := [⟨25, true, (93961/250000)⟩, ⟨456, true, (69033/500000)⟩, ⟨268, true, (1618/15625)⟩, ⟨236, true, (68289/500000)⟩, ⟨367, true, (52491/500000)⟩, ⟨689, false, (164451/500000)⟩, ⟨156, false, (503541/1000000)⟩, ⟨346, false, (197739/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 77, [8, 101, 16], ⟨34, true, (79987/200000)⟩⟩, ⟨.polynomial 78, [9, 13, 5], ⟨37, true, (411451/1000000)⟩⟩, ⟨.polynomial 79, [39, 102, 29], ⟨45, true, (159177/500000)⟩⟩, ⟨.polynomial 80, [103, 15, 80], ⟨56, true, (159517/500000)⟩⟩, ⟨.polynomial 81, [7, 96, 48], ⟨235, true, (101857/250000)⟩⟩, ⟨.polynomial 82, [8, 94, 9], ⟨237, true, (2091/6250)⟩⟩, ⟨.polynomial 83, [100, 98, 7], ⟨245, true, (162033/500000)⟩⟩, ⟨.polynomial 84, [99, 9, 21], ⟨258, true, (106233/250000)⟩⟩]
def state15 : List Endpoint := [⟨258, true, (106233/250000)⟩, ⟨245, true, (162033/500000)⟩, ⟨237, true, (2091/6250)⟩, ⟨235, true, (101857/250000)⟩, ⟨56, true, (159517/500000)⟩, ⟨45, true, (159177/500000)⟩, ⟨37, true, (411451/1000000)⟩, ⟨34, true, (79987/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [99, 18, 83], ⟨259, true, (332783/1000000)⟩⟩, ⟨.polynomial 86, [11, 27, 52], ⟨289, true, (46133/125000)⟩⟩, ⟨.polynomial 1, [19, 52, 90], ⟨349, true, (38839/100000)⟩⟩, ⟨.polynomial 87, [56, 15, 36], ⟨137, true, (343443/1000000)⟩⟩, ⟨.polynomial 88, [57, 96, 33], ⟨139, true, (15527/40000)⟩⟩, ⟨.polynomial 89, [40, 94, 37], ⟨145, true, (71409/250000)⟩⟩, ⟨.polynomial 90, [50, 29, 88], ⟨148, true, (50129/125000)⟩⟩, ⟨.polynomial 2, [96, 95, 35], ⟨149, true, (305269/1000000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (305269/1000000)⟩, ⟨148, true, (50129/125000)⟩, ⟨145, true, (71409/250000)⟩, ⟨139, true, (15527/40000)⟩, ⟨137, true, (343443/1000000)⟩, ⟨349, true, (38839/100000)⟩, ⟨289, true, (46133/125000)⟩, ⟨259, true, (332783/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 91, [39, 96, 88], ⟨489, true, (41373/125000)⟩⟩, ⟨.polynomial 92, [42, 91, 30], ⟨178, true, (166421/500000)⟩⟩, ⟨.polynomial 93, [92, 39, 61], ⟨189, true, (392357/1000000)⟩⟩, ⟨.polynomial 3, [123, 66, 122, 121, 88], ⟨13, true, (129133/1000000)⟩⟩, ⟨.polynomial 4, [124, 119, 20, 68, 87], ⟨28, true, (58447/500000)⟩⟩, ⟨.polynomial 5, [124, 120, 0, 68, 90], ⟨18, true, (33451/250000)⟩⟩, ⟨.polynomial 7, [126, 108, 21, 118, 88], ⟨234, true, (149121/1000000)⟩⟩, ⟨.polynomial 94, [127, 108, 3, 18, 90], ⟨123, true, (134647/1000000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (134647/1000000)⟩, ⟨234, true, (149121/1000000)⟩, ⟨18, true, (33451/250000)⟩, ⟨28, true, (58447/500000)⟩, ⟨13, true, (129133/1000000)⟩, ⟨189, true, (392357/1000000)⟩, ⟨178, true, (166421/500000)⟩, ⟨489, true, (41373/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 8, [128, 70, 126, 120, 85], ⟨38, true, (20051/200000)⟩⟩, ⟨.polynomial 95, [1, 71, 121, 110, 86], ⟨138, true, (106101/1000000)⟩⟩, ⟨.polynomial 96, [114, 0, 112, 111, 59], ⟨358, true, (27159/250000)⟩⟩, ⟨.polynomial 97, [113, 111, 16, 46, 34], ⟨389, true, (1792/15625)⟩⟩, ⟨.polynomial 98, [5, 13, 123, 114, 61], ⟨248, true, (37117/250000)⟩⟩, ⟨.polynomial 99, [131, 120, 129, 24, 98], ⟨357, true, (88047/500000)⟩⟩, ⟨.polynomial 100, [27, 121, 130, 23, 99], ⟨457, true, (25677/250000)⟩⟩, ⟨.polynomial 101, [131, 23, 130, 122, 100], ⟨578, true, (44723/250000)⟩⟩]
def state18 : List Endpoint := [⟨578, true, (44723/250000)⟩, ⟨457, true, (25677/250000)⟩, ⟨357, true, (88047/500000)⟩, ⟨248, true, (37117/250000)⟩, ⟨389, true, (1792/15625)⟩, ⟨358, true, (27159/250000)⟩, ⟨138, true, (106101/1000000)⟩, ⟨38, true, (20051/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨578, true, (44723/250000)⟩, ⟨457, true, (25677/250000)⟩, ⟨357, true, (88047/500000)⟩, ⟨248, true, (37117/250000)⟩, ⟨389, true, (1792/15625)⟩, ⟨358, true, (27159/250000)⟩, ⟨38, true, (20051/200000)⟩, ⟨123, true, (134647/1000000)⟩, ⟨18, true, (33451/250000)⟩, ⟨28, true, (58447/500000)⟩, ⟨13, true, (129133/1000000)⟩, ⟨189, true, (392357/1000000)⟩, ⟨178, true, (166421/500000)⟩, ⟨489, true, (41373/125000)⟩, ⟨149, true, (305269/1000000)⟩, ⟨148, true, (50129/125000)⟩, ⟨145, true, (71409/250000)⟩, ⟨139, true, (15527/40000)⟩, ⟨137, true, (343443/1000000)⟩, ⟨289, true, (46133/125000)⟩, ⟨259, true, (332783/1000000)⟩, ⟨245, true, (162033/500000)⟩, ⟨237, true, (2091/6250)⟩, ⟨235, true, (101857/250000)⟩, ⟨56, true, (159517/500000)⟩, ⟨37, true, (411451/1000000)⟩, ⟨25, true, (93961/250000)⟩, ⟨236, true, (68289/500000)⟩, ⟨367, true, (52491/500000)⟩, ⟨689, false, (164451/500000)⟩, ⟨156, false, (503541/1000000)⟩, ⟨36, true, (34687/200000)⟩, ⟨17, true, (107127/1000000)⟩, ⟨67, true, (66517/500000)⟩, ⟨678, true, (120987/1000000)⟩, ⟨568, true, (11419/50000)⟩, ⟨468, true, (40087/250000)⟩, ⟨368, true, (94513/1000000)⟩, ⟨179, true, (119269/1000000)⟩, ⟨167, true, (23771/200000)⟩, ⟨178, false, (63283/125000)⟩, ⟨137, false, (550587/1000000)⟩, ⟨247, false, (10899/20000)⟩, ⟨237, false, (272389/500000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨59, true, (28859/200000)⟩, ⟨47, true, (64499/500000)⟩, ⟨469, true, (11381/40000)⟩, ⟨15, true, (56851/500000)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨258, false, (205155483851/250000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨235, false, (370079/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨56, false, (493915976727/1000000000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨39, false, (820835801087/1000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 30, 32, 35, 36, 37, 38, 40, 43, 44, 45, 46, 47, 51, 52, 57, 58, 60, 61, 62, 63, 64, 67, 69, 72, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 136] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 102, [49, 2, 98, 84, 67], ⟨157, true, (97191/1000000)⟩⟩, ⟨.polynomial 103, [102, 15, 97, 95, 60], ⟨14, true, (161147/1000000)⟩⟩, ⟨.polynomial 15, [12, 80, 98, 86, 59], ⟨15, true, (114161/1000000)⟩⟩, ⟨.polynomial 19, [98, 82, 92, 8, 63], ⟨138, true, (21439/200000)⟩⟩, ⟨.polynomial 22, [96, 76, 23, 84, 58], ⟨279, true, (149089/1000000)⟩⟩, ⟨.polynomial 23, [79, 105, 42, 2, 1, 29, 68], ⟨136, true, (12523/100000)⟩⟩, ⟨.polynomial 104, [21, 89, 19, 0, 20, 43, 57], ⟨346, true, (2492/15625)⟩⟩, ⟨.polynomial 30, [33, 88, 97, 5, 105, 101, 63], ⟨27, true, (98763/500000)⟩⟩]
def state19 : List Endpoint := [⟨27, true, (98763/500000)⟩, ⟨346, true, (2492/15625)⟩, ⟨136, true, (12523/100000)⟩, ⟨279, true, (149089/1000000)⟩, ⟨138, true, (21439/200000)⟩, ⟨15, true, (114161/1000000)⟩, ⟨14, true, (161147/1000000)⟩, ⟨157, true, (97191/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 105, [110, 7, 31, 40, 34, 26, 75], ⟨127, true, (208907/1000000)⟩⟩, ⟨.polynomial 36, [33, 20, 85, 17, 55, 83, 62], ⟨69, true, (13329/62500)⟩⟩, ⟨.polynomial 37, [101, 21, 86, 99, 30, 84, 63], ⟨269, true, (154679/1000000)⟩⟩, ⟨.polynomial 106, [88, 7, 39, 90, 13, 85, 51], ⟨356, true, (195951/1000000)⟩⟩, ⟨.polynomial 40, [0, 108, 36, 29, 43, 90, 79], ⟨169, true, (36363/200000)⟩⟩, ⟨.polynomial 43, [100, 52, 29, 41, 99, 90, 71], ⟨467, true, (106509/1000000)⟩⟩, ⟨.polynomial 44, [114, 88, 11, 51, 24, 49, 72], ⟨68, true, (4819/40000)⟩⟩, ⟨.polynomial 107, [22, 49, 6, 52, 37, 89, 56], ⟨268, true, (121959/1000000)⟩⟩]
def state20 : List Endpoint := [⟨268, true, (121959/1000000)⟩, ⟨68, true, (4819/40000)⟩, ⟨467, true, (106509/1000000)⟩, ⟨169, true, (36363/200000)⟩, ⟨356, true, (195951/1000000)⟩, ⟨269, true, (154679/1000000)⟩, ⟨69, true, (13329/62500)⟩, ⟨127, true, (208907/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 45, [21, 6, 113, 99, 22, 92, 83], ⟨689, true, (66477/500000)⟩⟩, ⟨.polynomial 108, [102, 6, 20, 100, 112, 65, 46], ⟨234, true, (166169/1000000)⟩⟩, ⟨.polynomial 46, [102, 90, 14, 93, 23, 56, 71], ⟨379, true, (6627/62500)⟩⟩, ⟨.polynomial 48, [11, 117, 109], ⟨25, true, (191763/500000)⟩⟩, ⟨.polynomial 51, [67, 118, 21], ⟨45, true, (162353/500000)⟩⟩, ⟨.polynomial 52, [120, 6, 57], ⟨48, true, (373823/1000000)⟩⟩, ⟨.polynomial 54, [55, 7, 56], ⟨78, true, (11703/31250)⟩⟩, ⟨.polynomial 55, [50, 114, 11], ⟨235, true, (425529/1000000)⟩⟩]
def state21 : List Endpoint := [⟨235, true, (425529/1000000)⟩, ⟨78, true, (11703/31250)⟩, ⟨48, true, (373823/1000000)⟩, ⟨45, true, (162353/500000)⟩, ⟨25, true, (191763/500000)⟩, ⟨379, true, (6627/62500)⟩, ⟨234, true, (166169/1000000)⟩, ⟨689, true, (66477/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 57, [117, 112, 10], ⟨247, true, (292509/1000000)⟩⟩, ⟨.polynomial 58, [116, 9, 60], ⟨258, true, (443339/1000000)⟩⟩, ⟨.polynomial 109, [116, 21, 101], ⟨259, true, (335089/1000000)⟩⟩, ⟨.polynomial 60, [11, 16, 10], ⟨289, true, (51199/125000)⟩⟩, ⟨.polynomial 110, [29, 109, 27], ⟨145, true, (292899/1000000)⟩⟩, ⟨.polynomial 64, [15, 109, 102], ⟨469, true, (292509/1000000)⟩⟩, ⟨.polynomial 66, [29, 107, 69], ⟨156, true, (154523/500000)⟩⟩, ⟨.polynomial 68, [31, 106, 103], ⟨589, true, (91223/250000)⟩⟩]
def state22 : List Endpoint := [⟨589, true, (91223/250000)⟩, ⟨156, true, (154523/500000)⟩, ⟨469, true, (292509/1000000)⟩, ⟨145, true, (292899/1000000)⟩, ⟨289, true, (51199/125000)⟩, ⟨259, true, (335089/1000000)⟩, ⟨258, true, (443339/1000000)⟩, ⟨247, true, (292509/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨589, true, (91223/250000)⟩, ⟨156, true, (154523/500000)⟩, ⟨469, true, (292509/1000000)⟩, ⟨145, true, (292899/1000000)⟩, ⟨289, true, (51199/125000)⟩, ⟨259, true, (335089/1000000)⟩, ⟨258, true, (443339/1000000)⟩, ⟨247, true, (292509/1000000)⟩, ⟨235, true, (425529/1000000)⟩, ⟨78, true, (11703/31250)⟩, ⟨48, true, (373823/1000000)⟩, ⟨45, true, (162353/500000)⟩, ⟨25, true, (191763/500000)⟩, ⟨379, true, (6627/62500)⟩, ⟨234, true, (166169/1000000)⟩, ⟨689, true, (66477/500000)⟩, ⟨268, true, (121959/1000000)⟩, ⟨68, true, (4819/40000)⟩, ⟨467, true, (106509/1000000)⟩, ⟨169, true, (36363/200000)⟩, ⟨356, true, (195951/1000000)⟩, ⟨269, true, (154679/1000000)⟩, ⟨69, true, (13329/62500)⟩, ⟨27, true, (98763/500000)⟩, ⟨346, true, (2492/15625)⟩, ⟨136, true, (12523/100000)⟩, ⟨279, true, (149089/1000000)⟩, ⟨15, true, (114161/1000000)⟩, ⟨14, true, (161147/1000000)⟩, ⟨389, true, (1792/15625)⟩, ⟨358, true, (27159/250000)⟩, ⟨38, true, (20051/200000)⟩, ⟨18, true, (33451/250000)⟩, ⟨28, true, (58447/500000)⟩, ⟨13, true, (129133/1000000)⟩, ⟨178, true, (166421/500000)⟩, ⟨489, true, (41373/125000)⟩, ⟨148, true, (50129/125000)⟩, ⟨245, true, (162033/500000)⟩, ⟨237, true, (2091/6250)⟩, ⟨56, true, (159517/500000)⟩, ⟨37, true, (411451/1000000)⟩, ⟨367, true, (52491/500000)⟩, ⟨156, false, (503541/1000000)⟩, ⟨36, true, (34687/200000)⟩, ⟨17, true, (107127/1000000)⟩, ⟨67, true, (66517/500000)⟩, ⟨247, false, (10899/20000)⟩, ⟨237, false, (272389/500000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨235, false, (370079/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨56, false, (493915976727/1000000000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨39, false, (820835801087/1000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 36, 37, 38, 40, 41, 42, 44, 45, 47, 53, 54, 56, 57, 60, 62, 63, 64, 65, 74, 75, 76, 77, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 70, [74, 19, 15], ⟨189, true, (407769/1000000)⟩⟩, ⟨.polynomial 111, [11, 71], ⟨248, true, (42371/250000)⟩⟩, ⟨.polynomial 71, [9, 72], ⟨47, true, (66309/500000)⟩⟩, ⟨.polynomial 112, [8, 72], ⟨59, true, (18069/125000)⟩⟩, ⟨.polynomial 72, [6, 60], ⟨146, true, (151829/1000000)⟩⟩, ⟨.polynomial 74, [19], ⟨123, true, (166169/1000000)⟩⟩, ⟨.polynomial 75, [9], ⟨134, false, (707101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [76, 97, 105, 30, 40, 70], ⟨78, false, (288137/500000)⟩⟩]
def state23 : List Endpoint := [⟨78, false, (288137/500000)⟩, ⟨134, false, (707101/1000000)⟩, ⟨123, true, (166169/1000000)⟩, ⟨146, true, (151829/1000000)⟩, ⟨59, true, (18069/125000)⟩, ⟨47, true, (66309/500000)⟩, ⟨248, true, (42371/250000)⟩, ⟨189, true, (407769/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [77, 98, 106, 31, 108, 16], ⟨357, true, (178987/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [78, 99, 107, 32, 43, 3, 68], ⟨137, false, (108931/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [79, 100, 108, 33, 41, 105, 40], ⟨378, true, (99469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [80, 101, 109, 34, 22, 49], ⟨457, true, (25931/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [81, 102, 110, 35, 109, 18], ⟨578, true, (36367/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [82, 103, 111, 36, 45, 102, 67], ⟨178, false, (505281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [81, 5, 112, 55, 41, 98], ⟨157, true, (97663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [64, 57, 61, 59, 112, 45, 2], ⟨568, true, (118571/500000)⟩⟩]
def state24 : List Endpoint := [⟨568, true, (118571/500000)⟩, ⟨157, true, (97663/1000000)⟩, ⟨178, false, (505281/1000000)⟩, ⟨578, true, (36367/200000)⟩, ⟨457, true, (25931/250000)⟩, ⟨378, true, (99469/1000000)⟩, ⟨137, false, (108931/200000)⟩, ⟨357, true, (178987/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [82, 99, 38, 60, 26, 101, 52], ⟨468, true, (1751/10000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [83, 100, 39, 61, 26, 6, 89], ⟨678, true, (126573/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [83, 1, 35, 117, 63, 99, 53], ⟨167, true, (1994/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [83, 96, 65, 117, 29, 101, 2], ⟨478, true, (32267/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [83, 4, 37, 60, 116, 98, 19], ⟨169, true, (25977/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [84, 8, 30, 119, 117, 99, 20], ⟨179, true, (126469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 4, 39, 68, 124, 61, 117], ⟨236, true, (287/2000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [71, 65, 111, 0, 61, 110, 11], ⟨456, true, (150657/1000000)⟩⟩]
def state25 : List Endpoint := [⟨456, true, (150657/1000000)⟩, ⟨236, true, (287/2000)⟩, ⟨179, true, (126469/1000000)⟩, ⟨169, true, (25977/125000)⟩, ⟨478, true, (32267/200000)⟩, ⟨167, true, (1994/15625)⟩, ⟨678, true, (126573/1000000)⟩, ⟨468, true, (1751/10000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [71, 42, 112, 117, 125, 52, 69], ⟨16, true, (669/6250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [86, 27, 46, 118, 120, 110, 54], ⟨368, true, (47659/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [87, 106, 52, 33, 121, 111, 55], ⟨378, true, (100291/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [17, 8, 69, 52, 57, 106, 14], ⟨568, true, (119147/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [86, 7, 111, 53, 113, 65, 64], ⟨468, true, (90083/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [87, 8, 112, 54, 2, 64, 101], ⟨678, true, (128523/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [87, 15, 111, 18, 129, 70, 5], ⟨67, true, (27737/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [86, 103, 111, 11, 59, 63, 127], ⟨17, true, (108279/1000000)⟩⟩]
def state26 : List Endpoint := [⟨17, true, (108279/1000000)⟩, ⟨67, true, (27737/200000)⟩, ⟨678, true, (128523/1000000)⟩, ⟨468, true, (90083/500000)⟩, ⟨568, true, (119147/500000)⟩, ⟨378, true, (100291/1000000)⟩, ⟨368, true, (47659/500000)⟩, ⟨16, true, (669/6250)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨17, true, (108279/1000000)⟩, ⟨67, true, (27737/200000)⟩, ⟨678, true, (128523/1000000)⟩, ⟨468, true, (90083/500000)⟩, ⟨568, true, (119147/500000)⟩, ⟨368, true, (47659/500000)⟩, ⟨456, true, (150657/1000000)⟩, ⟨179, true, (126469/1000000)⟩, ⟨169, true, (25977/125000)⟩, ⟨478, true, (32267/200000)⟩, ⟨167, true, (1994/15625)⟩, ⟨157, true, (97663/1000000)⟩, ⟨178, false, (505281/1000000)⟩, ⟨578, true, (36367/200000)⟩, ⟨457, true, (25931/250000)⟩, ⟨137, false, (108931/200000)⟩, ⟨134, false, (707101/1000000)⟩, ⟨123, true, (166169/1000000)⟩, ⟨146, true, (151829/1000000)⟩, ⟨59, true, (18069/125000)⟩, ⟨47, true, (66309/500000)⟩, ⟨248, true, (42371/250000)⟩, ⟨589, true, (91223/250000)⟩, ⟨156, true, (154523/500000)⟩, ⟨469, true, (292509/1000000)⟩, ⟨289, true, (51199/125000)⟩, ⟨25, true, (191763/500000)⟩, ⟨379, true, (6627/62500)⟩, ⟨689, true, (66477/500000)⟩, ⟨268, true, (121959/1000000)⟩, ⟨356, true, (195951/1000000)⟩, ⟨346, true, (2492/15625)⟩, ⟨136, true, (12523/100000)⟩, ⟨15, true, (114161/1000000)⟩, ⟨358, true, (27159/250000)⟩, ⟨38, true, (20051/200000)⟩, ⟨28, true, (58447/500000)⟩, ⟨13, true, (129133/1000000)⟩, ⟨178, true, (166421/500000)⟩, ⟨148, true, (50129/125000)⟩, ⟨237, true, (2091/6250)⟩, ⟨156, false, (503541/1000000)⟩, ⟨247, false, (10899/20000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨235, false, (370079/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨39, false, (820835801087/1000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 17, 18, 19, 20, 22, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 44, 45, 47, 48, 52, 56, 57, 59, 62, 63, 65, 66, 67, 69, 71, 75, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [49, 65, 73, 9, 85, 25], ⟨279, true, (38693/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [42, 11, 71, 12, 81, 80, 32], ⟨347, true, (102741/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [43, 12, 72, 13, 77, 41, 5], ⟨478, true, (166797/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [51, 70, 7, 26, 96, 40, 38], ⟨36, true, (87767/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [52, 71, 8, 27, 37, 61], ⟨56, false, (98079/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [53, 72, 9, 28, 49, 21, 83], ⟨346, false, (181067/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [54, 73, 10, 29, 54], ⟨156, false, (493627/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [55, 74, 11, 30, 29, 53], ⟨689, false, (152349/500000)⟩⟩]
def state27 : List Endpoint := [⟨689, false, (152349/500000)⟩, ⟨156, false, (493627/1000000)⟩, ⟨346, false, (181067/500000)⟩, ⟨56, false, (98079/200000)⟩, ⟨36, true, (87767/500000)⟩, ⟨478, true, (166797/1000000)⟩, ⟨347, true, (102741/500000)⟩, ⟨279, true, (38693/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [56, 46, 21, 19, 34, 102, 44], ⟨27, true, (213051/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 74, 77, 22, 39, 14, 85], ⟨367, true, (21521/200000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [22, 12, 77, 20, 27, 50, 98], ⟨236, true, (156071/1000000)⟩⟩, ⟨.polynomial 0, [2, 102, 94], ⟨25, true, (399051/1000000)⟩⟩, ⟨.polynomial 78, [8, 13, 2], ⟨37, true, (6591/15625)⟩⟩, ⟨.polynomial 79, [33, 104, 27], ⟨45, true, (164671/500000)⟩⟩, ⟨.polynomial 80, [105, 15, 84], ⟨56, true, (64937/200000)⟩⟩, ⟨.polynomial 81, [4, 99, 45], ⟨235, true, (222511/500000)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (222511/500000)⟩, ⟨56, true, (64937/200000)⟩, ⟨45, true, (164671/500000)⟩, ⟨37, true, (6591/15625)⟩, ⟨25, true, (399051/1000000)⟩, ⟨236, true, (156071/1000000)⟩, ⟨367, true, (21521/200000)⟩, ⟨27, true, (213051/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 82, [5, 97, 6], ⟨237, true, (89169/250000)⟩⟩, ⟨.polynomial 83, [103, 101, 23], ⟨245, true, (336657/1000000)⟩⟩, ⟨.polynomial 84, [102, 47, 22], ⟨258, true, (453253/1000000)⟩⟩, ⟨.polynomial 85, [102, 18, 87], ⟨259, true, (85193/250000)⟩⟩, ⟨.polynomial 1, [18, 47, 93], ⟨349, true, (202257/500000)⟩⟩, ⟨.polynomial 87, [53, 11, 31], ⟨137, true, (360451/1000000)⟩⟩, ⟨.polynomial 89, [36, 96, 33], ⟨145, true, (294387/1000000)⟩⟩, ⟨.polynomial 90, [41, 26, 90], ⟨148, true, (84999/200000)⟩⟩]
def state29 : List Endpoint := [⟨148, true, (84999/200000)⟩, ⟨145, true, (294387/1000000)⟩, ⟨137, true, (360451/1000000)⟩, ⟨349, true, (202257/500000)⟩, ⟨259, true, (85193/250000)⟩, ⟨258, true, (453253/1000000)⟩, ⟨245, true, (336657/1000000)⟩, ⟨237, true, (89169/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 2, [98, 97, 31], ⟨149, true, (312469/1000000)⟩⟩, ⟨.polynomial 91, [22, 98, 90], ⟨489, true, (352797/1000000)⟩⟩, ⟨.polynomial 92, [36, 93, 28], ⟨178, true, (349139/1000000)⟩⟩, ⟨.polynomial 93, [94, 35, 55], ⟨189, true, (43377/100000)⟩⟩, ⟨.polynomial 3, [123, 61, 122, 121, 90], ⟨13, true, (129207/1000000)⟩⟩, ⟨.polynomial 4, [124, 119, 17, 64, 89], ⟨28, true, (751/6250)⟩⟩, ⟨.polynomial 5, [124, 120, 0, 63, 92], ⟨18, true, (134537/1000000)⟩⟩, ⟨.polynomial 8, [126, 65, 124, 119, 87], ⟨38, true, (2017/20000)⟩⟩]
def state30 : List Endpoint := [⟨38, true, (2017/20000)⟩, ⟨18, true, (134537/1000000)⟩, ⟨28, true, (751/6250)⟩, ⟨13, true, (129207/1000000)⟩, ⟨189, true, (43377/100000)⟩, ⟨178, true, (349139/1000000)⟩, ⟨489, true, (352797/1000000)⟩, ⟨149, true, (312469/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 95, [49, 66, 120, 109, 88], ⟨138, true, (111589/1000000)⟩⟩, ⟨.polynomial 96, [113, 0, 111, 110, 49], ⟨358, true, (111779/1000000)⟩⟩, ⟨.polynomial 97, [112, 110, 13, 39, 28], ⟨389, true, (32589/250000)⟩⟩, ⟨.polynomial 99, [128, 118, 126, 19, 97], ⟨357, true, (22763/125000)⟩⟩, ⟨.polynomial 100, [22, 119, 127, 18, 98], ⟨457, true, (53239/500000)⟩⟩, ⟨.polynomial 101, [128, 18, 127, 120, 99], ⟨578, true, (9171/50000)⟩⟩, ⟨.polynomial 102, [71, 2, 129, 115, 98], ⟨157, true, (12259/125000)⟩⟩, ⟨.polynomial 103, [133, 14, 128, 126, 93], ⟨14, true, (81287/500000)⟩⟩]
def state31 : List Endpoint := [⟨14, true, (81287/500000)⟩, ⟨157, true, (12259/125000)⟩, ⟨578, true, (9171/50000)⟩, ⟨457, true, (53239/500000)⟩, ⟨357, true, (22763/125000)⟩, ⟨389, true, (32589/250000)⟩, ⟨358, true, (111779/1000000)⟩, ⟨138, true, (111589/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨14, true, (81287/500000)⟩, ⟨157, true, (12259/125000)⟩, ⟨578, true, (9171/50000)⟩, ⟨457, true, (53239/500000)⟩, ⟨389, true, (32589/250000)⟩, ⟨358, true, (111779/1000000)⟩, ⟨138, true, (111589/1000000)⟩, ⟨38, true, (2017/20000)⟩, ⟨18, true, (134537/1000000)⟩, ⟨28, true, (751/6250)⟩, ⟨13, true, (129207/1000000)⟩, ⟨189, true, (43377/100000)⟩, ⟨178, true, (349139/1000000)⟩, ⟨489, true, (352797/1000000)⟩, ⟨149, true, (312469/1000000)⟩, ⟨148, true, (84999/200000)⟩, ⟨145, true, (294387/1000000)⟩, ⟨137, true, (360451/1000000)⟩, ⟨259, true, (85193/250000)⟩, ⟨245, true, (336657/1000000)⟩, ⟨237, true, (89169/250000)⟩, ⟨235, true, (222511/500000)⟩, ⟨56, true, (64937/200000)⟩, ⟨37, true, (6591/15625)⟩, ⟨25, true, (399051/1000000)⟩, ⟨236, true, (156071/1000000)⟩, ⟨367, true, (21521/200000)⟩, ⟨27, true, (213051/1000000)⟩, ⟨689, false, (152349/500000)⟩, ⟨156, false, (493627/1000000)⟩, ⟨56, false, (98079/200000)⟩, ⟨36, true, (87767/500000)⟩, ⟨279, true, (38693/250000)⟩, ⟨17, true, (108279/1000000)⟩, ⟨67, true, (27737/200000)⟩, ⟨678, true, (128523/1000000)⟩, ⟨468, true, (90083/500000)⟩, ⟨568, true, (119147/500000)⟩, ⟨368, true, (47659/500000)⟩, ⟨179, true, (126469/1000000)⟩, ⟨169, true, (25977/125000)⟩, ⟨167, true, (1994/15625)⟩, ⟨178, false, (505281/1000000)⟩, ⟨137, false, (108931/200000)⟩, ⟨123, true, (166169/1000000)⟩, ⟨59, true, (18069/125000)⟩, ⟨47, true, (66309/500000)⟩, ⟨248, true, (42371/250000)⟩, ⟨469, true, (292509/1000000)⟩, ⟨247, false, (10899/20000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨39, false, (820835801087/1000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 52, 55, 57, 59, 60, 61, 64, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 113, [8, 77, 95, 78, 53], ⟨15, true, (22843/200000)⟩⟩, ⟨.polynomial 114, [24, 90, 98, 21, 53], ⟨357, true, (18297/100000)⟩⟩, ⟨.polynomial 23, [75, 101, 40, 1, 8, 24, 65], ⟨136, true, (25533/200000)⟩⟩, ⟨.polynomial 115, [41, 48, 7, 25, 85, 99, 69], ⟨689, true, (138659/1000000)⟩⟩, ⟨.polynomial 104, [19, 86, 17, 1, 18, 42, 57], ⟨346, true, (21187/125000)⟩⟩, ⟨.polynomial 105, [106, 6, 26, 38, 29, 22, 71], ⟨127, true, (11559/50000)⟩⟩, ⟨.polynomial 36, [28, 17, 81, 14, 51, 79, 61], ⟨69, true, (14533/62500)⟩⟩, ⟨.polynomial 37, [97, 18, 82, 95, 25, 80, 62], ⟨269, true, (160249/1000000)⟩⟩]
def state32 : List Endpoint := [⟨269, true, (160249/1000000)⟩, ⟨69, true, (14533/62500)⟩, ⟨127, true, (11559/50000)⟩, ⟨346, true, (21187/125000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨136, true, (25533/200000)⟩, ⟨357, true, (18297/100000)⟩, ⟨15, true, (22843/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 106, [84, 14, 34, 86, 6, 81, 50], ⟨356, true, (20201/100000)⟩⟩, ⟨.polynomial 43, [95, 50, 25, 35, 94, 85, 69], ⟨467, true, (109761/1000000)⟩⟩, ⟨.polynomial 44, [109, 83, 9, 48, 20, 47, 70], ⟨68, true, (61039/500000)⟩⟩, ⟨.polynomial 107, [55, 46, 5, 49, 31, 84, 54], ⟨268, true, (140571/1000000)⟩⟩, ⟨.polynomial 108, [96, 4, 59, 94, 106, 60, 40], ⟨234, true, (1187/6250)⟩⟩, ⟨.polynomial 46, [96, 84, 19, 87, 18, 52, 68], ⟨379, true, (107957/1000000)⟩⟩, ⟨.polynomial 116, [84, 38, 80], ⟨235, false, (364641/500000)⟩⟩, ⟨.polynomial 117, [46, 37, 6], ⟨35, true, (702229/1000000)⟩⟩]
def state33 : List Endpoint := [⟨35, true, (702229/1000000)⟩, ⟨235, false, (364641/500000)⟩, ⟨379, true, (107957/1000000)⟩, ⟨234, true, (1187/6250)⟩, ⟨268, true, (140571/1000000)⟩, ⟨68, true, (61039/500000)⟩, ⟨467, true, (109761/1000000)⟩, ⟨356, true, (20201/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 51, [62, 113, 19], ⟨45, true, (5189/15625)⟩⟩, ⟨.polynomial 52, [115, 6, 53], ⟨48, true, (98811/250000)⟩⟩, ⟨.polynomial 54, [52, 7, 53], ⟨78, true, (194643/500000)⟩⟩, ⟨.polynomial 55, [44, 109, 10], ⟨235, true, (451081/1000000)⟩⟩, ⟨.polynomial 57, [112, 107, 10], ⟨247, true, (295761/1000000)⟩⟩, ⟨.polynomial 58, [111, 9, 58], ⟨258, true, (94373/200000)⟩⟩, ⟨.polynomial 60, [10, 14, 18], ⟨289, true, (439479/1000000)⟩⟩, ⟨.polynomial 110, [26, 103, 24], ⟨145, true, (5951/20000)⟩⟩]
def state34 : List Endpoint := [⟨145, true, (5951/20000)⟩, ⟨289, true, (439479/1000000)⟩, ⟨258, true, (94373/200000)⟩, ⟨247, true, (295761/1000000)⟩, ⟨235, true, (451081/1000000)⟩, ⟨78, true, (194643/500000)⟩, ⟨48, true, (98811/250000)⟩, ⟨45, true, (5189/15625)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 64, [14, 103, 96], ⟨469, true, (295761/1000000)⟩⟩, ⟨.polynomial 66, [26, 101, 66], ⟨156, true, (9959/31250)⟩⟩, ⟨.polynomial 68, [28, 100, 97], ⟨589, true, (18471/50000)⟩⟩, ⟨.polynomial 70, [100, 67, 23], ⟨189, true, (17579/40000)⟩⟩, ⟨.polynomial 71, [7, 97], ⟨47, true, (33523/250000)⟩⟩, ⟨.polynomial 112, [47, 97], ⟨59, true, (147003/1000000)⟩⟩, ⟨.polynomial 72, [5, 87], ⟨146, true, (153517/1000000)⟩⟩, ⟨.polynomial 74, [18], ⟨123, true, (1187/6250)⟩⟩]
def state35 : List Endpoint := [⟨123, true, (1187/6250)⟩, ⟨146, true, (153517/1000000)⟩, ⟨59, true, (147003/1000000)⟩, ⟨47, true, (33523/250000)⟩, ⟨189, true, (17579/40000)⟩, ⟨589, true, (18471/50000)⟩, ⟨156, true, (9959/31250)⟩, ⟨469, true, (295761/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 75, [8], ⟨134, false, (14049/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [101, 122, 130, 60, 103, 18], ⟨237, false, (537379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [102, 123, 131, 61, 18, 14], ⟨357, true, (46097/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [103, 124, 132, 62, 45, 3, 95], ⟨137, false, (270423/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [104, 125, 133, 63, 19, 55], ⟨457, true, (53459/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [105, 126, 134, 64, 133, 15], ⟨578, true, (46599/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [106, 127, 135, 65, 46, 126, 93], ⟨178, false, (126291/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [105, 4, 136, 62, 38, 122], ⟨157, true, (98383/1000000)⟩⟩]
def state36 : List Endpoint := [⟨157, true, (98383/1000000)⟩, ⟨178, false, (126291/250000)⟩, ⟨578, true, (46599/250000)⟩, ⟨457, true, (53459/500000)⟩, ⟨137, false, (270423/500000)⟩, ⟨357, true, (46097/250000)⟩, ⟨237, false, (537379/1000000)⟩, ⟨134, false, (14049/20000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨157, true, (98383/1000000)⟩, ⟨178, false, (126291/250000)⟩, ⟨578, true, (46599/250000)⟩, ⟨457, true, (53459/500000)⟩, ⟨137, false, (270423/500000)⟩, ⟨237, false, (537379/1000000)⟩, ⟨134, false, (14049/20000)⟩, ⟨123, true, (1187/6250)⟩, ⟨146, true, (153517/1000000)⟩, ⟨59, true, (147003/1000000)⟩, ⟨47, true, (33523/250000)⟩, ⟨189, true, (17579/40000)⟩, ⟨589, true, (18471/50000)⟩, ⟨156, true, (9959/31250)⟩, ⟨469, true, (295761/1000000)⟩, ⟨289, true, (439479/1000000)⟩, ⟨247, true, (295761/1000000)⟩, ⟨78, true, (194643/500000)⟩, ⟨48, true, (98811/250000)⟩, ⟨35, true, (702229/1000000)⟩, ⟨235, false, (364641/500000)⟩, ⟨379, true, (107957/1000000)⟩, ⟨234, true, (1187/6250)⟩, ⟨268, true, (140571/1000000)⟩, ⟨68, true, (61039/500000)⟩, ⟨467, true, (109761/1000000)⟩, ⟨356, true, (20201/100000)⟩, ⟨269, true, (160249/1000000)⟩, ⟨69, true, (14533/62500)⟩, ⟨346, true, (21187/125000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨136, true, (25533/200000)⟩, ⟨15, true, (22843/200000)⟩, ⟨14, true, (81287/500000)⟩, ⟨389, true, (32589/250000)⟩, ⟨358, true, (111779/1000000)⟩, ⟨38, true, (2017/20000)⟩, ⟨18, true, (134537/1000000)⟩, ⟨28, true, (751/6250)⟩, ⟨13, true, (129207/1000000)⟩, ⟨178, true, (349139/1000000)⟩, ⟨489, true, (352797/1000000)⟩, ⟨148, true, (84999/200000)⟩, ⟨245, true, (336657/1000000)⟩, ⟨237, true, (89169/250000)⟩, ⟨56, true, (64937/200000)⟩, ⟨25, true, (399051/1000000)⟩, ⟨236, true, (156071/1000000)⟩, ⟨367, true, (21521/200000)⟩, ⟨156, false, (493627/1000000)⟩, ⟨56, false, (98079/200000)⟩, ⟨36, true, (87767/500000)⟩, ⟨279, true, (38693/250000)⟩, ⟨17, true, (108279/1000000)⟩, ⟨67, true, (27737/200000)⟩, ⟨247, false, (10899/20000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨39, false, (820835801087/1000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 39, 40, 44, 45, 47, 48, 49, 50, 52, 53, 55, 59, 60, 62, 64, 65, 66, 69, 70, 71, 72, 73, 74, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 141] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [56, 48, 54, 51, 101, 35, 2], ⟨568, true, (243057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [72, 89, 29, 52, 19, 91, 42], ⟨468, true, (182801/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [72, 0, 26, 105, 55, 88, 42], ⟨167, true, (130179/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 85, 57, 105, 21, 90, 1], ⟨478, true, (41837/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [73, 3, 28, 49, 104, 87, 15], ⟨169, true, (11081/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [74, 7, 22, 107, 105, 88, 16], ⟨179, true, (1623/12500)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [11, 54, 99, 53, 49, 98, 9], ⟨456, true, (156901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [62, 32, 100, 104, 111, 40, 60], ⟨16, true, (2687/25000)⟩⟩]
def state37 : List Endpoint := [⟨16, true, (2687/25000)⟩, ⟨456, true, (156901/1000000)⟩, ⟨179, true, (1623/12500)⟩, ⟨169, true, (11081/50000)⟩, ⟨478, true, (41837/250000)⟩, ⟨167, true, (130179/1000000)⟩, ⟨468, true, (182801/1000000)⟩, ⟨568, true, (243057/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [76, 22, 35, 105, 107, 98, 42], ⟨368, true, (3031/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [77, 94, 61, 25, 108, 99, 43], ⟨378, true, (52849/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [14, 7, 58, 41, 45, 94, 12], ⟨568, true, (61307/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [76, 6, 99, 42, 101, 53, 52], ⟨468, true, (94253/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [77, 7, 100, 43, 2, 52, 89], ⟨678, true, (1659/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [77, 13, 99, 16, 116, 58, 5], ⟨67, true, (6997/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [76, 91, 99, 10, 47, 51, 114], ⟨17, true, (54291/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [77, 92, 100, 11, 111, 30], ⟨279, true, (39741/250000)⟩⟩]
def state38 : List Endpoint := [⟨279, true, (39741/250000)⟩, ⟨17, true, (54291/500000)⟩, ⟨67, true, (6997/50000)⟩, ⟨678, true, (1659/12500)⟩, ⟨468, true, (94253/500000)⟩, ⟨568, true, (61307/250000)⟩, ⟨378, true, (52849/500000)⟩, ⟨368, true, (3031/31250)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [65, 13, 98, 16, 108, 107, 45], ⟨347, true, (209037/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [66, 14, 99, 17, 104, 59, 5], ⟨478, true, (174583/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [79, 97, 7, 31, 37, 57, 54], ⟨36, true, (88539/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [80, 98, 8, 32, 76, 25, 109], ⟨346, false, (350453/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [81, 99, 9, 33, 81], ⟨156, false, (486693/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [82, 100, 10, 34, 33, 80], ⟨689, false, (148151/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [83, 62, 24, 22, 68, 126, 60], ⟨27, true, (56443/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [83, 100, 103, 25, 49, 14, 111], ⟨367, true, (54339/500000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (54339/500000)⟩, ⟨27, true, (56443/250000)⟩, ⟨689, false, (148151/500000)⟩, ⟨156, false, (486693/1000000)⟩, ⟨346, false, (350453/1000000)⟩, ⟨36, true, (88539/500000)⟩, ⟨478, true, (174583/1000000)⟩, ⟨347, true, (209037/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨367, true, (54339/500000)⟩, ⟨27, true, (56443/250000)⟩, ⟨689, false, (148151/500000)⟩, ⟨156, false, (486693/1000000)⟩, ⟨346, false, (350453/1000000)⟩, ⟨36, true, (88539/500000)⟩, ⟨478, true, (174583/1000000)⟩, ⟨347, true, (209037/1000000)⟩, ⟨279, true, (39741/250000)⟩, ⟨17, true, (54291/500000)⟩, ⟨67, true, (6997/50000)⟩, ⟨678, true, (1659/12500)⟩, ⟨468, true, (94253/500000)⟩, ⟨568, true, (61307/250000)⟩, ⟨368, true, (3031/31250)⟩, ⟨456, true, (156901/1000000)⟩, ⟨179, true, (1623/12500)⟩, ⟨169, true, (11081/50000)⟩, ⟨167, true, (130179/1000000)⟩, ⟨157, true, (98383/1000000)⟩, ⟨178, false, (126291/250000)⟩, ⟨457, true, (53459/500000)⟩, ⟨137, false, (270423/500000)⟩, ⟨134, false, (14049/20000)⟩, ⟨123, true, (1187/6250)⟩, ⟨146, true, (153517/1000000)⟩, ⟨59, true, (147003/1000000)⟩, ⟨47, true, (33523/250000)⟩, ⟨469, true, (295761/1000000)⟩, ⟨235, false, (364641/500000)⟩, ⟨379, true, (107957/1000000)⟩, ⟨234, true, (1187/6250)⟩, ⟨268, true, (140571/1000000)⟩, ⟨356, true, (20201/100000)⟩, ⟨689, true, (138659/1000000)⟩, ⟨136, true, (25533/200000)⟩, ⟨15, true, (22843/200000)⟩, ⟨358, true, (111779/1000000)⟩, ⟨38, true, (2017/20000)⟩, ⟨237, true, (89169/250000)⟩, ⟨56, true, (64937/200000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 24, 25, 27, 28, 30, 31, 32, 33, 34, 38, 44, 45, 46, 47, 50, 54, 55, 56, 59, 60, 68, 69, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [20, 11, 62, 18, 24, 39, 82], ⟨236, true, (33401/200000)⟩⟩, ⟨.polynomial 0, [2, 86, 78], ⟨25, true, (102943/250000)⟩⟩, ⟨.polynomial 118, [7, 42, 35], ⟨35, true, (703773/1000000)⟩⟩, ⟨.polynomial 118, [58, 8, 43], ⟨356, false, (368317/1000000)⟩⟩, ⟨.polynomial 78, [9, 14, 4], ⟨37, true, (13303/31250)⟩⟩, ⟨.polynomial 79, [32, 90, 26], ⟨45, true, (33401/100000)⟩⟩, ⟨.polynomial 80, [91, 16, 71], ⟨56, true, (16297/50000)⟩⟩, ⟨.polynomial 81, [6, 85, 40], ⟨235, true, (92403/200000)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (92403/200000)⟩, ⟨56, true, (16297/50000)⟩, ⟨45, true, (33401/100000)⟩, ⟨37, true, (13303/31250)⟩, ⟨356, false, (368317/1000000)⟩, ⟨35, true, (703773/1000000)⟩, ⟨25, true, (102943/250000)⟩, ⟨236, true, (33401/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 82, [7, 84, 8], ⟨237, true, (368683/1000000)⟩⟩, ⟨.polynomial 83, [89, 87, 24], ⟨245, true, (342901/1000000)⟩⟩, ⟨.polynomial 84, [88, 42, 23], ⟨258, true, (478799/1000000)⟩⟩, ⟨.polynomial 85, [88, 19, 74], ⟨259, true, (86241/250000)⟩⟩, ⟨.polynomial 1, [19, 42, 80], ⟨349, true, (204997/500000)⟩⟩, ⟨.polynomial 87, [48, 13, 31], ⟨137, true, (183261/500000)⟩⟩, ⟨.polynomial 89, [35, 83, 33], ⟨145, true, (298301/1000000)⟩⟩, ⟨.polynomial 90, [40, 27, 77], ⟨148, true, (435023/1000000)⟩⟩]
def state41 : List Endpoint := [⟨148, true, (435023/1000000)⟩, ⟨145, true, (298301/1000000)⟩, ⟨137, true, (183261/500000)⟩, ⟨349, true, (204997/500000)⟩, ⟨259, true, (86241/250000)⟩, ⟨258, true, (478799/1000000)⟩, ⟨245, true, (342901/1000000)⟩, ⟨237, true, (368683/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 2, [85, 84, 32], ⟨149, true, (987/3125)⟩⟩, ⟨.polynomial 91, [23, 85, 77], ⟨489, true, (360583/1000000)⟩⟩, ⟨.polynomial 92, [36, 80, 29], ⟨178, true, (355899/1000000)⟩⟩, ⟨.polynomial 93, [81, 36, 53], ⟨189, true, (453279/1000000)⟩⟩, ⟨.polynomial 3, [108, 56, 107, 17, 77], ⟨13, true, (65389/500000)⟩⟩, ⟨.polynomial 4, [109, 105, 19, 59, 76], ⟨28, true, (121907/1000000)⟩⟩, ⟨.polynomial 5, [109, 106, 0, 58, 79], ⟨18, true, (134891/1000000)⟩⟩, ⟨.polynomial 119, [21, 106, 110, 49, 79], ⟨15, true, (116869/1000000)⟩⟩]
def state42 : List Endpoint := [⟨15, true, (116869/1000000)⟩, ⟨18, true, (134891/1000000)⟩, ⟨28, true, (121907/1000000)⟩, ⟨13, true, (65389/500000)⟩, ⟨189, true, (453279/1000000)⟩, ⟨178, true, (355899/1000000)⟩, ⟨489, true, (360583/1000000)⟩, ⟨149, true, (987/3125)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 8, [112, 61, 21, 106, 53], ⟨38, true, (104001/1000000)⟩⟩, ⟨.polynomial 95, [49, 62, 107, 97, 54], ⟨138, true, (11761/100000)⟩⟩, ⟨.polynomial 96, [101, 0, 99, 98, 49], ⟨358, true, (113633/1000000)⟩⟩, ⟨.polynomial 97, [100, 98, 14, 41, 31], ⟨389, true, (2763/20000)⟩⟩, ⟨.polynomial 98, [59, 12, 109, 101, 51], ⟨248, true, (184871/1000000)⟩⟩, ⟨.polynomial 99, [26, 106, 114, 21, 86], ⟨357, true, (186383/1000000)⟩⟩, ⟨.polynomial 100, [24, 107, 115, 20, 87], ⟨457, true, (108223/1000000)⟩⟩, ⟨.polynomial 101, [116, 20, 115, 108, 88], ⟨578, true, (11719/62500)⟩⟩]
def state43 : List Endpoint := [⟨578, true, (11719/62500)⟩, ⟨457, true, (108223/1000000)⟩, ⟨357, true, (186383/1000000)⟩, ⟨248, true, (184871/1000000)⟩, ⟨389, true, (2763/20000)⟩, ⟨358, true, (113633/1000000)⟩, ⟨138, true, (11761/100000)⟩, ⟨38, true, (104001/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 102, [8, 2, 117, 104, 87], ⟨157, true, (49607/500000)⟩⟩, ⟨.polynomial 120, [38, 98, 26, 33, 29], ⟨67, true, (70443/500000)⟩⟩, ⟨.polynomial 114, [29, 111, 119, 25, 77], ⟨357, true, (93351/500000)⟩⟩, ⟨.polynomial 121, [59, 120, 21, 33, 26, 11, 90], ⟨127, true, (3041/12500)⟩⟩, ⟨.polynomial 122, [60, 120, 10, 34, 118, 12, 91], ⟨128, true, (219637/1000000)⟩⟩, ⟨.polynomial 23, [99, 34, 51, 13, 11, 30, 90], ⟨136, true, (131621/1000000)⟩⟩, ⟨.polynomial 115, [52, 64, 10, 31, 109, 122, 93], ⟨689, true, (71159/500000)⟩⟩, ⟨.polynomial 104, [23, 110, 21, 1, 22, 53, 83], ⟨346, true, (87863/500000)⟩⟩]
def state44 : List Endpoint := [⟨346, true, (87863/500000)⟩, ⟨689, true, (71159/500000)⟩, ⟨136, true, (131621/1000000)⟩, ⟨128, true, (219637/1000000)⟩, ⟨127, true, (3041/12500)⟩, ⟨357, true, (93351/500000)⟩, ⟨67, true, (70443/500000)⟩, ⟨157, true, (49607/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 37, [118, 20, 104, 3, 28, 102, 86], ⟨269, true, (41069/250000)⟩⟩, ⟨.polynomial 106, [106, 15, 41, 108, 6, 103, 61], ⟨356, true, (102663/500000)⟩⟩, ⟨.polynomial 123, [27, 53, 26, 107, 112, 60, 88], ⟨467, true, (3491/31250)⟩⟩, ⟨.polynomial 44, [40, 105, 19, 57, 22, 56, 93], ⟨68, true, (125111/1000000)⟩⟩, ⟨.polynomial 107, [68, 55, 8, 58, 35, 106, 66], ⟨268, true, (153629/1000000)⟩⟩, ⟨.polynomial 108, [118, 4, 16, 116, 127, 73, 47], ⟨234, true, (12651/62500)⟩⟩, ⟨.polynomial 46, [118, 106, 20, 109, 19, 62, 92], ⟨379, true, (13673/125000)⟩⟩, ⟨.polynomial 116, [106, 45, 102], ⟨235, false, (716561/1000000)⟩⟩]
def state45 : List Endpoint := [⟨235, false, (716561/1000000)⟩, ⟨379, true, (13673/125000)⟩, ⟨234, true, (12651/62500)⟩, ⟨268, true, (153629/1000000)⟩, ⟨68, true, (125111/1000000)⟩, ⟨467, true, (3491/31250)⟩, ⟨356, true, (102663/500000)⟩, ⟨269, true, (41069/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨235, false, (716561/1000000)⟩, ⟨379, true, (13673/125000)⟩, ⟨234, true, (12651/62500)⟩, ⟨268, true, (153629/1000000)⟩, ⟨68, true, (125111/1000000)⟩, ⟨467, true, (3491/31250)⟩, ⟨356, true, (102663/500000)⟩, ⟨269, true, (41069/250000)⟩, ⟨346, true, (87863/500000)⟩, ⟨689, true, (71159/500000)⟩, ⟨136, true, (131621/1000000)⟩, ⟨128, true, (219637/1000000)⟩, ⟨127, true, (3041/12500)⟩, ⟨67, true, (70443/500000)⟩, ⟨157, true, (49607/500000)⟩, ⟨578, true, (11719/62500)⟩, ⟨457, true, (108223/1000000)⟩, ⟨389, true, (2763/20000)⟩, ⟨358, true, (113633/1000000)⟩, ⟨38, true, (104001/1000000)⟩, ⟨15, true, (116869/1000000)⟩, ⟨18, true, (134891/1000000)⟩, ⟨28, true, (121907/1000000)⟩, ⟨13, true, (65389/500000)⟩, ⟨178, true, (355899/1000000)⟩, ⟨489, true, (360583/1000000)⟩, ⟨148, true, (435023/1000000)⟩, ⟨259, true, (86241/250000)⟩, ⟨245, true, (342901/1000000)⟩, ⟨237, true, (368683/1000000)⟩, ⟨56, true, (16297/50000)⟩, ⟨25, true, (102943/250000)⟩, ⟨236, true, (33401/200000)⟩, ⟨367, true, (54339/500000)⟩, ⟨27, true, (56443/250000)⟩, ⟨156, false, (486693/1000000)⟩, ⟨36, true, (88539/500000)⟩, ⟨478, true, (174583/1000000)⟩, ⟨279, true, (39741/250000)⟩, ⟨17, true, (54291/500000)⟩, ⟨678, true, (1659/12500)⟩, ⟨468, true, (94253/500000)⟩, ⟨568, true, (61307/250000)⟩, ⟨169, true, (11081/50000)⟩, ⟨167, true, (130179/1000000)⟩, ⟨47, true, (33523/250000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 23, 24, 25, 26, 27, 29, 30, 32, 36, 38, 39, 41, 46, 47, 48, 49, 51, 53, 54, 56, 57, 59, 60, 61, 65, 66, 75, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135, 136] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 117, [36, 30, 6], ⟨35, true, (88543/125000)⟩⟩, ⟨.polynomial 49, [37, 14, 34], ⟨37, true, (213321/500000)⟩⟩, ⟨.polynomial 51, [47, 91, 18], ⟨45, true, (67063/200000)⟩⟩, ⟨.polynomial 53, [92, 16, 73], ⟨56, true, (163443/500000)⟩⟩, ⟨.polynomial 124, [0, 8, 46], ⟨58, true, (27889/40000)⟩⟩, ⟨.polynomial 54, [18, 9, 45], ⟨78, true, (398717/1000000)⟩⟩, ⟨.polynomial 55, [38, 89, 12], ⟨235, true, (465331/1000000)⟩⟩, ⟨.polynomial 57, [92, 88, 12], ⟨247, true, (18607/62500)⟩⟩]
def state46 : List Endpoint := [⟨247, true, (18607/62500)⟩, ⟨235, true, (465331/1000000)⟩, ⟨78, true, (398717/1000000)⟩, ⟨58, true, (27889/40000)⟩, ⟨56, true, (163443/500000)⟩, ⟨45, true, (67063/200000)⟩, ⟨37, true, (213321/500000)⟩, ⟨35, true, (88543/125000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 58, [91, 11, 50], ⟨258, true, (491857/1000000)⟩⟩, ⟨.polynomial 60, [12, 16, 18], ⟨289, true, (460223/1000000)⟩⟩, ⟨.polynomial 110, [26, 84, 24], ⟨145, true, (300437/1000000)⟩⟩, ⟨.polynomial 64, [16, 84, 77], ⟨469, true, (18607/62500)⟩⟩, ⟨.polynomial 66, [26, 82, 56], ⟨156, true, (322393/1000000)⟩⟩, ⟨.polynomial 68, [28, 81, 78], ⟨589, true, (5836/15625)⟩⟩, ⟨.polynomial 70, [81, 57, 23], ⟨189, true, (228469/500000)⟩⟩, ⟨.polynomial 71, [7, 78], ⟨47, true, (134977/1000000)⟩⟩]
def state47 : List Endpoint := [⟨47, true, (134977/1000000)⟩, ⟨189, true, (228469/500000)⟩, ⟨589, true, (5836/15625)⟩, ⟨156, true, (322393/1000000)⟩, ⟨469, true, (18607/62500)⟩, ⟨145, true, (300437/1000000)⟩, ⟨289, true, (460223/1000000)⟩, ⟨258, true, (491857/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 112, [43, 78], ⟨59, true, (37203/250000)⟩⟩, ⟨.polynomial 72, [5, 70], ⟨146, true, (154529/1000000)⟩⟩, ⟨.polynomial 74, [20], ⟨123, true, (12651/62500)⟩⟩, ⟨.polynomial 75, [8], ⟨134, false, (699563/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [82, 102, 109, 54, 84, 20], ⟨237, false, (264363/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [83, 103, 110, 55, 20, 14], ⟨357, true, (46911/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [84, 104, 111, 56, 45, 3, 77], ⟨137, false, (538597/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [85, 105, 112, 57, 20, 51], ⟨457, true, (108431/1000000)⟩⟩]
def state48 : List Endpoint := [⟨457, true, (108431/1000000)⟩, ⟨137, false, (538597/1000000)⟩, ⟨357, true, (46911/250000)⟩, ⟨237, false, (264363/500000)⟩, ⟨134, false, (699563/1000000)⟩, ⟨123, true, (12651/62500)⟩, ⟨146, true, (154529/1000000)⟩, ⟨59, true, (37203/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [86, 106, 113, 58, 19, 15], ⟨578, true, (190107/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [87, 107, 114, 59, 46, 36, 76], ⟨178, false, (252233/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [86, 4, 115, 24, 46, 103], ⟨157, true, (99383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [73, 60, 40, 63, 22, 45, 2], ⟨568, true, (123511/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [87, 69, 32, 118, 67, 102, 52], ⟨167, true, (131259/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [87, 1, 33, 25, 117, 100, 14], ⟨169, true, (114509/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [88, 5, 24, 119, 118, 101, 15], ⟨179, true, (131697/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [10, 64, 112, 63, 59, 111, 7], ⟨456, true, (32081/200000)⟩⟩]
def state49 : List Endpoint := [⟨456, true, (32081/200000)⟩, ⟨179, true, (131697/1000000)⟩, ⟨169, true, (114509/500000)⟩, ⟨167, true, (131259/1000000)⟩, ⟨568, true, (123511/500000)⟩, ⟨157, true, (99383/1000000)⟩, ⟨178, false, (252233/500000)⟩, ⟨578, true, (190107/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [89, 20, 39, 117, 119, 110, 49], ⟨368, true, (3913/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [90, 106, 71, 25, 120, 111, 50], ⟨378, true, (3389/31250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [11, 5, 67, 44, 52, 106, 9], ⟨568, true, (249427/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [89, 5, 111, 45, 113, 61, 60], ⟨468, true, (96479/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [90, 6, 112, 46, 2, 60, 101], ⟨678, true, (134737/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [89, 102, 110, 74, 121, 27], ⟨279, true, (161873/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [73, 9, 108, 11, 118, 117, 46], ⟨347, true, (105759/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [74, 10, 109, 12, 114, 65, 3], ⟨478, true, (178767/1000000)⟩⟩]
def state50 : List Endpoint := [⟨478, true, (178767/1000000)⟩, ⟨347, true, (105759/500000)⟩, ⟨279, true, (161873/1000000)⟩, ⟨678, true, (134737/1000000)⟩, ⟨468, true, (96479/500000)⟩, ⟨568, true, (249427/1000000)⟩, ⟨378, true, (3389/31250)⟩, ⟨368, true, (3913/40000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨478, true, (178767/1000000)⟩, ⟨347, true, (105759/500000)⟩, ⟨279, true, (161873/1000000)⟩, ⟨678, true, (134737/1000000)⟩, ⟨468, true, (96479/500000)⟩, ⟨568, true, (249427/1000000)⟩, ⟨368, true, (3913/40000)⟩, ⟨456, true, (32081/200000)⟩, ⟨179, true, (131697/1000000)⟩, ⟨169, true, (114509/500000)⟩, ⟨167, true, (131259/1000000)⟩, ⟨157, true, (99383/1000000)⟩, ⟨178, false, (252233/500000)⟩, ⟨578, true, (190107/1000000)⟩, ⟨457, true, (108431/1000000)⟩, ⟨137, false, (538597/1000000)⟩, ⟨134, false, (699563/1000000)⟩, ⟨123, true, (12651/62500)⟩, ⟨146, true, (154529/1000000)⟩, ⟨59, true, (37203/250000)⟩, ⟨47, true, (134977/1000000)⟩, ⟨589, true, (5836/15625)⟩, ⟨156, true, (322393/1000000)⟩, ⟨469, true, (18607/62500)⟩, ⟨56, true, (163443/500000)⟩, ⟨35, true, (88543/125000)⟩, ⟨235, false, (716561/1000000)⟩, ⟨379, true, (13673/125000)⟩, ⟨234, true, (12651/62500)⟩, ⟨268, true, (153629/1000000)⟩, ⟨68, true, (125111/1000000)⟩, ⟨356, true, (102663/500000)⟩, ⟨269, true, (41069/250000)⟩, ⟨689, true, (71159/500000)⟩, ⟨136, true, (131621/1000000)⟩, ⟨127, true, (3041/12500)⟩, ⟨67, true, (70443/500000)⟩, ⟨358, true, (113633/1000000)⟩, ⟨38, true, (104001/1000000)⟩, ⟨15, true, (116869/1000000)⟩, ⟨28, true, (121907/1000000)⟩, ⟨13, true, (65389/500000)⟩, ⟨178, true, (355899/1000000)⟩, ⟨237, true, (368683/1000000)⟩, ⟨25, true, (102943/250000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 27, 28, 36, 39, 40, 41, 42, 43, 44, 46, 47, 49, 50, 52, 53, 58, 59, 60, 62, 63, 64, 69, 71, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [50, 65, 5, 22, 25, 41, 38], ⟨36, true, (180229/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [51, 66, 6, 23, 47, 17, 77], ⟨346, false, (345447/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [52, 67, 7, 24, 52], ⟨156, false, (241247/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [53, 68, 8, 25, 24, 51], ⟨689, false, (73203/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [54, 46, 17, 15, 48, 93, 44], ⟨27, true, (234011/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [54, 68, 71, 18, 36, 11, 79], ⟨367, true, (109253/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [18, 9, 71, 16, 23, 49, 91], ⟨236, true, (86523/500000)⟩⟩, ⟨.polynomial 0, [2, 94, 87], ⟨25, true, (420011/1000000)⟩⟩]
def state51 : List Endpoint := [⟨25, true, (420011/1000000)⟩, ⟨236, true, (86523/500000)⟩, ⟨367, true, (109253/1000000)⟩, ⟨27, true, (234011/1000000)⟩, ⟨689, false, (73203/250000)⟩, ⟨156, false, (241247/500000)⟩, ⟨346, false, (345447/1000000)⟩, ⟨36, true, (180229/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 118, [7, 32, 39], ⟨35, true, (712441/1000000)⟩⟩, ⟨.polynomial 118, [67, 8, 33], ⟨356, false, (72593/200000)⟩⟩, ⟨.polynomial 78, [9, 46, 4], ⟨37, true, (13449/31250)⟩⟩, ⟨.polynomial 79, [31, 98, 25], ⟨45, true, (42051/125000)⟩⟩, ⟨.polynomial 125, [36, 42, 17], ⟨58, true, (43839/62500)⟩⟩, ⟨.polynomial 81, [6, 94, 44], ⟨235, true, (117843/250000)⟩⟩, ⟨.polynomial 82, [7, 93, 8], ⟨237, true, (375299/1000000)⟩⟩, ⟨.polynomial 126, [8, 47, 89], ⟨239, true, (215161/500000)⟩⟩]
def state52 : List Endpoint := [⟨239, true, (215161/500000)⟩, ⟨237, true, (375299/1000000)⟩, ⟨235, true, (117843/250000)⟩, ⟨58, true, (43839/62500)⟩, ⟨45, true, (42051/125000)⟩, ⟨37, true, (13449/31250)⟩, ⟨356, false, (72593/200000)⟩, ⟨35, true, (712441/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 83, [99, 97, 23], ⟨245, true, (69281/200000)⟩⟩, ⟨.polynomial 127, [97, 52, 28], ⟨125, true, (435663/1000000)⟩⟩, ⟨.polynomial 84, [99, 47, 23], ⟨258, true, (62007/125000)⟩⟩, ⟨.polynomial 85, [99, 21, 85], ⟨259, true, (347873/1000000)⟩⟩, ⟨.polynomial 1, [21, 47, 91], ⟨349, true, (206951/500000)⟩⟩, ⟨.polynomial 87, [55, 15, 31], ⟨137, true, (372133/1000000)⟩⟩, ⟨.polynomial 89, [36, 94, 33], ⟨145, true, (150407/500000)⟩⟩, ⟨.polynomial 90, [41, 27, 88], ⟨148, true, (440487/1000000)⟩⟩]
def state53 : List Endpoint := [⟨148, true, (440487/1000000)⟩, ⟨145, true, (150407/500000)⟩, ⟨137, true, (372133/1000000)⟩, ⟨349, true, (206951/500000)⟩, ⟨259, true, (347873/1000000)⟩, ⟨258, true, (62007/125000)⟩, ⟨125, true, (435663/1000000)⟩, ⟨245, true, (69281/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 2, [96, 95, 32], ⟨149, true, (317697/1000000)⟩⟩, ⟨.polynomial 91, [25, 96, 88], ⟨489, true, (364767/1000000)⟩⟩, ⟨.polynomial 93, [91, 35, 59], ⟨189, true, (29021/62500)⟩⟩, ⟨.polynomial 3, [117, 66, 116, 18, 87], ⟨13, true, (33147/250000)⟩⟩, ⟨.polynomial 4, [118, 15, 20, 66, 86], ⟨28, true, (15647/125000)⟩⟩, ⟨.polynomial 5, [118, 16, 0, 68, 89], ⟨18, true, (137291/1000000)⟩⟩, ⟨.polynomial 119, [22, 116, 119, 49, 89], ⟨15, true, (118971/1000000)⟩⟩, ⟨.polynomial 8, [121, 68, 22, 116, 57], ⟨38, true, (107213/1000000)⟩⟩]
def state54 : List Endpoint := [⟨38, true, (107213/1000000)⟩, ⟨15, true, (118971/1000000)⟩, ⟨18, true, (137291/1000000)⟩, ⟨28, true, (15647/125000)⟩, ⟨13, true, (33147/250000)⟩, ⟨189, true, (29021/62500)⟩, ⟨489, true, (364767/1000000)⟩, ⟨149, true, (317697/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 95, [49, 69, 117, 107, 58], ⟨138, true, (122171/1000000)⟩⟩, ⟨.polynomial 96, [111, 0, 109, 108, 49], ⟨358, true, (114949/1000000)⟩⟩, ⟨.polynomial 97, [110, 108, 13, 40, 32], ⟨389, true, (142247/1000000)⟩⟩, ⟨.polynomial 98, [63, 11, 119, 111, 51], ⟨248, true, (97493/500000)⟩⟩, ⟨.polynomial 99, [27, 116, 123, 22, 96], ⟨357, true, (37853/200000)⟩⟩, ⟨.polynomial 100, [25, 117, 124, 20, 97], ⟨457, true, (54583/500000)⟩⟩, ⟨.polynomial 101, [125, 19, 25, 118, 98], ⟨578, true, (3829/20000)⟩⟩, ⟨.polynomial 102, [8, 2, 126, 114, 97], ⟨157, true, (50029/500000)⟩⟩]
def state55 : List Endpoint := [⟨157, true, (50029/500000)⟩, ⟨578, true, (3829/20000)⟩, ⟨457, true, (54583/500000)⟩, ⟨357, true, (37853/200000)⟩, ⟨248, true, (97493/500000)⟩, ⟨389, true, (142247/1000000)⟩, ⟨358, true, (114949/1000000)⟩, ⟨138, true, (122171/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨157, true, (50029/500000)⟩, ⟨578, true, (3829/20000)⟩, ⟨457, true, (54583/500000)⟩, ⟨248, true, (97493/500000)⟩, ⟨389, true, (142247/1000000)⟩, ⟨358, true, (114949/1000000)⟩, ⟨138, true, (122171/1000000)⟩, ⟨38, true, (107213/1000000)⟩, ⟨15, true, (118971/1000000)⟩, ⟨18, true, (137291/1000000)⟩, ⟨28, true, (15647/125000)⟩, ⟨13, true, (33147/250000)⟩, ⟨189, true, (29021/62500)⟩, ⟨489, true, (364767/1000000)⟩, ⟨149, true, (317697/1000000)⟩, ⟨148, true, (440487/1000000)⟩, ⟨145, true, (150407/500000)⟩, ⟨137, true, (372133/1000000)⟩, ⟨259, true, (347873/1000000)⟩, ⟨125, true, (435663/1000000)⟩, ⟨245, true, (69281/200000)⟩, ⟨239, true, (215161/500000)⟩, ⟨237, true, (375299/1000000)⟩, ⟨58, true, (43839/62500)⟩, ⟨37, true, (13449/31250)⟩, ⟨356, false, (72593/200000)⟩, ⟨35, true, (712441/1000000)⟩, ⟨25, true, (420011/1000000)⟩, ⟨236, true, (86523/500000)⟩, ⟨367, true, (109253/1000000)⟩, ⟨27, true, (234011/1000000)⟩, ⟨689, false, (73203/250000)⟩, ⟨156, false, (241247/500000)⟩, ⟨36, true, (180229/1000000)⟩, ⟨478, true, (178767/1000000)⟩, ⟨678, true, (134737/1000000)⟩, ⟨568, true, (249427/1000000)⟩, ⟨368, true, (3913/40000)⟩, ⟨179, true, (131697/1000000)⟩, ⟨169, true, (114509/500000)⟩, ⟨178, false, (252233/500000)⟩, ⟨137, false, (538597/1000000)⟩, ⟨123, true, (12651/62500)⟩, ⟨59, true, (37203/250000)⟩, ⟨47, true, (134977/1000000)⟩, ⟨469, true, (18607/62500)⟩, ⟨56, true, (163443/500000)⟩, ⟨235, false, (716561/1000000)⟩, ⟨379, true, (13673/125000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 43, 45, 46, 48, 49, 52, 55, 57, 59, 60, 63, 64, 66, 67, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 103, [93, 14, 90, 88, 59], ⟨14, true, (163609/1000000)⟩⟩, ⟨.polynomial 120, [34, 73, 47, 30, 26], ⟨67, true, (144571/1000000)⟩⟩, ⟨.polynomial 114, [26, 86, 93, 24, 53], ⟨357, true, (37871/200000)⟩⟩, ⟨.polynomial 121, [45, 94, 20, 30, 25, 11, 65], ⟨127, true, (25259/100000)⟩⟩, ⟨.polynomial 122, [46, 27, 10, 31, 93, 12, 66], ⟨128, true, (234871/1000000)⟩⟩, ⟨.polynomial 128, [27, 48, 53, 32, 26, 96, 67], ⟨279, true, (81493/500000)⟩⟩, ⟨.polynomial 23, [75, 32, 43, 14, 12, 52, 67], ⟨136, true, (134721/1000000)⟩⟩, ⟨.polynomial 115, [44, 50, 11, 53, 85, 30, 69], ⟨689, true, (29029/200000)⟩⟩]
def state56 : List Endpoint := [⟨689, true, (29029/200000)⟩, ⟨136, true, (134721/1000000)⟩, ⟨279, true, (81493/500000)⟩, ⟨128, true, (234871/1000000)⟩, ⟨127, true, (25259/100000)⟩, ⟨357, true, (37871/200000)⟩, ⟨67, true, (144571/1000000)⟩, ⟨14, true, (163609/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 129, [1, 92, 37, 27, 25, 93, 55], ⟨167, true, (132207/1000000)⟩⟩, ⟨.polynomial 104, [24, 87, 22, 2, 23, 46, 61], ⟨346, true, (179631/1000000)⟩⟩, ⟨.polynomial 37, [95, 22, 81, 5, 28, 79, 64], ⟨269, true, (171003/1000000)⟩⟩, ⟨.polynomial 106, [83, 17, 40, 85, 8, 80, 51], ⟨356, true, (207731/1000000)⟩⟩, ⟨.polynomial 123, [28, 47, 27, 84, 89, 3, 66], ⟨467, true, (113697/1000000)⟩⟩, ⟨.polynomial 44, [39, 82, 21, 50, 24, 49, 71], ⟨68, true, (25507/200000)⟩⟩, ⟨.polynomial 107, [56, 49, 10, 51, 36, 83, 55], ⟨268, true, (161317/1000000)⟩⟩, ⟨.polynomial 108, [95, 4, 18, 93, 104, 60, 46], ⟨234, true, (105399/500000)⟩⟩]
def state57 : List Endpoint := [⟨234, true, (105399/500000)⟩, ⟨268, true, (161317/1000000)⟩, ⟨68, true, (25507/200000)⟩, ⟨467, true, (113697/1000000)⟩, ⟨356, true, (207731/1000000)⟩, ⟨269, true, (171003/1000000)⟩, ⟨346, true, (179631/1000000)⟩, ⟨167, true, (132207/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 46, [95, 83, 22, 86, 21, 54, 70], ⟨379, true, (22073/200000)⟩⟩, ⟨.polynomial 116, [83, 44, 79], ⟨235, false, (354161/500000)⟩⟩, ⟨.polynomial 117, [51, 64, 6], ⟨35, true, (357423/500000)⟩⟩, ⟨.polynomial 49, [52, 17, 48], ⟨37, true, (434053/1000000)⟩⟩, ⟨.polynomial 51, [64, 111, 22], ⟨45, true, (337143/1000000)⟩⟩, ⟨.polynomial 53, [112, 19, 93], ⟨56, true, (330571/1000000)⟩⟩, ⟨.polynomial 124, [0, 8, 58], ⟨58, true, (707533/1000000)⟩⟩, ⟨.polynomial 54, [21, 9, 58], ⟨78, true, (406843/1000000)⟩⟩]
def state58 : List Endpoint := [⟨78, true, (406843/1000000)⟩, ⟨58, true, (707533/1000000)⟩, ⟨56, true, (330571/1000000)⟩, ⟨45, true, (337143/1000000)⟩, ⟨37, true, (434053/1000000)⟩, ⟨35, true, (357423/500000)⟩, ⟨235, false, (354161/500000)⟩, ⟨379, true, (22073/200000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 55, [52, 109, 12], ⟨235, true, (473777/1000000)⟩⟩, ⟨.polynomial 57, [112, 108, 12], ⟨247, true, (299697/1000000)⟩⟩, ⟨.polynomial 58, [111, 11, 62], ⟨258, true, (7871/15625)⟩⟩, ⟨.polynomial 109, [111, 21, 97], ⟨259, true, (174493/500000)⟩⟩, ⟨.polynomial 60, [13, 17, 20], ⟨289, true, (95493/200000)⟩⟩, ⟨.polynomial 110, [31, 105, 29], ⟨145, true, (18889/62500)⟩⟩, ⟨.polynomial 64, [17, 105, 98], ⟨469, true, (299697/1000000)⟩⟩, ⟨.polynomial 66, [31, 103, 22], ⟨156, true, (65053/200000)⟩⟩]
def state59 : List Endpoint := [⟨156, true, (65053/200000)⟩, ⟨469, true, (299697/1000000)⟩, ⟨145, true, (18889/62500)⟩, ⟨289, true, (95493/200000)⟩, ⟨259, true, (174493/500000)⟩, ⟨258, true, (7871/15625)⟩, ⟨247, true, (299697/1000000)⟩, ⟨235, true, (473777/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 68, [33, 102, 99], ⟨589, true, (7549/20000)⟩⟩, ⟨.polynomial 69, [24, 102, 68], ⟨178, true, (44993/125000)⟩⟩, ⟨.polynomial 70, [103, 73, 26], ⟨189, true, (467163/1000000)⟩⟩, ⟨.polynomial 71, [9, 100], ⟨47, true, (135877/1000000)⟩⟩, ⟨.polynomial 112, [8, 100], ⟨59, true, (150547/1000000)⟩⟩, ⟨.polynomial 72, [6, 93], ⟨146, true, (3889/25000)⟩⟩, ⟨.polynomial 74, [22], ⟨123, true, (105399/500000)⟩⟩, ⟨.polynomial 75, [9], ⟨134, false, (43611/62500)⟩⟩]
def state60 : List Endpoint := [⟨134, false, (43611/62500)⟩, ⟨123, true, (105399/500000)⟩, ⟨146, true, (3889/25000)⟩, ⟨59, true, (150547/1000000)⟩, ⟨47, true, (135877/1000000)⟩, ⟨189, true, (467163/1000000)⟩, ⟨178, true, (44993/125000)⟩, ⟨589, true, (7549/20000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨134, false, (43611/62500)⟩, ⟨123, true, (105399/500000)⟩, ⟨146, true, (3889/25000)⟩, ⟨59, true, (150547/1000000)⟩, ⟨47, true, (135877/1000000)⟩, ⟨189, true, (467163/1000000)⟩, ⟨178, true, (44993/125000)⟩, ⟨589, true, (7549/20000)⟩, ⟨156, true, (65053/200000)⟩, ⟨469, true, (299697/1000000)⟩, ⟨289, true, (95493/200000)⟩, ⟨258, true, (7871/15625)⟩, ⟨247, true, (299697/1000000)⟩, ⟨235, true, (473777/1000000)⟩, ⟨78, true, (406843/1000000)⟩, ⟨58, true, (707533/1000000)⟩, ⟨56, true, (330571/1000000)⟩, ⟨45, true, (337143/1000000)⟩, ⟨37, true, (434053/1000000)⟩, ⟨35, true, (357423/500000)⟩, ⟨235, false, (354161/500000)⟩, ⟨379, true, (22073/200000)⟩, ⟨234, true, (105399/500000)⟩, ⟨268, true, (161317/1000000)⟩, ⟨68, true, (25507/200000)⟩, ⟨356, true, (207731/1000000)⟩, ⟨269, true, (171003/1000000)⟩, ⟨346, true, (179631/1000000)⟩, ⟨167, true, (132207/1000000)⟩, ⟨689, true, (29029/200000)⟩, ⟨136, true, (134721/1000000)⟩, ⟨279, true, (81493/500000)⟩, ⟨128, true, (234871/1000000)⟩, ⟨127, true, (25259/100000)⟩, ⟨67, true, (144571/1000000)⟩, ⟨14, true, (163609/1000000)⟩, ⟨389, true, (142247/1000000)⟩, ⟨358, true, (114949/1000000)⟩, ⟨38, true, (107213/1000000)⟩, ⟨15, true, (118971/1000000)⟩, ⟨18, true, (137291/1000000)⟩, ⟨28, true, (15647/125000)⟩, ⟨13, true, (33147/250000)⟩, ⟨489, true, (364767/1000000)⟩, ⟨148, true, (440487/1000000)⟩, ⟨245, true, (69281/200000)⟩, ⟨237, true, (375299/1000000)⟩, ⟨25, true, (420011/1000000)⟩, ⟨236, true, (86523/500000)⟩, ⟨367, true, (109253/1000000)⟩, ⟨27, true, (234011/1000000)⟩, ⟨156, false, (241247/500000)⟩, ⟨36, true, (180229/1000000)⟩, ⟨478, true, (178767/1000000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 44, 45, 47, 48, 49, 50, 51, 53, 55, 60, 62, 67, 68, 69, 70, 72, 73, 74, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [69, 89, 96, 50, 71, 20], ⟨237, false, (523121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [70, 90, 97, 51, 20, 14], ⟨357, true, (95017/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [71, 91, 98, 52, 44, 3, 65], ⟨137, false, (67121/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [72, 92, 99, 53, 20, 48], ⟨457, true, (27321/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [73, 93, 100, 54, 19, 15], ⟨578, true, (24207/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [74, 94, 101, 55, 45, 37, 64], ⟨178, false, (501647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [73, 4, 102, 24, 45, 90], ⟨157, true, (100163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [61, 56, 41, 59, 22, 44, 2], ⟨568, true, (251737/1000000)⟩⟩]
def state61 : List Endpoint := [⟨568, true, (251737/1000000)⟩, ⟨157, true, (100163/1000000)⟩, ⟨178, false, (501647/1000000)⟩, ⟨578, true, (24207/125000)⟩, ⟨457, true, (27321/250000)⟩, ⟨137, false, (67121/125000)⟩, ⟨357, true, (95017/500000)⟩, ⟨237, false, (523121/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [74, 0, 32, 24, 103, 86, 13], ⟨169, true, (14651/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 4, 23, 105, 104, 87, 14], ⟨179, true, (26557/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [9, 59, 98, 58, 55, 97, 6], ⟨456, true, (81237/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [76, 20, 37, 103, 105, 96, 47], ⟨368, true, (98263/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [77, 92, 43, 24, 106, 97, 48], ⟨378, true, (109963/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,8, true⟩, [10, 41, 62, 43, 50, 92, 8], ⟨568, true, (252511/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [76, 5, 97, 44, 99, 58, 57], ⟨468, true, (195793/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [77, 6, 98, 45, 2, 21, 87], ⟨678, true, (8497/62500)⟩⟩]
def state62 : List Endpoint := [⟨678, true, (8497/62500)⟩, ⟨468, true, (195793/1000000)⟩, ⟨568, true, (252511/1000000)⟩, ⟨378, true, (109963/1000000)⟩, ⟨368, true, (98263/1000000)⟩, ⟨456, true, (81237/500000)⟩, ⟨179, true, (26557/200000)⟩, ⟨169, true, (14651/62500)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [76, 88, 96, 69, 51, 56, 111], ⟨17, true, (54557/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [77, 89, 97, 70, 108, 27], ⟨279, true, (164291/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [69, 46, 95, 11, 105, 104, 45], ⟨347, true, (213113/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [70, 47, 96, 12, 101, 63, 4], ⟨478, true, (45329/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [79, 94, 6, 28, 39, 62, 58], ⟨36, true, (183483/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [80, 95, 7, 29, 76, 21, 106], ⟨346, false, (170903/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [81, 96, 8, 30, 81], ⟨156, false, (47941/100000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [82, 97, 9, 31, 30, 80], ⟨689, false, (145009/500000)⟩⟩]
def state63 : List Endpoint := [⟨689, false, (145009/500000)⟩, ⟨156, false, (47941/100000)⟩, ⟨346, false, (170903/500000)⟩, ⟨36, true, (183483/1000000)⟩, ⟨478, true, (45329/250000)⟩, ⟨347, true, (213113/1000000)⟩, ⟨279, true, (164291/1000000)⟩, ⟨17, true, (54557/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [83, 30, 19, 17, 71, 122, 65], ⟨27, true, (119797/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [83, 97, 100, 20, 50, 13, 108], ⟨367, true, (6853/62500)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [20, 10, 100, 54, 27, 72, 120], ⟨236, true, (177259/1000000)⟩⟩, ⟨.polynomial 0, [2, 123, 116], ⟨25, true, (212797/500000)⟩⟩, ⟨.polynomial 118, [7, 44, 53], ⟨35, true, (144357/200000)⟩⟩, ⟨.polynomial 118, [96, 8, 45], ⟨356, false, (178013/500000)⟩⟩, ⟨.polynomial 78, [9, 64, 4], ⟨37, true, (218851/500000)⟩⟩, ⟨.polynomial 79, [35, 127, 27], ⟨45, true, (338161/1000000)⟩⟩]
def state64 : List Endpoint := [⟨45, true, (338161/1000000)⟩, ⟨37, true, (218851/500000)⟩, ⟨356, false, (178013/500000)⟩, ⟨35, true, (144357/200000)⟩, ⟨25, true, (212797/500000)⟩, ⟨236, true, (177259/1000000)⟩, ⟨367, true, (6853/62500)⟩, ⟨27, true, (119797/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨45, true, (338161/1000000)⟩, ⟨37, true, (218851/500000)⟩, ⟨356, false, (178013/500000)⟩, ⟨35, true, (144357/200000)⟩, ⟨25, true, (212797/500000)⟩, ⟨236, true, (177259/1000000)⟩, ⟨367, true, (6853/62500)⟩, ⟨27, true, (119797/500000)⟩, ⟨689, false, (145009/500000)⟩, ⟨156, false, (47941/100000)⟩, ⟨346, false, (170903/500000)⟩, ⟨36, true, (183483/1000000)⟩, ⟨478, true, (45329/250000)⟩, ⟨347, true, (213113/1000000)⟩, ⟨279, true, (164291/1000000)⟩, ⟨17, true, (54557/500000)⟩, ⟨678, true, (8497/62500)⟩, ⟨468, true, (195793/1000000)⟩, ⟨568, true, (252511/1000000)⟩, ⟨378, true, (109963/1000000)⟩, ⟨368, true, (98263/1000000)⟩, ⟨456, true, (81237/500000)⟩, ⟨179, true, (26557/200000)⟩, ⟨169, true, (14651/62500)⟩, ⟨157, true, (100163/1000000)⟩, ⟨178, false, (501647/1000000)⟩, ⟨457, true, (27321/250000)⟩, ⟨137, false, (67121/125000)⟩, ⟨134, false, (43611/62500)⟩, ⟨123, true, (105399/500000)⟩, ⟨146, true, (3889/25000)⟩, ⟨59, true, (150547/1000000)⟩, ⟨47, true, (135877/1000000)⟩, ⟨469, true, (299697/1000000)⟩, ⟨56, true, (330571/1000000)⟩, ⟨235, false, (354161/500000)⟩, ⟨379, true, (22073/200000)⟩, ⟨234, true, (105399/500000)⟩, ⟨268, true, (161317/1000000)⟩, ⟨68, true, (25507/200000)⟩, ⟨356, true, (207731/1000000)⟩, ⟨269, true, (171003/1000000)⟩, ⟨167, true, (132207/1000000)⟩, ⟨689, true, (29029/200000)⟩, ⟨136, true, (134721/1000000)⟩, ⟨128, true, (234871/1000000)⟩, ⟨127, true, (25259/100000)⟩, ⟨358, true, (114949/1000000)⟩, ⟨38, true, (107213/1000000)⟩, ⟨15, true, (118971/1000000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 32, 33, 34, 35, 36, 41, 48, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 65, 69, 70, 71, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 125, [34, 39, 18], ⟨58, true, (710617/1000000)⟩⟩, ⟨.polynomial 81, [6, 87, 41], ⟨235, true, (47799/100000)⟩⟩, ⟨.polynomial 82, [7, 86, 8], ⟨237, true, (379907/1000000)⟩⟩, ⟨.polynomial 126, [8, 44, 82], ⟨239, true, (220631/500000)⟩⟩, ⟨.polynomial 83, [92, 90, 25], ⟨245, true, (174237/500000)⟩⟩, ⟨.polynomial 127, [90, 51, 29], ⟨125, true, (445753/1000000)⟩⟩, ⟨.polynomial 84, [92, 44, 24], ⟨258, true, (126707/250000)⟩⟩, ⟨.polynomial 85, [92, 21, 78], ⟨259, true, (350291/1000000)⟩⟩]
def state65 : List Endpoint := [⟨259, true, (350291/1000000)⟩, ⟨258, true, (126707/250000)⟩, ⟨125, true, (445753/1000000)⟩, ⟨245, true, (174237/500000)⟩, ⟨239, true, (220631/500000)⟩, ⟨237, true, (379907/1000000)⟩, ⟨235, true, (47799/100000)⟩, ⟨58, true, (710617/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 1, [21, 44, 84], ⟨349, true, (208239/500000)⟩⟩, ⟨.polynomial 87, [53, 15, 51], ⟨137, true, (5884/15625)⟩⟩, ⟨.polynomial 89, [36, 87, 34], ⟨145, true, (302447/1000000)⟩⟩, ⟨.polynomial 90, [41, 28, 81], ⟨148, true, (444353/1000000)⟩⟩, ⟨.polynomial 2, [89, 88, 34], ⟨149, true, (63757/200000)⟩⟩, ⟨.polynomial 91, [25, 89, 81], ⟨489, true, (91829/250000)⟩⟩, ⟨.polynomial 93, [84, 37, 57], ⟨189, true, (472561/1000000)⟩⟩, ⟨.polynomial 3, [110, 64, 109, 18, 80], ⟨13, true, (67209/500000)⟩⟩]
def state66 : List Endpoint := [⟨13, true, (67209/500000)⟩, ⟨189, true, (472561/1000000)⟩, ⟨489, true, (91829/250000)⟩, ⟨149, true, (63757/200000)⟩, ⟨148, true, (444353/1000000)⟩, ⟨145, true, (302447/1000000)⟩, ⟨137, true, (5884/15625)⟩, ⟨349, true, (208239/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 4, [111, 15, 20, 64, 79], ⟨28, true, (64199/500000)⟩⟩, ⟨.polynomial 119, [21, 108, 111, 48, 81], ⟨15, true, (120501/1000000)⟩⟩, ⟨.polynomial 8, [113, 65, 21, 108, 53], ⟨38, true, (5493/50000)⟩⟩, ⟨.polynomial 95, [48, 66, 109, 99, 54], ⟨138, true, (7833/62500)⟩⟩, ⟨.polynomial 96, [103, 0, 101, 100, 48], ⟨358, true, (115831/1000000)⟩⟩, ⟨.polynomial 97, [102, 100, 12, 41, 31], ⟨389, true, (145033/1000000)⟩⟩, ⟨.polynomial 98, [59, 10, 111, 103, 50], ⟨248, true, (25243/125000)⟩⟩, ⟨.polynomial 99, [26, 108, 115, 21, 88], ⟨357, true, (191817/1000000)⟩⟩]
def state67 : List Endpoint := [⟨357, true, (191817/1000000)⟩, ⟨248, true, (25243/125000)⟩, ⟨389, true, (145033/1000000)⟩, ⟨358, true, (115831/1000000)⟩, ⟨138, true, (7833/62500)⟩, ⟨38, true, (5493/50000)⟩, ⟨15, true, (120501/1000000)⟩, ⟨28, true, (64199/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 100, [24, 109, 116, 19, 89], ⟨457, true, (109777/1000000)⟩⟩, ⟨.polynomial 101, [117, 18, 24, 110, 90], ⟨578, true, (97321/500000)⟩⟩, ⟨.polynomial 102, [8, 2, 118, 106, 89], ⟨157, true, (12593/125000)⟩⟩, ⟨.polynomial 103, [121, 14, 118, 116, 87], ⟨14, true, (6553/40000)⟩⟩, ⟨.polynomial 130, [122, 13, 119, 73, 88], ⟨18, true, (8761/62500)⟩⟩, ⟨.polynomial 120, [40, 102, 63, 35, 31], ⟨67, true, (149737/1000000)⟩⟩, ⟨.polynomial 114, [31, 115, 122, 27, 82], ⟨357, true, (96081/500000)⟩⟩, ⟨.polynomial 121, [60, 123, 21, 35, 28, 13, 94], ⟨127, true, (129673/500000)⟩⟩]
def state68 : List Endpoint := [⟨127, true, (129673/500000)⟩, ⟨357, true, (96081/500000)⟩, ⟨67, true, (149737/1000000)⟩, ⟨18, true, (8761/62500)⟩, ⟨14, true, (6553/40000)⟩, ⟨157, true, (12593/125000)⟩, ⟨578, true, (97321/500000)⟩, ⟨457, true, (109777/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 122, [61, 31, 12, 36, 122, 14, 95], ⟨128, true, (246347/1000000)⟩⟩, ⟨.polynomial 128, [30, 64, 69, 37, 29, 125, 96], ⟨279, true, (166883/1000000)⟩⟩, ⟨.polynomial 23, [104, 37, 54, 16, 14, 68, 96], ⟨136, true, (68827/500000)⟩⟩, ⟨.polynomial 115, [55, 66, 13, 69, 114, 34, 98], ⟨689, true, (7403/50000)⟩⟩, ⟨.polynomial 131, [55, 67, 104, 39, 14, 128, 98], ⟨379, true, (13887/125000)⟩⟩, ⟨.polynomial 129, [2, 122, 43, 31, 27, 123, 72], ⟨167, true, (68259/500000)⟩⟩, ⟨.polynomial 104, [26, 117, 24, 3, 25, 58, 91], ⟨346, true, (91317/500000)⟩⟩, ⟨.polynomial 37, [125, 24, 111, 6, 31, 109, 94], ⟨269, true, (44021/250000)⟩⟩]
def state69 : List Endpoint := [⟨269, true, (44021/250000)⟩, ⟨346, true, (91317/500000)⟩, ⟨167, true, (68259/500000)⟩, ⟨379, true, (13887/125000)⟩, ⟨689, true, (7403/50000)⟩, ⟨136, true, (68827/500000)⟩, ⟨279, true, (166883/1000000)⟩, ⟨128, true, (246347/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨269, true, (44021/250000)⟩, ⟨346, true, (91317/500000)⟩, ⟨167, true, (68259/500000)⟩, ⟨379, true, (13887/125000)⟩, ⟨689, true, (7403/50000)⟩, ⟨136, true, (68827/500000)⟩, ⟨279, true, (166883/1000000)⟩, ⟨128, true, (246347/1000000)⟩, ⟨127, true, (129673/500000)⟩, ⟨357, true, (96081/500000)⟩, ⟨67, true, (149737/1000000)⟩, ⟨18, true, (8761/62500)⟩, ⟨14, true, (6553/40000)⟩, ⟨157, true, (12593/125000)⟩, ⟨578, true, (97321/500000)⟩, ⟨457, true, (109777/1000000)⟩, ⟨248, true, (25243/125000)⟩, ⟨389, true, (145033/1000000)⟩, ⟨358, true, (115831/1000000)⟩, ⟨138, true, (7833/62500)⟩, ⟨38, true, (5493/50000)⟩, ⟨15, true, (120501/1000000)⟩, ⟨28, true, (64199/500000)⟩, ⟨13, true, (67209/500000)⟩, ⟨489, true, (91829/250000)⟩, ⟨148, true, (444353/1000000)⟩, ⟨145, true, (302447/1000000)⟩, ⟨245, true, (174237/500000)⟩, ⟨237, true, (379907/1000000)⟩, ⟨37, true, (218851/500000)⟩, ⟨25, true, (212797/500000)⟩, ⟨236, true, (177259/1000000)⟩, ⟨367, true, (6853/62500)⟩, ⟨27, true, (119797/500000)⟩, ⟨689, false, (145009/500000)⟩, ⟨156, false, (47941/100000)⟩, ⟨36, true, (183483/1000000)⟩, ⟨478, true, (45329/250000)⟩, ⟨17, true, (54557/500000)⟩, ⟨678, true, (8497/62500)⟩, ⟨568, true, (252511/1000000)⟩, ⟨368, true, (98263/1000000)⟩, ⟨169, true, (14651/62500)⟩, ⟨178, false, (501647/1000000)⟩, ⟨137, false, (67121/125000)⟩, ⟨123, true, (105399/500000)⟩, ⟨47, true, (135877/1000000)⟩, ⟨469, true, (299697/1000000)⟩, ⟨56, true, (330571/1000000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 35, 37, 41, 44, 45, 46, 47, 48, 49, 51, 52, 55, 56, 58, 60, 63, 65, 67, 69, 72, 73, 74, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 106, [72, 19, 32, 74, 9, 69, 43], ⟨356, true, (210551/1000000)⟩⟩, ⟨.polynomial 123, [27, 40, 26, 73, 78, 3, 55], ⟨467, true, (115331/1000000)⟩⟩, ⟨.polynomial 132, [25, 41, 40, 43, 31, 71, 46], ⟨68, true, (129807/1000000)⟩⟩, ⟨.polynomial 107, [48, 42, 11, 44, 31, 72, 47], ⟨268, true, (166627/1000000)⟩⟩, ⟨.polynomial 108, [84, 4, 20, 82, 93, 51, 38], ⟨234, true, (8693/40000)⟩⟩, ⟨.polynomial 116, [71, 35, 67], ⟨235, false, (702739/1000000)⟩⟩, ⟨.polynomial 117, [42, 54, 5], ⟨35, true, (144921/200000)⟩⟩, ⟨.polynomial 51, [53, 98, 22], ⟨45, true, (169327/500000)⟩⟩]
def state70 : List Endpoint := [⟨45, true, (169327/500000)⟩, ⟨35, true, (144921/200000)⟩, ⟨235, false, (702739/1000000)⟩, ⟨234, true, (8693/40000)⟩, ⟨268, true, (166627/1000000)⟩, ⟨68, true, (129807/1000000)⟩, ⟨467, true, (115331/1000000)⟩, ⟨356, true, (210551/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 53, [99, 18, 80], ⟨56, true, (335737/1000000)⟩⟩, ⟨.polynomial 124, [0, 6, 49], ⟨58, true, (143611/200000)⟩⟩, ⟨.polynomial 54, [20, 7, 49], ⟨78, true, (51937/125000)⟩⟩, ⟨.polynomial 57, [98, 94, 9], ⟨247, true, (301331/1000000)⟩⟩, ⟨.polynomial 58, [97, 8, 52], ⟨258, true, (256069/500000)⟩⟩, ⟨.polynomial 109, [97, 19, 83], ⟨259, true, (352883/1000000)⟩⟩, ⟨.polynomial 110, [29, 90, 27], ⟨145, true, (303521/1000000)⟩⟩, ⟨.polynomial 64, [13, 90, 83], ⟨469, true, (301331/1000000)⟩⟩]
def state71 : List Endpoint := [⟨469, true, (301331/1000000)⟩, ⟨145, true, (303521/1000000)⟩, ⟨259, true, (352883/1000000)⟩, ⟨258, true, (256069/500000)⟩, ⟨247, true, (301331/1000000)⟩, ⟨78, true, (51937/125000)⟩, ⟨58, true, (143611/200000)⟩, ⟨56, true, (335737/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 66, [29, 88, 18], ⟨156, true, (165131/500000)⟩⟩, ⟨.polynomial 68, [31, 87, 84], ⟨589, true, (190321/500000)⟩⟩, ⟨.polynomial 69, [20, 87, 57], ⟨178, true, (36547/100000)⟩⟩, ⟨.polynomial 70, [88, 61, 23], ⟨189, true, (118869/250000)⟩⟩, ⟨.polynomial 71, [8, 85], ⟨47, true, (68309/500000)⟩⟩, ⟨.polynomial 112, [7, 85], ⟨59, true, (38057/250000)⟩⟩, ⟨.polynomial 72, [6, 78], ⟨146, true, (19551/125000)⟩⟩, ⟨.polynomial 74, [18], ⟨123, true, (8693/40000)⟩⟩]
def state72 : List Endpoint := [⟨123, true, (8693/40000)⟩, ⟨146, true, (19551/125000)⟩, ⟨59, true, (38057/250000)⟩, ⟨47, true, (68309/500000)⟩, ⟨189, true, (118869/250000)⟩, ⟨178, true, (36547/100000)⟩, ⟨589, true, (190321/500000)⟩, ⟨156, true, (165131/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 75, [9], ⟨134, false, (696479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [89, 109, 116, 58, 91, 19], ⟨237, false, (519323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [90, 110, 117, 59, 49, 2, 84], ⟨137, false, (535631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [91, 111, 118, 60, 19, 54], ⟨457, true, (3433/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [92, 112, 119, 61, 18, 15], ⟨578, true, (4917/25000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [93, 113, 120, 62, 40, 36, 83], ⟨178, false, (499351/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [79, 62, 40, 66, 20, 48, 1], ⟨568, true, (127991/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [92, 0, 28, 22, 121, 104, 11], ⟨169, true, (239817/1000000)⟩⟩]
def state73 : List Endpoint := [⟨169, true, (239817/1000000)⟩, ⟨568, true, (127991/500000)⟩, ⟨178, false, (499351/1000000)⟩, ⟨578, true, (4917/25000)⟩, ⟨457, true, (3433/31250)⟩, ⟨137, false, (535631/1000000)⟩, ⟨237, false, (519323/1000000)⟩, ⟨134, false, (696479/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [93, 3, 21, 123, 53, 106], ⟨157, true, (10089/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [94, 4, 22, 124, 123, 106, 13], ⟨179, true, (33417/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [8, 66, 117, 65, 61, 116, 6], ⟨456, true, (163829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [95, 19, 35, 122, 124, 115, 52], ⟨368, true, (98561/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [96, 111, 42, 24, 125, 116, 53], ⟨378, true, (5551/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [94, 5, 115, 42, 117, 62, 61], ⟨468, true, (99021/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [95, 6, 116, 43, 1, 19, 105], ⟨678, true, (137233/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [94, 106, 114, 76, 51, 50, 129], ⟨17, true, (109549/1000000)⟩⟩]
def state74 : List Endpoint := [⟨17, true, (109549/1000000)⟩, ⟨678, true, (137233/1000000)⟩, ⟨468, true, (99021/500000)⟩, ⟨378, true, (5551/50000)⟩, ⟨368, true, (98561/1000000)⟩, ⟨456, true, (163829/1000000)⟩, ⟨179, true, (33417/250000)⟩, ⟨157, true, (10089/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨17, true, (109549/1000000)⟩, ⟨678, true, (137233/1000000)⟩, ⟨468, true, (99021/500000)⟩, ⟨378, true, (5551/50000)⟩, ⟨368, true, (98561/1000000)⟩, ⟨456, true, (163829/1000000)⟩, ⟨179, true, (33417/250000)⟩, ⟨157, true, (10089/100000)⟩, ⟨169, true, (239817/1000000)⟩, ⟨568, true, (127991/500000)⟩, ⟨178, false, (499351/1000000)⟩, ⟨578, true, (4917/25000)⟩, ⟨457, true, (3433/31250)⟩, ⟨137, false, (535631/1000000)⟩, ⟨134, false, (696479/1000000)⟩, ⟨123, true, (8693/40000)⟩, ⟨146, true, (19551/125000)⟩, ⟨59, true, (38057/250000)⟩, ⟨47, true, (68309/500000)⟩, ⟨178, true, (36547/100000)⟩, ⟨589, true, (190321/500000)⟩, ⟨156, true, (165131/500000)⟩, ⟨469, true, (301331/1000000)⟩, ⟨259, true, (352883/1000000)⟩, ⟨56, true, (335737/1000000)⟩, ⟨35, true, (144921/200000)⟩, ⟨235, false, (702739/1000000)⟩, ⟨234, true, (8693/40000)⟩, ⟨268, true, (166627/1000000)⟩, ⟨68, true, (129807/1000000)⟩, ⟨356, true, (210551/1000000)⟩, ⟨269, true, (44021/250000)⟩, ⟨346, true, (91317/500000)⟩, ⟨167, true, (68259/500000)⟩, ⟨379, true, (13887/125000)⟩, ⟨689, true, (7403/50000)⟩, ⟨136, true, (68827/500000)⟩, ⟨128, true, (246347/1000000)⟩, ⟨67, true, (149737/1000000)⟩, ⟨358, true, (115831/1000000)⟩, ⟨38, true, (5493/50000)⟩, ⟨15, true, (120501/1000000)⟩, ⟨28, true, (64199/500000)⟩, ⟨13, true, (67209/500000)⟩, ⟨148, true, (444353/1000000)⟩, ⟨237, true, (379907/1000000)⟩, ⟨25, true, (212797/500000)⟩, ⟨156, false, (47941/100000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 31, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 50, 58, 60, 61, 62, 63, 65, 68, 70, 75, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [47, 33, 71, 7, 81, 80, 32], ⟨347, true, (42871/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [48, 34, 72, 8, 77, 45, 3], ⟨478, true, (5727/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [55, 70, 11, 23, 27, 45, 42], ⟨36, true, (37357/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [56, 71, 12, 24, 52, 17, 82], ⟨346, false, (67277/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [57, 72, 13, 25, 57], ⟨156, false, (475939/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [58, 73, 14, 26, 25, 56], ⟨689, false, (71393/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [59, 25, 17, 13, 52, 98, 48], ⟨27, true, (6117/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 73, 76, 18, 37, 11, 84], ⟨367, true, (344/3125)⟩⟩]
def state75 : List Endpoint := [⟨367, true, (344/3125)⟩, ⟨27, true, (6117/25000)⟩, ⟨689, false, (71393/250000)⟩, ⟨156, false, (475939/1000000)⟩, ⟨346, false, (67277/200000)⟩, ⟨36, true, (37357/200000)⟩, ⟨478, true, (5727/31250)⟩, ⟨347, true, (42871/200000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [18, 9, 76, 41, 23, 53, 96], ⟨236, true, (180601/1000000)⟩⟩, ⟨.polynomial 0, [2, 99, 92], ⟨25, true, (10767/25000)⟩⟩, ⟨.polynomial 118, [7, 34, 40], ⟨35, true, (733073/1000000)⟩⟩, ⟨.polynomial 118, [72, 8, 35], ⟨356, false, (173779/500000)⟩⟩, ⟨.polynomial 78, [9, 50, 4], ⟨37, true, (223301/500000)⟩⟩, ⟨.polynomial 79, [31, 103, 25], ⟨45, true, (169737/500000)⟩⟩, ⟨.polynomial 125, [38, 43, 23], ⟨58, true, (360763/500000)⟩⟩, ⟨.polynomial 81, [6, 99, 45], ⟨235, true, (60519/125000)⟩⟩]
def state76 : List Endpoint := [⟨235, true, (60519/125000)⟩, ⟨58, true, (360763/500000)⟩, ⟨45, true, (169737/500000)⟩, ⟨37, true, (223301/500000)⟩, ⟨356, false, (173779/500000)⟩, ⟨35, true, (733073/1000000)⟩, ⟨25, true, (10767/25000)⟩, ⟨236, true, (180601/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 82, [7, 98, 8], ⟨237, true, (383681/1000000)⟩⟩, ⟨.polynomial 126, [8, 48, 94], ⟨239, true, (89937/200000)⟩⟩, ⟨.polynomial 83, [104, 102, 23], ⟨245, true, (349829/1000000)⟩⟩, ⟨.polynomial 84, [103, 47, 28], ⟨258, true, (515609/1000000)⟩⟩, ⟨.polynomial 1, [19, 54, 94], ⟨349, true, (418451/1000000)⟩⟩, ⟨.polynomial 87, [57, 13, 54], ⟨137, true, (96063/250000)⟩⟩, ⟨.polynomial 89, [34, 97, 29], ⟨145, true, (151873/500000)⟩⟩, ⟨.polynomial 90, [39, 25, 91], ⟨148, true, (8949/20000)⟩⟩]
def state77 : List Endpoint := [⟨148, true, (8949/20000)⟩, ⟨145, true, (151873/500000)⟩, ⟨137, true, (96063/250000)⟩, ⟨349, true, (418451/1000000)⟩, ⟨258, true, (515609/1000000)⟩, ⟨245, true, (349829/1000000)⟩, ⟨239, true, (89937/200000)⟩, ⟨237, true, (383681/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 2, [99, 98, 30], ⟨149, true, (79917/250000)⟩⟩, ⟨.polynomial 91, [23, 99, 91], ⟨489, true, (23079/62500)⟩⟩, ⟨.polynomial 133, [33, 97, 59], ⟨156, true, (41301/125000)⟩⟩, ⟨.polynomial 93, [95, 35, 62], ⟨189, true, (480877/1000000)⟩⟩, ⟨.polynomial 3, [121, 69, 120, 17, 91], ⟨13, true, (136467/1000000)⟩⟩, ⟨.polynomial 4, [122, 14, 19, 69, 90], ⟨28, true, (131501/1000000)⟩⟩, ⟨.polynomial 119, [20, 119, 122, 47, 92], ⟨15, true, (30479/250000)⟩⟩, ⟨.polynomial 8, [124, 70, 20, 119, 57], ⟨38, true, (112343/1000000)⟩⟩]
def state78 : List Endpoint := [⟨38, true, (112343/1000000)⟩, ⟨15, true, (30479/250000)⟩, ⟨28, true, (131501/1000000)⟩, ⟨13, true, (136467/1000000)⟩, ⟨189, true, (480877/1000000)⟩, ⟨156, true, (41301/125000)⟩, ⟨489, true, (23079/62500)⟩, ⟨149, true, (79917/250000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 95, [47, 71, 120, 110, 58], ⟨138, true, (7979/62500)⟩⟩, ⟨.polynomial 96, [114, 0, 112, 111, 47], ⟨358, true, (116483/1000000)⟩⟩, ⟨.polynomial 97, [113, 111, 13, 38, 30], ⟨389, true, (148317/1000000)⟩⟩, ⟨.polynomial 98, [62, 11, 122, 114, 49], ⟨248, true, (207451/1000000)⟩⟩, ⟨.polynomial 99, [25, 119, 126, 20, 99], ⟨357, true, (194607/1000000)⟩⟩, ⟨.polynomial 100, [23, 120, 127, 18, 100], ⟨457, true, (27551/250000)⟩⟩, ⟨.polynomial 101, [128, 18, 23, 121, 101], ⟨578, true, (19779/100000)⟩⟩, ⟨.polynomial 102, [8, 2, 129, 117, 100], ⟨157, true, (101447/1000000)⟩⟩]
def state79 : List Endpoint := [⟨157, true, (101447/1000000)⟩, ⟨578, true, (19779/100000)⟩, ⟨457, true, (27551/250000)⟩, ⟨357, true, (194607/1000000)⟩, ⟨248, true, (207451/1000000)⟩, ⟨389, true, (148317/1000000)⟩, ⟨358, true, (116483/1000000)⟩, ⟨138, true, (7979/62500)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨157, true, (101447/1000000)⟩, ⟨578, true, (19779/100000)⟩, ⟨457, true, (27551/250000)⟩, ⟨248, true, (207451/1000000)⟩, ⟨389, true, (148317/1000000)⟩, ⟨358, true, (116483/1000000)⟩, ⟨138, true, (7979/62500)⟩, ⟨38, true, (112343/1000000)⟩, ⟨15, true, (30479/250000)⟩, ⟨28, true, (131501/1000000)⟩, ⟨13, true, (136467/1000000)⟩, ⟨189, true, (480877/1000000)⟩, ⟨156, true, (41301/125000)⟩, ⟨489, true, (23079/62500)⟩, ⟨149, true, (79917/250000)⟩, ⟨148, true, (8949/20000)⟩, ⟨145, true, (151873/500000)⟩, ⟨137, true, (96063/250000)⟩, ⟨245, true, (349829/1000000)⟩, ⟨239, true, (89937/200000)⟩, ⟨237, true, (383681/1000000)⟩, ⟨58, true, (360763/500000)⟩, ⟨37, true, (223301/500000)⟩, ⟨356, false, (173779/500000)⟩, ⟨35, true, (733073/1000000)⟩, ⟨25, true, (10767/25000)⟩, ⟨236, true, (180601/1000000)⟩, ⟨367, true, (344/3125)⟩, ⟨27, true, (6117/25000)⟩, ⟨689, false, (71393/250000)⟩, ⟨156, false, (475939/1000000)⟩, ⟨36, true, (37357/200000)⟩, ⟨478, true, (5727/31250)⟩, ⟨17, true, (109549/1000000)⟩, ⟨678, true, (137233/1000000)⟩, ⟨378, true, (5551/50000)⟩, ⟨368, true, (98561/1000000)⟩, ⟨169, true, (239817/1000000)⟩, ⟨568, true, (127991/500000)⟩, ⟨178, false, (499351/1000000)⟩, ⟨137, false, (535631/1000000)⟩, ⟨123, true, (8693/40000)⟩, ⟨59, true, (38057/250000)⟩, ⟨47, true, (68309/500000)⟩, ⟨469, true, (301331/1000000)⟩, ⟨259, true, (352883/1000000)⟩, ⟨56, true, (335737/1000000)⟩, ⟨379, true, (13887/125000)⟩, ⟨136, true, (68827/500000)⟩, ⟨128, true, (246347/1000000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 40, 41, 43, 44, 48, 49, 50, 53, 55, 57, 58, 62, 63, 64, 74, 76, 77, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 103, [94, 14, 91, 89, 60], ⟨14, true, (41/250)⟩⟩, ⟨.polynomial 130, [95, 12, 92, 50, 61], ⟨18, true, (72049/500000)⟩⟩, ⟨.polynomial 120, [33, 75, 48, 29, 25], ⟨67, true, (39079/250000)⟩⟩, ⟨.polynomial 134, [51, 76, 30, 15, 26], ⟨167, true, (141481/1000000)⟩⟩, ⟨.polynomial 114, [26, 89, 96, 24, 56], ⟨357, true, (195141/1000000)⟩⟩, ⟨.polynomial 121, [46, 97, 22, 30, 25, 13, 68], ⟨127, true, (267191/1000000)⟩⟩, ⟨.polynomial 122, [47, 27, 12, 31, 96, 14, 69], ⟨128, true, (256443/1000000)⟩⟩, ⟨.polynomial 128, [27, 49, 54, 32, 26, 99, 70], ⟨279, true, (21273/125000)⟩⟩]
def state80 : List Endpoint := [⟨279, true, (21273/125000)⟩, ⟨128, true, (256443/1000000)⟩, ⟨127, true, (267191/1000000)⟩, ⟨357, true, (195141/1000000)⟩, ⟨167, true, (141481/1000000)⟩, ⟨67, true, (39079/250000)⟩, ⟨18, true, (72049/500000)⟩, ⟨14, true, (41/250)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 23, [78, 32, 44, 16, 14, 54, 70], ⟨136, true, (35173/250000)⟩⟩, ⟨.polynomial 115, [45, 51, 13, 55, 88, 30, 72], ⟨689, true, (37899/250000)⟩⟩, ⟨.polynomial 131, [45, 52, 78, 34, 14, 102, 72], ⟨379, true, (113041/1000000)⟩⟩, ⟨.polynomial 104, [26, 90, 24, 2, 25, 47, 64], ⟨346, true, (11587/62500)⟩⟩, ⟨.polynomial 37, [98, 23, 84, 5, 57, 82, 67], ⟨269, true, (180729/1000000)⟩⟩, ⟨.polynomial 106, [86, 19, 40, 88, 8, 83, 52], ⟨356, true, (213109/1000000)⟩⟩, ⟨.polynomial 123, [30, 48, 29, 87, 92, 10, 69], ⟨467, true, (4677/40000)⟩⟩, ⟨.polynomial 132, [25, 49, 48, 51, 37, 85, 55], ⟨68, true, (16583/125000)⟩⟩]
def state81 : List Endpoint := [⟨68, true, (16583/125000)⟩, ⟨467, true, (4677/40000)⟩, ⟨356, true, (213109/1000000)⟩, ⟨269, true, (180729/1000000)⟩, ⟨346, true, (11587/62500)⟩, ⟨379, true, (113041/1000000)⟩, ⟨689, true, (37899/250000)⟩, ⟨136, true, (35173/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 107, [57, 50, 10, 52, 36, 86, 56], ⟨268, true, (171463/1000000)⟩⟩, ⟨.polynomial 108, [98, 4, 20, 96, 107, 61, 46], ⟨234, true, (224547/1000000)⟩⟩, ⟨.polynomial 116, [85, 43, 81], ⟨235, false, (697653/1000000)⟩⟩, ⟨.polynomial 117, [50, 65, 5], ⟨35, true, (735631/1000000)⟩⟩, ⟨.polynomial 51, [63, 112, 22], ⟨45, true, (169911/500000)⟩⟩, ⟨.polynomial 53, [113, 18, 94], ⟨56, true, (85579/250000)⟩⟩, ⟨.polynomial 124, [0, 6, 60], ⟨58, true, (365481/500000)⟩⟩, ⟨.polynomial 54, [20, 7, 57], ⟨78, true, (426213/1000000)⟩⟩]
def state82 : List Endpoint := [⟨78, true, (426213/1000000)⟩, ⟨58, true, (365481/500000)⟩, ⟨56, true, (85579/250000)⟩, ⟨45, true, (169911/500000)⟩, ⟨35, true, (735631/1000000)⟩, ⟨235, false, (697653/1000000)⟩, ⟨234, true, (224547/1000000)⟩, ⟨268, true, (171463/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 57, [112, 108, 9], ⟨247, true, (12117/40000)⟩⟩, ⟨.polynomial 58, [111, 8, 63], ⟨258, true, (104089/200000)⟩⟩, ⟨.polynomial 109, [111, 18, 97], ⟨259, true, (44523/125000)⟩⟩, ⟨.polynomial 110, [29, 104, 27], ⟨145, true, (304651/1000000)⟩⟩, ⟨.polynomial 64, [13, 104, 97], ⟨469, true, (12117/40000)⟩⟩, ⟨.polynomial 66, [29, 102, 25], ⟨156, true, (41991/125000)⟩⟩, ⟨.polynomial 68, [31, 101, 98], ⟨589, true, (38379/100000)⟩⟩, ⟨.polynomial 69, [27, 101, 65], ⟨178, true, (185857/500000)⟩⟩]
def state83 : List Endpoint := [⟨178, true, (185857/500000)⟩, ⟨589, true, (38379/100000)⟩, ⟨156, true, (41991/125000)⟩, ⟨469, true, (12117/40000)⟩, ⟨145, true, (304651/1000000)⟩, ⟨259, true, (44523/125000)⟩, ⟨258, true, (104089/200000)⟩, ⟨247, true, (12117/40000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def kept84 : List Endpoint := [⟨178, true, (185857/500000)⟩, ⟨589, true, (38379/100000)⟩, ⟨156, true, (41991/125000)⟩, ⟨469, true, (12117/40000)⟩, ⟨145, true, (304651/1000000)⟩, ⟨259, true, (44523/125000)⟩, ⟨258, true, (104089/200000)⟩, ⟨247, true, (12117/40000)⟩, ⟨78, true, (426213/1000000)⟩, ⟨58, true, (365481/500000)⟩, ⟨56, true, (85579/250000)⟩, ⟨45, true, (169911/500000)⟩, ⟨35, true, (735631/1000000)⟩, ⟨235, false, (697653/1000000)⟩, ⟨234, true, (224547/1000000)⟩, ⟨268, true, (171463/1000000)⟩, ⟨68, true, (16583/125000)⟩, ⟨356, true, (213109/1000000)⟩, ⟨269, true, (180729/1000000)⟩, ⟨346, true, (11587/62500)⟩, ⟨379, true, (113041/1000000)⟩, ⟨689, true, (37899/250000)⟩, ⟨136, true, (35173/250000)⟩, ⟨279, true, (21273/125000)⟩, ⟨128, true, (256443/1000000)⟩, ⟨167, true, (141481/1000000)⟩, ⟨67, true, (39079/250000)⟩, ⟨18, true, (72049/500000)⟩, ⟨14, true, (41/250)⟩, ⟨389, true, (148317/1000000)⟩, ⟨358, true, (116483/1000000)⟩, ⟨38, true, (112343/1000000)⟩, ⟨15, true, (30479/250000)⟩, ⟨28, true, (131501/1000000)⟩, ⟨13, true, (136467/1000000)⟩, ⟨489, true, (23079/62500)⟩, ⟨148, true, (8949/20000)⟩, ⟨245, true, (349829/1000000)⟩, ⟨237, true, (383681/1000000)⟩, ⟨25, true, (10767/25000)⟩, ⟨236, true, (180601/1000000)⟩, ⟨367, true, (344/3125)⟩, ⟨27, true, (6117/25000)⟩, ⟨156, false, (475939/1000000)⟩, ⟨36, true, (37357/200000)⟩, ⟨478, true, (5727/31250)⟩, ⟨169, true, (239817/1000000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨24, false, (279594997637/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked84 : references state83 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 36, 37, 39, 40, 41, 42, 45, 47, 50, 52, 57, 58, 59, 60, 62, 63, 64, 69, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept84 := by decide +kernel

def steps84 : List Step := [⟨.polynomial 70, [67, 46, 21], ⟨189, true, (484413/1000000)⟩⟩, ⟨.polynomial 71, [8, 64], ⟨47, true, (6867/50000)⟩⟩, ⟨.polynomial 112, [7, 64], ⟨59, true, (38413/250000)⟩⟩, ⟨.polynomial 72, [6, 57], ⟨146, true, (31447/200000)⟩⟩, ⟨.polynomial 74, [18], ⟨123, true, (224547/1000000)⟩⟩, ⟨.polynomial 75, [9], ⟨134, false, (695349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [68, 88, 95, 48, 70, 19], ⟨237, false, (64483/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [69, 89, 96, 49, 41, 2, 63], ⟨137, false, (534149/1000000)⟩⟩]
def state84 : List Endpoint := [⟨137, false, (534149/1000000)⟩, ⟨237, false, (64483/125000)⟩, ⟨134, false, (695349/1000000)⟩, ⟨123, true, (224547/1000000)⟩, ⟨146, true, (31447/200000)⟩, ⟨59, true, (38413/250000)⟩, ⟨47, true, (6867/50000)⟩, ⟨189, true, (484413/1000000)⟩] ++ kept84
theorem checked84 : replayWithCorners facts clauses kept84 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [70, 90, 97, 50, 19, 45], ⟨457, true, (110259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [71, 91, 98, 51, 18, 15], ⟨578, true, (25009/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [72, 92, 99, 52, 37, 34, 62], ⟨178, false, (49711/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [58, 52, 37, 55, 20, 41, 1], ⟨568, true, (65193/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [71, 0, 28, 22, 100, 83, 11], ⟨169, true, (15387/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [72, 3, 21, 102, 45, 85], ⟨157, true, (101681/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 4, 22, 103, 102, 85, 13], ⟨179, true, (134619/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [8, 56, 96, 55, 52, 95, 6], ⟨456, true, (6597/40000)⟩⟩]
def state85 : List Endpoint := [⟨456, true, (6597/40000)⟩, ⟨179, true, (134619/1000000)⟩, ⟨157, true, (101681/1000000)⟩, ⟨169, true, (15387/62500)⟩, ⟨568, true, (65193/250000)⟩, ⟨178, false, (49711/100000)⟩, ⟨578, true, (25009/125000)⟩, ⟨457, true, (110259/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [74, 19, 34, 101, 103, 94, 45], ⟨368, true, (3091/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 90, 40, 24, 104, 95, 46], ⟨378, true, (112259/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [73, 5, 94, 40, 96, 54, 53], ⟨468, true, (200123/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [74, 6, 95, 41, 1, 19, 84], ⟨678, true, (69363/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [73, 85, 93, 65, 48, 47, 108], ⟨17, true, (110123/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [64, 46, 91, 7, 101, 100, 40], ⟨347, true, (6739/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [65, 47, 92, 8, 97, 58, 3], ⟨478, true, (92573/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [75, 90, 11, 25, 35, 57, 54], ⟨36, true, (190237/1000000)⟩⟩]
def state86 : List Endpoint := [⟨36, true, (190237/1000000)⟩, ⟨478, true, (92573/500000)⟩, ⟨347, true, (6739/31250)⟩, ⟨17, true, (110123/1000000)⟩, ⟨678, true, (69363/500000)⟩, ⟨468, true, (200123/1000000)⟩, ⟨378, true, (112259/1000000)⟩, ⟨368, true, (3091/31250)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [76, 91, 12, 26, 56, 83], ⟨56, false, (461/1000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [77, 92, 13, 27, 73, 19, 103], ⟨346, false, (16521/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [78, 93, 14, 28, 78], ⟨156, false, (471149/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [79, 94, 15, 29, 28, 77], ⟨689, false, (280583/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [80, 28, 18, 14, 67, 119, 61], ⟨27, true, (124953/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [80, 94, 97, 19, 46, 12, 105], ⟨367, true, (27621/250000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [19, 10, 97, 55, 25, 68, 117], ⟨236, true, (184091/1000000)⟩⟩, ⟨.polynomial 0, [2, 120, 113], ⟨25, true, (217953/500000)⟩⟩]
def state87 : List Endpoint := [⟨25, true, (217953/500000)⟩, ⟨236, true, (184091/1000000)⟩, ⟨367, true, (27621/250000)⟩, ⟨27, true, (124953/500000)⟩, ⟨689, false, (280583/1000000)⟩, ⟨156, false, (471149/1000000)⟩, ⟨346, false, (16521/50000)⟩, ⟨56, false, (461/1000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨25, true, (217953/500000)⟩, ⟨236, true, (184091/1000000)⟩, ⟨367, true, (27621/250000)⟩, ⟨27, true, (124953/500000)⟩, ⟨689, false, (280583/1000000)⟩, ⟨156, false, (471149/1000000)⟩, ⟨346, false, (16521/50000)⟩, ⟨56, false, (461/1000)⟩, ⟨36, true, (190237/1000000)⟩, ⟨478, true, (92573/500000)⟩, ⟨347, true, (6739/31250)⟩, ⟨17, true, (110123/1000000)⟩, ⟨678, true, (69363/500000)⟩, ⟨468, true, (200123/1000000)⟩, ⟨378, true, (112259/1000000)⟩, ⟨368, true, (3091/31250)⟩, ⟨456, true, (6597/40000)⟩, ⟨179, true, (134619/1000000)⟩, ⟨157, true, (101681/1000000)⟩, ⟨169, true, (15387/62500)⟩, ⟨568, true, (65193/250000)⟩, ⟨178, false, (49711/100000)⟩, ⟨457, true, (110259/1000000)⟩, ⟨137, false, (534149/1000000)⟩, ⟨134, false, (695349/1000000)⟩, ⟨123, true, (224547/1000000)⟩, ⟨146, true, (31447/200000)⟩, ⟨59, true, (38413/250000)⟩, ⟨47, true, (6867/50000)⟩, ⟨469, true, (12117/40000)⟩, ⟨259, true, (44523/125000)⟩, ⟨56, true, (85579/250000)⟩, ⟨235, false, (697653/1000000)⟩, ⟨234, true, (224547/1000000)⟩, ⟨268, true, (171463/1000000)⟩, ⟨68, true, (16583/125000)⟩, ⟨356, true, (213109/1000000)⟩, ⟨269, true, (180729/1000000)⟩, ⟨379, true, (113041/1000000)⟩, ⟨689, true, (37899/250000)⟩, ⟨136, true, (35173/250000)⟩, ⟨128, true, (256443/1000000)⟩, ⟨167, true, (141481/1000000)⟩, ⟨67, true, (39079/250000)⟩, ⟨358, true, (116483/1000000)⟩, ⟨38, true, (112343/1000000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 35, 37, 42, 45, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 62, 63, 79, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 118, [8, 31, 36], ⟨35, true, (372831/500000)⟩⟩, ⟨.polynomial 118, [58, 9, 32], ⟨356, false, (337527/1000000)⟩⟩, ⟨.polynomial 78, [10, 45, 4], ⟨37, true, (457037/1000000)⟩⟩, ⟨.polynomial 79, [31, 88, 25], ⟨45, true, (340599/1000000)⟩⟩, ⟨.polynomial 125, [35, 39, 24], ⟨58, true, (91969/125000)⟩⟩, ⟨.polynomial 82, [6, 82, 7], ⟨237, true, (15503/40000)⟩⟩, ⟨.polynomial 126, [7, 43, 78], ⟨239, true, (22891/50000)⟩⟩, ⟨.polynomial 83, [88, 86, 23], ⟨245, true, (14037/40000)⟩⟩]
def state88 : List Endpoint := [⟨245, true, (14037/40000)⟩, ⟨239, true, (22891/50000)⟩, ⟨237, true, (15503/40000)⟩, ⟨58, true, (91969/125000)⟩, ⟨45, true, (340599/1000000)⟩, ⟨37, true, (457037/1000000)⟩, ⟨356, false, (337527/1000000)⟩, ⟨35, true, (372831/500000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 84, [87, 42, 28], ⟨258, true, (105047/200000)⟩⟩, ⟨.polynomial 1, [19, 47, 78], ⟨349, true, (421689/1000000)⟩⟩, ⟨.polynomial 87, [50, 12, 52], ⟨137, true, (392657/1000000)⟩⟩, ⟨.polynomial 88, [51, 83, 30], ⟨139, true, (119971/250000)⟩⟩, ⟨.polynomial 89, [34, 82, 30], ⟨145, true, (15247/50000)⟩⟩, ⟨.polynomial 90, [39, 26, 76], ⟨148, true, (225179/500000)⟩⟩, ⟨.polynomial 2, [84, 83, 31], ⟨149, true, (320619/1000000)⟩⟩, ⟨.polynomial 91, [24, 84, 76], ⟨489, true, (185573/500000)⟩⟩]
def state89 : List Endpoint := [⟨489, true, (185573/500000)⟩, ⟨149, true, (320619/1000000)⟩, ⟨148, true, (225179/500000)⟩, ⟨145, true, (15247/50000)⟩, ⟨139, true, (119971/250000)⟩, ⟨137, true, (392657/1000000)⟩, ⟨349, true, (421689/1000000)⟩, ⟨258, true, (105047/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 133, [34, 82, 58], ⟨156, true, (168081/500000)⟩⟩, ⟨.polynomial 93, [80, 36, 56], ⟨189, true, (122697/250000)⟩⟩, ⟨.polynomial 4, [106, 13, 18, 63, 75], ⟨28, true, (5397/40000)⟩⟩, ⟨.polynomial 119, [19, 103, 106, 46, 77], ⟨15, true, (123307/1000000)⟩⟩, ⟨.polynomial 8, [108, 64, 19, 103, 52], ⟨38, true, (114927/1000000)⟩⟩, ⟨.polynomial 95, [46, 65, 104, 94, 53], ⟨138, true, (32501/250000)⟩⟩, ⟨.polynomial 96, [98, 0, 96, 95, 46], ⟨358, true, (117109/1000000)⟩⟩, ⟨.polynomial 97, [97, 95, 13, 38, 29], ⟨389, true, (152409/1000000)⟩⟩]
def state90 : List Endpoint := [⟨389, true, (152409/1000000)⟩, ⟨358, true, (117109/1000000)⟩, ⟨138, true, (32501/250000)⟩, ⟨38, true, (114927/1000000)⟩, ⟨15, true, (123307/1000000)⟩, ⟨28, true, (5397/40000)⟩, ⟨189, true, (122697/250000)⟩, ⟨156, true, (168081/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 98, [57, 10, 106, 98, 48], ⟨248, true, (1707/8000)⟩⟩, ⟨.polynomial 100, [21, 103, 110, 17, 84], ⟨457, true, (110559/1000000)⟩⟩, ⟨.polynomial 101, [111, 17, 21, 104, 85], ⟨578, true, (201603/1000000)⟩⟩, ⟨.polynomial 135, [7, 0, 112, 95, 83], ⟨157, true, (20443/200000)⟩⟩, ⟨.polynomial 136, [115, 16, 112, 53, 82], ⟨13, true, (69791/500000)⟩⟩, ⟨.polynomial 103, [116, 14, 113, 111, 83], ⟨14, true, (41047/250000)⟩⟩, ⟨.polynomial 130, [117, 12, 114, 71, 84], ⟨18, true, (74031/500000)⟩⟩, ⟨.polynomial 120, [39, 97, 62, 33, 29], ⟨67, true, (41117/250000)⟩⟩]
def state91 : List Endpoint := [⟨67, true, (41117/250000)⟩, ⟨18, true, (74031/500000)⟩, ⟨14, true, (41047/250000)⟩, ⟨13, true, (69791/500000)⟩, ⟨157, true, (20443/200000)⟩, ⟨578, true, (201603/1000000)⟩, ⟨457, true, (110559/1000000)⟩, ⟨248, true, (1707/8000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 134, [72, 98, 34, 15, 30], ⟨167, true, (74401/500000)⟩⟩, ⟨.polynomial 114, [30, 111, 118, 27, 80], ⟨357, true, (198509/1000000)⟩⟩, ⟨.polynomial 121, [59, 119, 23, 34, 28, 14, 91], ⟨127, true, (275647/1000000)⟩⟩, ⟨.polynomial 122, [60, 30, 13, 35, 118, 15, 92], ⟨128, true, (268191/1000000)⟩⟩, ⟨.polynomial 128, [30, 63, 74, 36, 29, 121, 93], ⟨279, true, (174011/1000000)⟩⟩, ⟨.polynomial 23, [100, 36, 52, 17, 15, 68, 93], ⟨136, true, (144113/1000000)⟩⟩, ⟨.polynomial 115, [53, 65, 14, 69, 110, 33, 95], ⟨689, true, (156071/1000000)⟩⟩, ⟨.polynomial 131, [53, 66, 100, 38, 15, 124, 95], ⟨379, true, (115213/1000000)⟩⟩]
def state92 : List Endpoint := [⟨379, true, (115213/1000000)⟩, ⟨689, true, (156071/1000000)⟩, ⟨136, true, (144113/1000000)⟩, ⟨279, true, (174011/1000000)⟩, ⟨128, true, (268191/1000000)⟩, ⟨127, true, (275647/1000000)⟩, ⟨357, true, (198509/1000000)⟩, ⟨167, true, (74401/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨379, true, (115213/1000000)⟩, ⟨689, true, (156071/1000000)⟩, ⟨136, true, (144113/1000000)⟩, ⟨279, true, (174011/1000000)⟩, ⟨128, true, (268191/1000000)⟩, ⟨127, true, (275647/1000000)⟩, ⟨357, true, (198509/1000000)⟩, ⟨167, true, (74401/500000)⟩, ⟨67, true, (41117/250000)⟩, ⟨18, true, (74031/500000)⟩, ⟨14, true, (41047/250000)⟩, ⟨13, true, (69791/500000)⟩, ⟨157, true, (20443/200000)⟩, ⟨578, true, (201603/1000000)⟩, ⟨457, true, (110559/1000000)⟩, ⟨248, true, (1707/8000)⟩, ⟨389, true, (152409/1000000)⟩, ⟨358, true, (117109/1000000)⟩, ⟨138, true, (32501/250000)⟩, ⟨38, true, (114927/1000000)⟩, ⟨15, true, (123307/1000000)⟩, ⟨28, true, (5397/40000)⟩, ⟨189, true, (122697/250000)⟩, ⟨489, true, (185573/500000)⟩, ⟨149, true, (320619/1000000)⟩, ⟨148, true, (225179/500000)⟩, ⟨145, true, (15247/50000)⟩, ⟨139, true, (119971/250000)⟩, ⟨245, true, (14037/40000)⟩, ⟨237, true, (15503/40000)⟩, ⟨37, true, (457037/1000000)⟩, ⟨25, true, (217953/500000)⟩, ⟨236, true, (184091/1000000)⟩, ⟨367, true, (27621/250000)⟩, ⟨27, true, (124953/500000)⟩, ⟨689, false, (280583/1000000)⟩, ⟨156, false, (471149/1000000)⟩, ⟨56, false, (461/1000)⟩, ⟨36, true, (190237/1000000)⟩, ⟨347, true, (6739/31250)⟩, ⟨17, true, (110123/1000000)⟩, ⟨678, true, (69363/500000)⟩, ⟨368, true, (3091/31250)⟩, ⟨456, true, (6597/40000)⟩, ⟨169, true, (15387/62500)⟩, ⟨568, true, (65193/250000)⟩, ⟨178, false, (49711/100000)⟩, ⟨137, false, (534149/1000000)⟩, ⟨134, false, (695349/1000000)⟩, ⟨123, true, (224547/1000000)⟩, ⟨469, true, (12117/40000)⟩, ⟨259, true, (44523/125000)⟩, ⟨56, true, (85579/250000)⟩, ⟨37, false, (576999/1000000)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 32, 34, 37, 40, 41, 42, 43, 44, 45, 47, 48, 50, 51, 52, 55, 56, 59, 60, 61, 63, 64, 65, 69, 70, 71, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 104, [25, 79, 23, 2, 24, 42, 55], ⟨346, true, (188373/1000000)⟩⟩, ⟨.polynomial 137, [11, 74, 78, 53, 41, 44, 37], ⟨47, true, (138527/1000000)⟩⟩, ⟨.polynomial 37, [87, 24, 74, 6, 53, 72, 59], ⟨269, true, (11637/62500)⟩⟩, ⟨.polynomial 106, [76, 21, 36, 78, 9, 73, 49], ⟨356, true, (215701/1000000)⟩⟩, ⟨.polynomial 123, [30, 45, 29, 77, 82, 11, 61], ⟨467, true, (118829/1000000)⟩⟩, ⟨.polynomial 132, [16, 46, 45, 47, 35, 75, 52], ⟨68, true, (136217/1000000)⟩⟩, ⟨.polynomial 107, [55, 47, 11, 48, 35, 76, 53], ⟨268, true, (176841/1000000)⟩⟩, ⟨.polynomial 108, [87, 4, 22, 86, 96, 57, 42], ⟨234, true, (116421/500000)⟩⟩]
def state93 : List Endpoint := [⟨234, true, (116421/500000)⟩, ⟨268, true, (176841/1000000)⟩, ⟨68, true, (136217/1000000)⟩, ⟨467, true, (118829/1000000)⟩, ⟨356, true, (215701/1000000)⟩, ⟨269, true, (11637/62500)⟩, ⟨47, true, (138527/1000000)⟩, ⟨346, true, (188373/1000000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 116, [75, 39, 72], ⟨235, false, (692427/1000000)⟩⟩, ⟨.polynomial 138, [39, 100, 15], ⟨35, true, (374273/500000)⟩⟩, ⟨.polynomial 51, [8, 101, 24], ⟨45, true, (171043/500000)⟩⟩, ⟨.polynomial 53, [102, 19, 84], ⟨56, true, (87617/250000)⟩⟩, ⟨.polynomial 124, [0, 6, 57], ⟨58, true, (747457/1000000)⟩⟩, ⟨.polynomial 54, [21, 7, 54], ⟨78, true, (439411/1000000)⟩⟩, ⟨.polynomial 57, [101, 97, 9], ⟨247, true, (304829/1000000)⟩⟩, ⟨.polynomial 58, [100, 8, 60], ⟨258, true, (530613/1000000)⟩⟩]
def state94 : List Endpoint := [⟨258, true, (530613/1000000)⟩, ⟨247, true, (304829/1000000)⟩, ⟨78, true, (439411/1000000)⟩, ⟨58, true, (747457/1000000)⟩, ⟨56, true, (87617/250000)⟩, ⟨45, true, (171043/500000)⟩, ⟨35, true, (374273/500000)⟩, ⟨235, false, (692427/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 109, [100, 19, 87], ⟨259, true, (360011/1000000)⟩⟩, ⟨.polynomial 139, [65, 44, 75], ⟨349, false, (707469/1000000)⟩⟩, ⟨.polynomial 140, [24, 18, 89], ⟨359, true, (203361/500000)⟩⟩, ⟨.polynomial 62, [21, 52, 26], ⟨137, true, (403399/1000000)⟩⟩, ⟨.polynomial 110, [34, 97, 32], ⟨145, true, (152887/500000)⟩⟩, ⟨.polynomial 64, [16, 97, 90], ⟨469, true, (304829/1000000)⟩⟩, ⟨.polynomial 66, [34, 95, 29], ⟨156, true, (344017/1000000)⟩⟩, ⟨.polynomial 67, [0, 68, 93], ⟨158, true, (697789/1000000)⟩⟩]
def state95 : List Endpoint := [⟨158, true, (697789/1000000)⟩, ⟨156, true, (344017/1000000)⟩, ⟨469, true, (304829/1000000)⟩, ⟨145, true, (152887/500000)⟩, ⟨137, true, (403399/1000000)⟩, ⟨359, true, (203361/500000)⟩, ⟨349, false, (707469/1000000)⟩, ⟨259, true, (360011/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 68, [37, 95, 92], ⟨589, true, (387603/1000000)⟩⟩, ⟨.polynomial 69, [32, 95, 66], ⟨178, true, (23783/62500)⟩⟩, ⟨.polynomial 70, [96, 70, 27], ⟨189, true, (495263/1000000)⟩⟩, ⟨.polynomial 112, [10, 93], ⟨59, true, (155303/1000000)⟩⟩, ⟨.polynomial 72, [6, 86], ⟨146, true, (158223/1000000)⟩⟩, ⟨.polynomial 74, [21], ⟨123, true, (116421/500000)⟩⟩, ⟨.polynomial 75, [9], ⟨134, false, (347113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [97, 115, 122, 65, 98, 22], ⟨237, false, (512309/1000000)⟩⟩]
def state96 : List Endpoint := [⟨237, false, (512309/1000000)⟩, ⟨134, false, (347113/500000)⟩, ⟨123, true, (116421/500000)⟩, ⟨146, true, (158223/1000000)⟩, ⟨59, true, (155303/1000000)⟩, ⟨189, true, (495263/1000000)⟩, ⟨178, true, (23783/62500)⟩, ⟨589, true, (387603/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [98, 116, 123, 66, 43, 2, 92], ⟨137, false, (21293/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [99, 117, 124, 67, 22, 61], ⟨457, true, (110797/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [100, 118, 125, 68, 21, 18], ⟨578, true, (40867/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [101, 119, 126, 69, 44, 39, 92], ⟨178, false, (247299/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [89, 69, 44, 74, 23, 53, 1], ⟨568, true, (133283/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [74, 110, 45, 128, 24, 0], ⟨578, true, (51141/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [101, 1, 32, 26, 128, 112, 11], ⟨169, true, (63547/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [102, 1, 25, 130, 59, 15], ⟨157, true, (25759/250000)⟩⟩]
def state97 : List Endpoint := [⟨157, true, (25759/250000)⟩, ⟨169, true, (63547/250000)⟩, ⟨578, true, (51141/250000)⟩, ⟨568, true, (133283/500000)⟩, ⟨178, false, (247299/500000)⟩, ⟨578, true, (40867/200000)⟩, ⟨457, true, (110797/1000000)⟩, ⟨137, false, (21293/40000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨157, true, (25759/250000)⟩, ⟨169, true, (63547/250000)⟩, ⟨578, true, (51141/250000)⟩, ⟨568, true, (133283/500000)⟩, ⟨178, false, (247299/500000)⟩, ⟨457, true, (110797/1000000)⟩, ⟨137, false, (21293/40000)⟩, ⟨237, false, (512309/1000000)⟩, ⟨134, false, (347113/500000)⟩, ⟨123, true, (116421/500000)⟩, ⟨146, true, (158223/1000000)⟩, ⟨59, true, (155303/1000000)⟩, ⟨189, true, (495263/1000000)⟩, ⟨178, true, (23783/62500)⟩, ⟨589, true, (387603/1000000)⟩, ⟨156, true, (344017/1000000)⟩, ⟨469, true, (304829/1000000)⟩, ⟨137, true, (403399/1000000)⟩, ⟨359, true, (203361/500000)⟩, ⟨349, false, (707469/1000000)⟩, ⟨259, true, (360011/1000000)⟩, ⟨247, true, (304829/1000000)⟩, ⟨78, true, (439411/1000000)⟩, ⟨56, true, (87617/250000)⟩, ⟨35, true, (374273/500000)⟩, ⟨235, false, (692427/1000000)⟩, ⟨234, true, (116421/500000)⟩, ⟨268, true, (176841/1000000)⟩, ⟨68, true, (136217/1000000)⟩, ⟨356, true, (215701/1000000)⟩, ⟨269, true, (11637/62500)⟩, ⟨47, true, (138527/1000000)⟩, ⟨346, true, (188373/1000000)⟩, ⟨379, true, (115213/1000000)⟩, ⟨689, true, (156071/1000000)⟩, ⟨136, true, (144113/1000000)⟩, ⟨279, true, (174011/1000000)⟩, ⟨128, true, (268191/1000000)⟩, ⟨357, true, (198509/1000000)⟩, ⟨167, true, (74401/500000)⟩, ⟨67, true, (41117/250000)⟩, ⟨14, true, (41047/250000)⟩, ⟨13, true, (69791/500000)⟩, ⟨389, true, (152409/1000000)⟩, ⟨358, true, (117109/1000000)⟩, ⟨38, true, (114927/1000000)⟩, ⟨15, true, (123307/1000000)⟩, ⟨28, true, (5397/40000)⟩, ⟨489, true, (185573/500000)⟩, ⟨148, true, (225179/500000)⟩, ⟨245, true, (14037/40000)⟩, ⟨237, true, (15503/40000)⟩, ⟨25, true, (217953/500000)⟩, ⟨236, true, (184091/1000000)⟩, ⟨367, true, (27621/250000)⟩, ⟨156, false, (471149/1000000)⟩, ⟨347, true, (6739/31250)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 25, 26, 28, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 56, 57, 59, 60, 61, 63, 65, 68, 69, 71, 72, 73, 76, 79, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [66, 2, 22, 93, 92, 77, 12], ⟨179, true, (33943/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [8, 55, 86, 54, 51, 85, 6], ⟨456, true, (83027/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [67, 18, 32, 91, 93, 84, 45], ⟨368, true, (1987/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 81, 39, 24, 94, 85, 46], ⟨378, true, (113813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [23, 82, 37, 60, 46, 45, 96], ⟨17, true, (27679/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [67, 6, 86, 40, 87, 54, 53], ⟨468, true, (10117/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [68, 7, 87, 41, 2, 19, 77], ⟨678, true, (140767/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [62, 46, 83, 7, 91, 90, 39], ⟨347, true, (217331/1000000)⟩⟩]
def state98 : List Endpoint := [⟨347, true, (217331/1000000)⟩, ⟨678, true, (140767/1000000)⟩, ⟨468, true, (10117/50000)⟩, ⟨17, true, (27679/250000)⟩, ⟨378, true, (113813/1000000)⟩, ⟨368, true, (1987/20000)⟩, ⟨456, true, (83027/500000)⟩, ⟨179, true, (33943/250000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [63, 47, 84, 8, 88, 57, 2], ⟨478, true, (3749/20000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [69, 82, 12, 24, 33, 51, 54], ⟨36, true, (194327/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [70, 83, 13, 25, 56, 76], ⟨56, false, (453551/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [71, 84, 14, 26, 71], ⟨156, false, (93071/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [72, 85, 15, 27, 26, 70], ⟨689, false, (136769/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [73, 26, 15, 13, 65, 108, 60], ⟨27, true, (51283/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [73, 85, 88, 16, 43, 11, 95], ⟨367, true, (13863/125000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [19, 8, 88, 54, 24, 66, 106], ⟨236, true, (188189/1000000)⟩⟩]
def state99 : List Endpoint := [⟨236, true, (188189/1000000)⟩, ⟨367, true, (13863/125000)⟩, ⟨27, true, (51283/200000)⟩, ⟨689, false, (136769/500000)⟩, ⟨156, false, (93071/200000)⟩, ⟨56, false, (453551/1000000)⟩, ⟨36, true, (194327/1000000)⟩, ⟨478, true, (3749/20000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 0, [2, 109, 102], ⟨25, true, (88483/200000)⟩⟩, ⟨.polynomial 118, [7, 40, 46], ⟨35, true, (47531/62500)⟩⟩, ⟨.polynomial 118, [85, 8, 41], ⟨356, false, (65057/200000)⟩⟩, ⟨.polynomial 78, [9, 59, 4], ⟨37, true, (469699/1000000)⟩⟩, ⟨.polynomial 79, [51, 113, 25], ⟨45, true, (85581/250000)⟩⟩, ⟨.polynomial 125, [44, 49, 24], ⟨58, true, (753251/1000000)⟩⟩, ⟨.polynomial 82, [6, 107, 7], ⟨237, true, (392093/1000000)⟩⟩, ⟨.polynomial 126, [7, 53, 104], ⟨239, true, (467381/1000000)⟩⟩]
def state100 : List Endpoint := [⟨239, true, (467381/1000000)⟩, ⟨237, true, (392093/1000000)⟩, ⟨58, true, (753251/1000000)⟩, ⟨45, true, (85581/250000)⟩, ⟨37, true, (469699/1000000)⟩, ⟨356, false, (65057/200000)⟩, ⟨35, true, (47531/62500)⟩, ⟨25, true, (88483/200000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def kept101 : List Endpoint := [⟨239, true, (467381/1000000)⟩, ⟨237, true, (392093/1000000)⟩, ⟨58, true, (753251/1000000)⟩, ⟨45, true, (85581/250000)⟩, ⟨37, true, (469699/1000000)⟩, ⟨356, false, (65057/200000)⟩, ⟨35, true, (47531/62500)⟩, ⟨25, true, (88483/200000)⟩, ⟨236, true, (188189/1000000)⟩, ⟨367, true, (13863/125000)⟩, ⟨689, false, (136769/500000)⟩, ⟨156, false, (93071/200000)⟩, ⟨56, false, (453551/1000000)⟩, ⟨36, true, (194327/1000000)⟩, ⟨478, true, (3749/20000)⟩, ⟨347, true, (217331/1000000)⟩, ⟨678, true, (140767/1000000)⟩, ⟨468, true, (10117/50000)⟩, ⟨17, true, (27679/250000)⟩, ⟨378, true, (113813/1000000)⟩, ⟨368, true, (1987/20000)⟩, ⟨456, true, (83027/500000)⟩, ⟨179, true, (33943/250000)⟩, ⟨157, true, (25759/250000)⟩, ⟨169, true, (63547/250000)⟩, ⟨568, true, (133283/500000)⟩, ⟨178, false, (247299/500000)⟩, ⟨457, true, (110797/1000000)⟩, ⟨137, false, (21293/40000)⟩, ⟨134, false, (347113/500000)⟩, ⟨123, true, (116421/500000)⟩, ⟨146, true, (158223/1000000)⟩, ⟨59, true, (155303/1000000)⟩, ⟨469, true, (304829/1000000)⟩, ⟨137, true, (403399/1000000)⟩, ⟨359, true, (203361/500000)⟩, ⟨259, true, (360011/1000000)⟩, ⟨56, true, (87617/250000)⟩, ⟨235, false, (692427/1000000)⟩, ⟨234, true, (116421/500000)⟩, ⟨268, true, (176841/1000000)⟩, ⟨379, true, (115213/1000000)⟩, ⟨689, true, (156071/1000000)⟩, ⟨136, true, (144113/1000000)⟩, ⟨128, true, (268191/1000000)⟩, ⟨357, true, (198509/1000000)⟩, ⟨167, true, (74401/500000)⟩, ⟨358, true, (117109/1000000)⟩, ⟨38, true, (114927/1000000)⟩, ⟨27, false, (197847/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked101 : references state100 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 35, 40, 41, 42, 44, 47, 49, 50, 51, 57, 58, 59, 61, 62, 63, 68, 69, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept101 := by decide +kernel

def steps101 : List Step := [⟨.polynomial 83, [80, 78, 21], ⟨245, true, (176027/500000)⟩⟩, ⟨.polynomial 84, [79, 41, 26], ⟨258, true, (536407/1000000)⟩⟩, ⟨.polynomial 141, [47, 36, 25], ⟨135, true, (44059/62500)⟩⟩, ⟨.polynomial 87, [46, 12, 49], ⟨137, true, (403819/1000000)⟩⟩, ⟨.polynomial 88, [47, 77, 28], ⟨139, true, (491301/1000000)⟩⟩, ⟨.polynomial 89, [32, 76, 28], ⟨145, true, (306833/1000000)⟩⟩, ⟨.polynomial 90, [37, 23, 71], ⟨148, true, (453563/1000000)⟩⟩, ⟨.polynomial 2, [78, 77, 29], ⟨149, true, (80443/250000)⟩⟩]
def state101 : List Endpoint := [⟨149, true, (80443/250000)⟩, ⟨148, true, (453563/1000000)⟩, ⟨145, true, (306833/1000000)⟩, ⟨139, true, (491301/1000000)⟩, ⟨137, true, (403819/1000000)⟩, ⟨135, true, (44059/62500)⟩, ⟨258, true, (536407/1000000)⟩, ⟨245, true, (176027/500000)⟩] ++ kept101
theorem checked101 : replayWithCorners facts clauses kept101 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.polynomial 91, [22, 78, 71], ⟨489, true, (7469/20000)⟩⟩, ⟨.polynomial 133, [32, 77, 55], ⟨156, true, (172419/500000)⟩⟩, ⟨.polynomial 142, [0, 35, 75], ⟨158, true, (176101/250000)⟩⟩, ⟨.polynomial 93, [76, 35, 53], ⟨189, true, (503259/1000000)⟩⟩, ⟨.polynomial 4, [99, 14, 19, 60, 71], ⟨28, true, (2779/20000)⟩⟩, ⟨.polynomial 119, [20, 96, 99, 45, 73], ⟨15, true, (62507/500000)⟩⟩, ⟨.polynomial 8, [101, 61, 20, 96, 52], ⟨38, true, (117871/1000000)⟩⟩, ⟨.polynomial 95, [45, 62, 97, 12, 53], ⟨138, true, (134061/1000000)⟩⟩]
def state102 : List Endpoint := [⟨138, true, (134061/1000000)⟩, ⟨38, true, (117871/1000000)⟩, ⟨15, true, (62507/500000)⟩, ⟨28, true, (2779/20000)⟩, ⟨189, true, (503259/1000000)⟩, ⟨158, true, (176101/250000)⟩, ⟨156, true, (172419/500000)⟩, ⟨489, true, (7469/20000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 96, [91, 0, 90, 13, 45], ⟨358, true, (29881/250000)⟩⟩, ⟨.polynomial 143, [0, 90, 52, 37, 22], ⟨389, true, (31679/200000)⟩⟩, ⟨.polynomial 98, [57, 11, 99, 92, 47], ⟨248, true, (13761/62500)⟩⟩, ⟨.polynomial 100, [22, 96, 103, 18, 80], ⟨457, true, (22203/200000)⟩⟩, ⟨.polynomial 101, [104, 18, 22, 97, 81], ⟨578, true, (206187/1000000)⟩⟩, ⟨.polynomial 135, [7, 0, 105, 10, 79], ⟨157, true, (10437/100000)⟩⟩, ⟨.polynomial 14, [106, 47, 24, 90, 34], ⟨578, true, (26139/125000)⟩⟩, ⟨.polynomial 136, [109, 18, 106, 53, 79], ⟨13, true, (143487/1000000)⟩⟩]
def state103 : List Endpoint := [⟨13, true, (143487/1000000)⟩, ⟨578, true, (26139/125000)⟩, ⟨157, true, (10437/100000)⟩, ⟨578, true, (206187/1000000)⟩, ⟨457, true, (22203/200000)⟩, ⟨248, true, (13761/62500)⟩, ⟨389, true, (31679/200000)⟩, ⟨358, true, (29881/250000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 103, [110, 16, 107, 105, 80], ⟨14, true, (164417/1000000)⟩⟩, ⟨.polynomial 130, [111, 13, 108, 69, 81], ⟨18, true, (152861/1000000)⟩⟩, ⟨.polynomial 120, [39, 94, 63, 35, 31], ⟨67, true, (21881/125000)⟩⟩, ⟨.polynomial 134, [70, 95, 36, 17, 32], ⟨167, true, (39693/250000)⟩⟩, ⟨.polynomial 114, [32, 105, 112, 29, 77], ⟨357, true, (202547/1000000)⟩⟩, ⟨.polynomial 121, [59, 113, 25, 36, 30, 15, 88], ⟨127, true, (71639/250000)⟩⟩, ⟨.polynomial 122, [60, 32, 14, 37, 112, 16, 89], ⟨128, true, (141553/500000)⟩⟩, ⟨.polynomial 128, [32, 63, 72, 38, 31, 115, 90], ⟨279, true, (7141/40000)⟩⟩]
def state104 : List Endpoint := [⟨279, true, (7141/40000)⟩, ⟨128, true, (141553/500000)⟩, ⟨127, true, (71639/250000)⟩, ⟨357, true, (202547/1000000)⟩, ⟨167, true, (39693/250000)⟩, ⟨67, true, (21881/125000)⟩, ⟨18, true, (152861/1000000)⟩, ⟨14, true, (164417/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 23, [97, 38, 52, 18, 16, 69, 90], ⟨136, true, (148783/1000000)⟩⟩, ⟨.polynomial 115, [53, 65, 15, 70, 106, 35, 92], ⟨689, true, (162047/1000000)⟩⟩, ⟨.polynomial 131, [53, 66, 97, 40, 16, 118, 92], ⟨379, true, (23583/200000)⟩⟩, ⟨.polynomial 144, [42, 44, 112, 48, 119, 43, 40], ⟨27, true, (260201/1000000)⟩⟩, ⟨.polynomial 137, [11, 104, 107, 73, 54, 57, 47], ⟨47, true, (28481/200000)⟩⟩, ⟨.polynomial 36, [74, 25, 104, 11, 69, 102, 89], ⟨69, true, (141509/500000)⟩⟩, ⟨.polynomial 37, [116, 26, 105, 7, 74, 103, 90], ⟨269, true, (96537/500000)⟩⟩, ⟨.polynomial 106, [107, 23, 48, 28, 10, 104, 65], ⟨356, true, (221241/1000000)⟩⟩]
def state105 : List Endpoint := [⟨356, true, (221241/1000000)⟩, ⟨269, true, (96537/500000)⟩, ⟨69, true, (141509/500000)⟩, ⟨47, true, (28481/200000)⟩, ⟨27, true, (260201/1000000)⟩, ⟨379, true, (23583/200000)⟩, ⟨689, true, (162047/1000000)⟩, ⟨136, true, (148783/1000000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def kept106 : List Endpoint := [⟨356, true, (221241/1000000)⟩, ⟨269, true, (96537/500000)⟩, ⟨69, true, (141509/500000)⟩, ⟨47, true, (28481/200000)⟩, ⟨27, true, (260201/1000000)⟩, ⟨379, true, (23583/200000)⟩, ⟨689, true, (162047/1000000)⟩, ⟨136, true, (148783/1000000)⟩, ⟨279, true, (7141/40000)⟩, ⟨128, true, (141553/500000)⟩, ⟨127, true, (71639/250000)⟩, ⟨167, true, (39693/250000)⟩, ⟨67, true, (21881/125000)⟩, ⟨18, true, (152861/1000000)⟩, ⟨14, true, (164417/1000000)⟩, ⟨13, true, (143487/1000000)⟩, ⟨578, true, (26139/125000)⟩, ⟨157, true, (10437/100000)⟩, ⟨457, true, (22203/200000)⟩, ⟨248, true, (13761/62500)⟩, ⟨389, true, (31679/200000)⟩, ⟨358, true, (29881/250000)⟩, ⟨138, true, (134061/1000000)⟩, ⟨38, true, (117871/1000000)⟩, ⟨15, true, (62507/500000)⟩, ⟨28, true, (2779/20000)⟩, ⟨156, true, (172419/500000)⟩, ⟨489, true, (7469/20000)⟩, ⟨148, true, (453563/1000000)⟩, ⟨145, true, (306833/1000000)⟩, ⟨139, true, (491301/1000000)⟩, ⟨245, true, (176027/500000)⟩, ⟨237, true, (392093/1000000)⟩, ⟨37, true, (469699/1000000)⟩, ⟨25, true, (88483/200000)⟩, ⟨236, true, (188189/1000000)⟩, ⟨367, true, (13863/125000)⟩, ⟨689, false, (136769/500000)⟩, ⟨156, false, (93071/200000)⟩, ⟨56, false, (453551/1000000)⟩, ⟨36, true, (194327/1000000)⟩, ⟨347, true, (217331/1000000)⟩, ⟨678, true, (140767/1000000)⟩, ⟨17, true, (27679/250000)⟩, ⟨368, true, (1987/20000)⟩, ⟨169, true, (63547/250000)⟩, ⟨568, true, (133283/500000)⟩, ⟨137, false, (21293/40000)⟩, ⟨134, false, (347113/500000)⟩, ⟨123, true, (116421/500000)⟩, ⟨469, true, (304829/1000000)⟩, ⟨56, true, (87617/250000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨23, false, (258252598649/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked106 : references state105 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 34, 35, 39, 41, 44, 47, 48, 49, 50, 51, 52, 53, 55, 56, 58, 60, 64, 65, 68, 69, 70, 73, 77, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126] = some kept106 := by decide +kernel

def steps106 : List Step := [⟨.polynomial 123, [29, 42, 28, 70, 74, 11, 54], ⟨467, true, (7587/62500)⟩⟩, ⟨.polynomial 132, [16, 43, 44, 45, 34, 68, 48], ⟨68, true, (28133/200000)⟩⟩, ⟨.polynomial 107, [51, 44, 12, 46, 34, 69, 49], ⟨268, true, (91777/500000)⟩⟩, ⟨.polynomial 108, [79, 4, 22, 78, 86, 53, 40], ⟨234, true, (244139/1000000)⟩⟩, ⟨.polynomial 116, [68, 38, 65], ⟨235, false, (342959/500000)⟩⟩, ⟨.polynomial 48, [9, 90, 84], ⟨25, true, (446201/1000000)⟩⟩, ⟨.polynomial 117, [46, 57, 6], ⟨35, true, (191509/250000)⟩⟩, ⟨.polynomial 49, [47, 19, 43], ⟨37, true, (480279/1000000)⟩⟩]
def state106 : List Endpoint := [⟨37, true, (480279/1000000)⟩, ⟨35, true, (191509/250000)⟩, ⟨25, true, (446201/1000000)⟩, ⟨235, false, (342959/500000)⟩, ⟨234, true, (244139/1000000)⟩, ⟨268, true, (91777/500000)⟩, ⟨68, true, (28133/200000)⟩, ⟨467, true, (7587/62500)⟩] ++ kept106
theorem checked106 : replayWithCorners facts clauses kept106 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 51, [11, 93, 26], ⟨45, true, (17321/50000)⟩⟩, ⟨.polynomial 53, [94, 21, 79], ⟨56, true, (45131/125000)⟩⟩, ⟨.polynomial 124, [0, 8, 56], ⟨58, true, (768279/1000000)⟩⟩, ⟨.polynomial 124, [1, 71, 9], ⟨568, false, (372917/1000000)⟩⟩, ⟨.polynomial 54, [24, 10, 54], ⟨78, true, (2853/6250)⟩⟩, ⟨.polynomial 145, [11, 15, 19], ⟨89, true, (58573/100000)⟩⟩, ⟨.polynomial 55, [49, 94, 14], ⟨235, true, (50243/100000)⟩⟩, ⟨.polynomial 146, [50, 16, 90], ⟨239, true, (474263/1000000)⟩⟩]
def state107 : List Endpoint := [⟨239, true, (474263/1000000)⟩, ⟨235, true, (50243/100000)⟩, ⟨89, true, (58573/100000)⟩, ⟨78, true, (2853/6250)⟩, ⟨568, false, (372917/1000000)⟩, ⟨58, true, (768279/1000000)⟩, ⟨56, true, (45131/125000)⟩, ⟨45, true, (17321/50000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def steps108 : List Step := [⟨.polynomial 57, [98, 94, 15], ⟨247, true, (4803/15625)⟩⟩, ⟨.polynomial 58, [97, 14, 63], ⟨258, true, (6789/12500)⟩⟩, ⟨.polynomial 109, [97, 26, 86], ⟨259, true, (14581/40000)⟩⟩, ⟨.polynomial 139, [67, 49, 74], ⟨349, false, (694929/1000000)⟩⟩, ⟨.polynomial 147, [20, 27, 46], ⟨135, true, (357431/500000)⟩⟩, ⟨.polynomial 62, [28, 57, 32], ⟨137, true, (418459/1000000)⟩⟩, ⟨.polynomial 110, [40, 95, 39], ⟨145, true, (61677/200000)⟩⟩, ⟨.polynomial 64, [22, 95, 89], ⟨469, true, (4803/15625)⟩⟩]
def state108 : List Endpoint := [⟨469, true, (4803/15625)⟩, ⟨145, true, (61677/200000)⟩, ⟨137, true, (418459/1000000)⟩, ⟨135, true, (357431/500000)⟩, ⟨349, false, (694929/1000000)⟩, ⟨259, true, (14581/40000)⟩, ⟨258, true, (6789/12500)⟩, ⟨247, true, (4803/15625)⟩] ++ state107
theorem checked108 : replayWithCorners facts clauses state107 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 66, [41, 94, 35], ⟨156, true, (178071/500000)⟩⟩, ⟨.polynomial 67, [0, 71, 92], ⟨158, true, (178927/250000)⟩⟩, ⟨.polynomial 68, [42, 94, 91], ⟨589, true, (49389/125000)⟩⟩, ⟨.polynomial 69, [38, 94, 69], ⟨178, true, (392539/1000000)⟩⟩, ⟨.polynomial 70, [95, 73, 34], ⟨189, true, (101847/200000)⟩⟩, ⟨.polynomial 112, [10, 92], ⟨59, true, (629/4000)⟩⟩, ⟨.polynomial 72, [6, 85], ⟨146, true, (79777/500000)⟩⟩, ⟨.polynomial 74, [27], ⟨123, true, (244139/1000000)⟩⟩]
def state109 : List Endpoint := [⟨123, true, (244139/1000000)⟩, ⟨146, true, (79777/500000)⟩, ⟨59, true, (629/4000)⟩, ⟨189, true, (101847/200000)⟩, ⟨178, true, (392539/1000000)⟩, ⟨589, true, (49389/125000)⟩, ⟨158, true, (178927/250000)⟩, ⟨156, true, (178071/500000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 75, [9], ⟨134, false, (138323/200000)⟩⟩, ⟨.polynomial 76, [12], ⟨345, false, (142569/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [97, 113, 119, 38, 98, 29], ⟨237, false, (507881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [98, 114, 120, 39, 28, 20], ⟨357, true, (202799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [99, 115, 121, 40, 51, 4, 93], ⟨137, false, (105979/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [100, 116, 122, 41, 28, 68], ⟨457, true, (11167/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [101, 117, 123, 42, 27, 20], ⟨578, true, (209663/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,8, true⟩, [102, 118, 124, 43, 52, 48, 93], ⟨178, false, (245723/500000)⟩⟩]
def state110 : List Endpoint := [⟨178, false, (245723/500000)⟩, ⟨578, true, (209663/1000000)⟩, ⟨457, true, (11167/100000)⟩, ⟨137, false, (105979/200000)⟩, ⟨357, true, (202799/1000000)⟩, ⟨237, false, (507881/1000000)⟩, ⟨345, false, (142569/500000)⟩, ⟨134, false, (138323/200000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def kept111 : List Endpoint := [⟨178, false, (245723/500000)⟩, ⟨578, true, (209663/1000000)⟩, ⟨457, true, (11167/100000)⟩, ⟨137, false, (105979/200000)⟩, ⟨357, true, (202799/1000000)⟩, ⟨237, false, (507881/1000000)⟩, ⟨345, false, (142569/500000)⟩, ⟨134, false, (138323/200000)⟩, ⟨123, true, (244139/1000000)⟩, ⟨146, true, (79777/500000)⟩, ⟨59, true, (629/4000)⟩, ⟨189, true, (101847/200000)⟩, ⟨178, true, (392539/1000000)⟩, ⟨589, true, (49389/125000)⟩, ⟨158, true, (178927/250000)⟩, ⟨156, true, (178071/500000)⟩, ⟨469, true, (4803/15625)⟩, ⟨137, true, (418459/1000000)⟩, ⟨349, false, (694929/1000000)⟩, ⟨247, true, (4803/15625)⟩, ⟨239, true, (474263/1000000)⟩, ⟨89, true, (58573/100000)⟩, ⟨78, true, (2853/6250)⟩, ⟨568, false, (372917/1000000)⟩, ⟨58, true, (768279/1000000)⟩, ⟨56, true, (45131/125000)⟩, ⟨37, true, (480279/1000000)⟩, ⟨35, true, (191509/250000)⟩, ⟨25, true, (446201/1000000)⟩, ⟨235, false, (342959/500000)⟩, ⟨234, true, (244139/1000000)⟩, ⟨68, true, (28133/200000)⟩, ⟨356, true, (221241/1000000)⟩, ⟨269, true, (96537/500000)⟩, ⟨47, true, (28481/200000)⟩, ⟨379, true, (23583/200000)⟩, ⟨689, true, (162047/1000000)⟩, ⟨136, true, (148783/1000000)⟩, ⟨279, true, (7141/40000)⟩, ⟨128, true, (141553/500000)⟩, ⟨167, true, (39693/250000)⟩, ⟨67, true, (21881/125000)⟩, ⟨18, true, (152861/1000000)⟩, ⟨14, true, (164417/1000000)⟩, ⟨13, true, (143487/1000000)⟩, ⟨389, true, (31679/200000)⟩, ⟨358, true, (29881/250000)⟩, ⟨138, true, (134061/1000000)⟩, ⟨38, true, (117871/1000000)⟩, ⟨15, true, (62507/500000)⟩, ⟨28, true, (2779/20000)⟩, ⟨489, true, (7469/20000)⟩, ⟨148, true, (453563/1000000)⟩, ⟨245, true, (176027/500000)⟩, ⟨237, true, (392093/1000000)⟩, ⟨236, true, (188189/1000000)⟩, ⟨367, true, (13863/125000)⟩, ⟨156, false, (93071/200000)⟩, ⟨56, false, (453551/1000000)⟩, ⟨36, true, (194327/1000000)⟩, ⟨347, true, (217331/1000000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked111 : references state110 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 38, 40, 41, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 60, 61, 62, 63, 64, 65, 67, 68, 71, 72, 75, 76, 78, 79, 80, 81, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept111 := by decide +kernel

def steps111 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,3, true⟩, [69, 32, 25, 59, 69], ⟨36, false, (287791/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,3, true⟩, [70, 5, 92, 27, 70], ⟨37, false, (574281/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [0, 58, 43, 61, 46, 5], ⟨136, false, (47667/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [1, 59, 44, 62, 27, 49, 4], ⟨568, true, (275311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,8, true⟩, [2, 60, 45, 63, 46, 51, 4], ⟨168, false, (176357/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [63, 81, 46, 96, 74, 4], ⟨37, false, (286137/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [64, 82, 47, 97, 30, 2], ⟨578, true, (106993/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [65, 83, 48, 98, 49, 70, 2], ⟨178, false, (491441/1000000)⟩⟩]
def state111 : List Endpoint := [⟨178, false, (491441/1000000)⟩, ⟨578, true, (106993/500000)⟩, ⟨37, false, (286137/500000)⟩, ⟨168, false, (176357/1000000)⟩, ⟨568, true, (275311/1000000)⟩, ⟨136, false, (47667/200000)⟩, ⟨37, false, (574281/1000000)⟩, ⟨36, false, (287791/1000000)⟩] ++ kept111
theorem checked111 : replayWithCorners facts clauses kept111 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,8, true⟩, [76, 4, 39, 33, 76], ⟨68, false, (238271/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [77, 5, 40, 34, 99, 86, 20], ⟨169, true, (132411/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [78, 3, 32, 101, 59, 24], ⟨157, true, (106687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [79, 4, 33, 102, 101, 88, 22], ⟨179, true, (68629/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [17, 68, 96, 67, 65, 95, 14], ⟨456, true, (167503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [80, 29, 46, 101, 106, 56, 103], ⟨16, true, (108847/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [81, 30, 47, 102, 103, 96, 59], ⟨368, true, (99989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [82, 93, 53, 34, 104, 97, 60], ⟨378, true, (116103/1000000)⟩⟩]
def state112 : List Endpoint := [⟨378, true, (116103/1000000)⟩, ⟨368, true, (99989/1000000)⟩, ⟨16, true, (108847/1000000)⟩, ⟨456, true, (167503/1000000)⟩, ⟨179, true, (68629/500000)⟩, ⟨157, true, (106687/1000000)⟩, ⟨169, true, (132411/500000)⟩, ⟨68, false, (238271/1000000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def steps113 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [34, 94, 51, 76, 60, 59, 106], ⟨17, true, (55937/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,9, true⟩, [35, 95, 52, 77, 37, 104], ⟨279, true, (90613/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [82, 8, 99, 55, 100, 70, 69], ⟨468, true, (205233/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [83, 9, 100, 56, 3, 31, 91], ⟨678, true, (143667/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [77, 60, 96, 9, 100, 72, 1], ⟨478, true, (47697/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [84, 94, 17, 36, 48, 65, 69], ⟨36, true, (199493/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [85, 95, 18, 37, 71, 90], ⟨56, false, (221201/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [86, 96, 19, 38, 86], ⟨156, false, (45661/100000)⟩⟩]
def state113 : List Endpoint := [⟨156, false, (45661/100000)⟩, ⟨56, false, (221201/500000)⟩, ⟨36, true, (199493/1000000)⟩, ⟨478, true, (47697/250000)⟩, ⟨678, true, (143667/1000000)⟩, ⟨468, true, (205233/1000000)⟩, ⟨279, true, (90613/500000)⟩, ⟨17, true, (55937/500000)⟩] ++ state112
theorem checked113 : replayWithCorners facts clauses state112 steps113 = some state113 := by
  decide +kernel

def kept114 : List Endpoint := [⟨156, false, (45661/100000)⟩, ⟨56, false, (221201/500000)⟩, ⟨36, true, (199493/1000000)⟩, ⟨478, true, (47697/250000)⟩, ⟨678, true, (143667/1000000)⟩, ⟨468, true, (205233/1000000)⟩, ⟨279, true, (90613/500000)⟩, ⟨17, true, (55937/500000)⟩, ⟨378, true, (116103/1000000)⟩, ⟨368, true, (99989/1000000)⟩, ⟨16, true, (108847/1000000)⟩, ⟨456, true, (167503/1000000)⟩, ⟨179, true, (68629/500000)⟩, ⟨157, true, (106687/1000000)⟩, ⟨169, true, (132411/500000)⟩, ⟨68, false, (238271/1000000)⟩, ⟨178, false, (491441/1000000)⟩, ⟨578, true, (106993/500000)⟩, ⟨37, false, (286137/500000)⟩, ⟨568, true, (275311/1000000)⟩, ⟨136, false, (47667/200000)⟩, ⟨457, true, (11167/100000)⟩, ⟨137, false, (105979/200000)⟩, ⟨357, true, (202799/1000000)⟩, ⟨345, false, (142569/500000)⟩, ⟨134, false, (138323/200000)⟩, ⟨123, true, (244139/1000000)⟩, ⟨146, true, (79777/500000)⟩, ⟨59, true, (629/4000)⟩, ⟨178, true, (392539/1000000)⟩, ⟨589, true, (49389/125000)⟩, ⟨156, true, (178071/500000)⟩, ⟨469, true, (4803/15625)⟩, ⟨137, true, (418459/1000000)⟩, ⟨247, true, (4803/15625)⟩, ⟨89, true, (58573/100000)⟩, ⟨568, false, (372917/1000000)⟩, ⟨56, true, (45131/125000)⟩, ⟨25, true, (446201/1000000)⟩, ⟨235, false, (342959/500000)⟩, ⟨234, true, (244139/1000000)⟩, ⟨68, true, (28133/200000)⟩, ⟨356, true, (221241/1000000)⟩, ⟨47, true, (28481/200000)⟩, ⟨379, true, (23583/200000)⟩, ⟨689, true, (162047/1000000)⟩, ⟨136, true, (148783/1000000)⟩, ⟨128, true, (141553/500000)⟩, ⟨167, true, (39693/250000)⟩, ⟨67, true, (21881/125000)⟩, ⟨358, true, (29881/250000)⟩, ⟨28, true, (2779/20000)⟩, ⟨237, true, (392093/1000000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (889301296453/2000000000000)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked114 : references state113 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 39, 40, 41, 43, 45, 47, 49, 52, 53, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 70, 74, 78, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept114 := by decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [55, 65, 19, 31, 30, 53], ⟨689, false, (10511/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [56, 30, 18, 14, 39, 85, 52], ⟨27, true, (267013/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [57, 31, 19, 15, 26, 27, 75], ⟨347, false, (396719/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 67, 69, 20, 45, 12, 75], ⟨367, true, (55881/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [20, 8, 69, 52, 30, 56, 84], ⟨236, true, (193783/1000000)⟩⟩, ⟨.polynomial 0, [3, 87, 81], ⟨25, true, (453013/1000000)⟩⟩, ⟨.polynomial 118, [8, 43, 48], ⟨35, true, (390891/500000)⟩⟩, ⟨.polynomial 118, [68, 9, 44], ⟨356, false, (309539/1000000)⟩⟩]
def state114 : List Endpoint := [⟨356, false, (309539/1000000)⟩, ⟨35, true, (390891/500000)⟩, ⟨25, true, (453013/1000000)⟩, ⟨236, true, (193783/1000000)⟩, ⟨367, true, (55881/500000)⟩, ⟨347, false, (396719/1000000)⟩, ⟨27, true, (267013/1000000)⟩, ⟨689, false, (10511/40000)⟩] ++ kept114
theorem checked114 : replayWithCorners facts clauses kept114 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.polynomial 78, [10, 57, 4], ⟨37, true, (486303/1000000)⟩⟩, ⟨.polynomial 79, [52, 91, 30], ⟨45, true, (13883/40000)⟩⟩, ⟨.polynomial 80, [11, 92, 78], ⟨67, false, (128201/500000)⟩⟩, ⟨.polynomial 125, [48, 52, 30], ⟨58, true, (12141/15625)⟩⟩, ⟨.polynomial 82, [7, 87, 8], ⟨237, true, (79709/200000)⟩⟩, ⟨.polynomial 83, [92, 90, 24], ⟨245, true, (353503/1000000)⟩⟩, ⟨.polynomial 85, [90, 20, 80], ⟨259, true, (183613/500000)⟩⟩, ⟨.polynomial 141, [38, 48, 28], ⟨135, true, (145589/200000)⟩⟩]
def state115 : List Endpoint := [⟨135, true, (145589/200000)⟩, ⟨259, true, (183613/500000)⟩, ⟨245, true, (353503/1000000)⟩, ⟨237, true, (79709/200000)⟩, ⟨58, true, (12141/15625)⟩, ⟨67, false, (128201/500000)⟩, ⟨45, true, (13883/40000)⟩, ⟨37, true, (486303/1000000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.polynomial 148, [39, 60, 82], ⟨359, true, (206857/500000)⟩⟩, ⟨.polynomial 87, [63, 13, 65], ⟨137, true, (419317/1000000)⟩⟩, ⟨.polynomial 88, [64, 90, 32], ⟨139, true, (101321/200000)⟩⟩, ⟨.polynomial 89, [40, 89, 32], ⟨145, true, (311357/1000000)⟩⟩, ⟨.polynomial 90, [47, 25, 85], ⟨148, true, (457787/1000000)⟩⟩, ⟨.polynomial 2, [91, 90, 33], ⟨149, true, (161629/500000)⟩⟩, ⟨.polynomial 91, [25, 91, 86], ⟨489, true, (94197/250000)⟩⟩, ⟨.polynomial 133, [36, 91, 71], ⟨156, true, (358459/1000000)⟩⟩]
def state116 : List Endpoint := [⟨156, true, (358459/1000000)⟩, ⟨489, true, (94197/250000)⟩, ⟨149, true, (161629/500000)⟩, ⟨148, true, (457787/1000000)⟩, ⟨145, true, (311357/1000000)⟩, ⟨139, true, (101321/200000)⟩, ⟨137, true, (419317/1000000)⟩, ⟨359, true, (206857/500000)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def steps117 : List Step := [⟨.polynomial 142, [0, 43, 89], ⟨158, true, (72677/100000)⟩⟩, ⟨.polynomial 93, [90, 39, 70], ⟨189, true, (519869/1000000)⟩⟩, ⟨.polynomial 119, [20, 107, 110, 54, 88], ⟨15, true, (63819/500000)⟩⟩, ⟨.polynomial 149, [20, 23, 29, 50, 45], ⟨356, true, (55843/250000)⟩⟩, ⟨.polynomial 95, [54, 78, 108, 12, 67], ⟨138, true, (3531/25000)⟩⟩, ⟨.polynomial 96, [103, 0, 102, 13, 54], ⟨358, true, (124417/1000000)⟩⟩, ⟨.polynomial 143, [0, 102, 13, 39, 22], ⟨389, true, (8551/50000)⟩⟩, ⟨.polynomial 100, [21, 107, 113, 17, 94], ⟨457, true, (56003/500000)⟩⟩]
def state117 : List Endpoint := [⟨457, true, (56003/500000)⟩, ⟨389, true, (8551/50000)⟩, ⟨358, true, (124417/1000000)⟩, ⟨138, true, (3531/25000)⟩, ⟨356, true, (55843/250000)⟩, ⟨15, true, (63819/500000)⟩, ⟨189, true, (519869/1000000)⟩, ⟨158, true, (72677/100000)⟩] ++ state116
theorem checked117 : replayWithCorners facts clauses state116 steps117 = some state117 := by
  decide +kernel

def kept118 : List Endpoint := [⟨457, true, (56003/500000)⟩, ⟨389, true, (8551/50000)⟩, ⟨358, true, (124417/1000000)⟩, ⟨138, true, (3531/25000)⟩, ⟨356, true, (55843/250000)⟩, ⟨15, true, (63819/500000)⟩, ⟨189, true, (519869/1000000)⟩, ⟨158, true, (72677/100000)⟩, ⟨156, true, (358459/1000000)⟩, ⟨489, true, (94197/250000)⟩, ⟨149, true, (161629/500000)⟩, ⟨148, true, (457787/1000000)⟩, ⟨145, true, (311357/1000000)⟩, ⟨139, true, (101321/200000)⟩, ⟨137, true, (419317/1000000)⟩, ⟨259, true, (183613/500000)⟩, ⟨237, true, (79709/200000)⟩, ⟨58, true, (12141/15625)⟩, ⟨67, false, (128201/500000)⟩, ⟨45, true, (13883/40000)⟩, ⟨37, true, (486303/1000000)⟩, ⟨356, false, (309539/1000000)⟩, ⟨35, true, (390891/500000)⟩, ⟨25, true, (453013/1000000)⟩, ⟨236, true, (193783/1000000)⟩, ⟨367, true, (55881/500000)⟩, ⟨347, false, (396719/1000000)⟩, ⟨689, false, (10511/40000)⟩, ⟨156, false, (45661/100000)⟩, ⟨56, false, (221201/500000)⟩, ⟨36, true, (199493/1000000)⟩, ⟨678, true, (143667/1000000)⟩, ⟨468, true, (205233/1000000)⟩, ⟨17, true, (55937/500000)⟩, ⟨378, true, (116103/1000000)⟩, ⟨368, true, (99989/1000000)⟩, ⟨16, true, (108847/1000000)⟩, ⟨169, true, (132411/500000)⟩, ⟨68, false, (238271/1000000)⟩, ⟨178, false, (491441/1000000)⟩, ⟨37, false, (286137/500000)⟩, ⟨568, true, (275311/1000000)⟩, ⟨136, false, (47667/200000)⟩, ⟨137, false, (105979/200000)⟩, ⟨123, true, (244139/1000000)⟩, ⟨146, true, (79777/500000)⟩, ⟨469, true, (4803/15625)⟩, ⟨247, true, (4803/15625)⟩, ⟨89, true, (58573/100000)⟩, ⟨568, false, (372917/1000000)⟩, ⟨56, true, (45131/125000)⟩, ⟨234, true, (244139/1000000)⟩, ⟨379, true, (23583/200000)⟩, ⟨136, true, (148783/1000000)⟩, ⟨128, true, (141553/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked118 : references state117 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 39, 40, 41, 42, 46, 47, 48, 50, 51, 52, 54, 58, 59, 64, 66, 67, 68, 69, 72, 76, 78, 79, 85, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept118 := by decide +kernel

def steps118 : List Step := [⟨.polynomial 150, [22, 71, 19, 2, 61], ⟨345, true, (132499/1000000)⟩⟩, ⟨.polynomial 151, [23, 69, 82, 5, 30], ⟨357, true, (211299/1000000)⟩⟩, ⟨.polynomial 14, [83, 43, 19, 70, 31], ⟨578, true, (221217/1000000)⟩⟩, ⟨.polynomial 136, [86, 16, 83, 47, 62], ⟨13, true, (74379/500000)⟩⟩, ⟨.polynomial 130, [87, 10, 84, 58, 63], ⟨18, true, (39777/250000)⟩⟩, ⟨.polynomial 120, [35, 73, 55, 30, 26], ⟨67, true, (23787/125000)⟩⟩, ⟨.polynomial 120, [36, 74, 56, 31, 24], ⟨356, true, (114867/500000)⟩⟩, ⟨.polynomial 152, [45, 35, 57, 72, 48], ⟨16, false, (273217/1000000)⟩⟩]
def state118 : List Endpoint := [⟨16, false, (273217/1000000)⟩, ⟨356, true, (114867/500000)⟩, ⟨67, true, (23787/125000)⟩, ⟨18, true, (39777/250000)⟩, ⟨13, true, (74379/500000)⟩, ⟨578, true, (221217/1000000)⟩, ⟨357, true, (211299/1000000)⟩, ⟨345, true, (132499/1000000)⟩] ++ kept118
theorem checked118 : replayWithCorners facts clauses kept118 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 134, [61, 76, 33, 16, 29], ⟨167, true, (87063/500000)⟩⟩, ⟨.polynomial 153, [2, 74, 44, 17, 58], ⟨136, true, (38351/250000)⟩⟩, ⟨.polynomial 154, [45, 77, 82, 51, 31], ⟨689, true, (4321/25000)⟩⟩, ⟨.polynomial 155, [92, 25, 44, 9, 51], ⟨157, true, (109449/1000000)⟩⟩, ⟨.polynomial 156, [32, 80, 93, 37, 30], ⟨357, true, (8677/40000)⟩⟩, ⟨.polynomial 157, [29, 82, 60, 65, 39], ⟨279, true, (23099/125000)⟩⟩, ⟨.polynomial 158, [58, 64, 4, 37, 38, 19, 76], ⟨126, true, (41921/200000)⟩⟩, ⟨.polynomial 121, [59, 96, 29, 38, 31, 20, 77], ⟨127, true, (1893/6250)⟩⟩]
def state119 : List Endpoint := [⟨127, true, (1893/6250)⟩, ⟨126, true, (41921/200000)⟩, ⟨279, true, (23099/125000)⟩, ⟨357, true, (8677/40000)⟩, ⟨157, true, (109449/1000000)⟩, ⟨689, true, (4321/25000)⟩, ⟨136, true, (38351/250000)⟩, ⟨167, true, (87063/500000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 122, [60, 33, 19, 39, 95, 21, 78], ⟨128, true, (38151/125000)⟩⟩, ⟨.polynomial 23, [82, 39, 52, 22, 20, 67, 78], ⟨136, true, (156023/1000000)⟩⟩, ⟨.polynomial 159, [54, 20, 83, 40, 13, 11, 76], ⟨68, true, (141137/1000000)⟩⟩, ⟨.polynomial 144, [42, 44, 94, 49, 100, 43, 40], ⟨27, true, (281723/1000000)⟩⟩, ⟨.polynomial 104, [31, 92, 29, 2, 30, 55, 75], ⟨346, true, (198157/1000000)⟩⟩, ⟨.polynomial 160, [71, 55, 2, 8, 38, 46, 61], ⟨568, true, (278497/1000000)⟩⟩, ⟨.polynomial 161, [73, 87, 95, 7, 101, 67, 64], ⟨248, true, (239313/1000000)⟩⟩, ⟨.polynomial 37, [99, 29, 90, 6, 38, 88, 79], ⟨269, true, (40647/200000)⟩⟩]
def state120 : List Endpoint := [⟨269, true, (40647/200000)⟩, ⟨248, true, (239313/1000000)⟩, ⟨568, true, (278497/1000000)⟩, ⟨346, true, (198157/1000000)⟩, ⟨27, true, (281723/1000000)⟩, ⟨68, true, (141137/1000000)⟩, ⟨136, true, (156023/1000000)⟩, ⟨128, true, (38151/125000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def kept121 : List Endpoint := [⟨269, true, (40647/200000)⟩, ⟨248, true, (239313/1000000)⟩, ⟨568, true, (278497/1000000)⟩, ⟨346, true, (198157/1000000)⟩, ⟨27, true, (281723/1000000)⟩, ⟨136, true, (156023/1000000)⟩, ⟨127, true, (1893/6250)⟩, ⟨279, true, (23099/125000)⟩, ⟨357, true, (8677/40000)⟩, ⟨157, true, (109449/1000000)⟩, ⟨689, true, (4321/25000)⟩, ⟨167, true, (87063/500000)⟩, ⟨16, false, (273217/1000000)⟩, ⟨67, true, (23787/125000)⟩, ⟨18, true, (39777/250000)⟩, ⟨13, true, (74379/500000)⟩, ⟨578, true, (221217/1000000)⟩, ⟨345, true, (132499/1000000)⟩, ⟨457, true, (56003/500000)⟩, ⟨389, true, (8551/50000)⟩, ⟨358, true, (124417/1000000)⟩, ⟨138, true, (3531/25000)⟩, ⟨15, true, (63819/500000)⟩, ⟨189, true, (519869/1000000)⟩, ⟨158, true, (72677/100000)⟩, ⟨156, true, (358459/1000000)⟩, ⟨489, true, (94197/250000)⟩, ⟨148, true, (457787/1000000)⟩, ⟨145, true, (311357/1000000)⟩, ⟨237, true, (79709/200000)⟩, ⟨67, false, (128201/500000)⟩, ⟨37, true, (486303/1000000)⟩, ⟨236, true, (193783/1000000)⟩, ⟨367, true, (55881/500000)⟩, ⟨689, false, (10511/40000)⟩, ⟨36, true, (199493/1000000)⟩, ⟨678, true, (143667/1000000)⟩, ⟨468, true, (205233/1000000)⟩, ⟨17, true, (55937/500000)⟩, ⟨368, true, (99989/1000000)⟩, ⟨169, true, (132411/500000)⟩, ⟨178, false, (491441/1000000)⟩, ⟨37, false, (286137/500000)⟩, ⟨137, false, (105979/200000)⟩, ⟨469, true, (4803/15625)⟩, ⟨89, true, (58573/100000)⟩, ⟨56, true, (45131/125000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked121 : references state120 [0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 35, 36, 40, 42, 44, 48, 49, 51, 54, 55, 56, 57, 59, 61, 63, 64, 67, 70, 72, 74, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept121 := by decide +kernel

def steps121 : List Step := [⟨.polynomial 106, [57, 21, 33, 24, 8, 54, 41], ⟨356, true, (116529/500000)⟩⟩, ⟨.polynomial 123, [29, 37, 28, 58, 61, 12, 48], ⟨467, true, (62733/500000)⟩⟩, ⟨.polynomial 132, [17, 38, 40, 41, 33, 56, 45], ⟨68, true, (146791/1000000)⟩⟩, ⟨.polynomial 108, [65, 3, 4, 64, 71, 47, 37], ⟨234, true, (132707/500000)⟩⟩, ⟨.polynomial 47, [50, 57, 61, 49, 74, 14, 34], ⟨589, true, (203049/500000)⟩⟩, ⟨.polynomial 162, [9, 47, 34], ⟨23, true, (53997/500000)⟩⟩, ⟨.polynomial 48, [10, 76, 70], ⟨25, true, (467723/1000000)⟩⟩, ⟨.polynomial 163, [42, 78, 10], ⟨34, true, (9813/20000)⟩⟩]
def state121 : List Endpoint := [⟨34, true, (9813/20000)⟩, ⟨25, true, (467723/1000000)⟩, ⟨23, true, (53997/500000)⟩, ⟨589, true, (203049/500000)⟩, ⟨234, true, (132707/500000)⟩, ⟨68, true, (146791/1000000)⟩, ⟨467, true, (62733/500000)⟩, ⟨356, true, (116529/500000)⟩] ++ kept121
theorem checked121 : replayWithCorners facts clauses kept121 steps121 = some state121 := by
  decide +kernel

def steps122 : List Step := [⟨.polynomial 117, [59, 43, 7], ⟨56, false, (437529/1000000)⟩⟩, ⟨.polynomial 138, [40, 79, 17], ⟨35, true, (199057/250000)⟩⟩, ⟨.polynomial 138, [61, 80, 18], ⟨37, false, (112031/200000)⟩⟩, ⟨.polynomial 49, [0, 24, 44], ⟨36, false, (258097/1000000)⟩⟩, ⟨.polynomial 49, [47, 25, 45], ⟨37, true, (501551/1000000)⟩⟩, ⟨.polynomial 52, [84, 10, 50], ⟨48, true, (13907/31250)⟩⟩, ⟨.polynomial 53, [84, 27, 71], ⟨56, true, (47037/125000)⟩⟩, ⟨.polynomial 124, [0, 65, 17], ⟨68, false, (219837/1000000)⟩⟩]
def state122 : List Endpoint := [⟨68, false, (219837/1000000)⟩, ⟨56, true, (47037/125000)⟩, ⟨48, true, (13907/31250)⟩, ⟨37, true, (501551/1000000)⟩, ⟨36, false, (258097/1000000)⟩, ⟨37, false, (112031/200000)⟩, ⟨35, true, (199057/250000)⟩, ⟨56, false, (437529/1000000)⟩] ++ state121
theorem checked122 : replayWithCorners facts clauses state121 steps122 = some state122 := by
  decide +kernel

def steps123 : List Step := [⟨.polynomial 124, [1, 13, 18], ⟨58, true, (50099/62500)⟩⟩, ⟨.polynomial 164, [29, 1, 71], ⟨18, false, (200027/500000)⟩⟩, ⟨.polynomial 54, [31, 15, 54], ⟨78, true, (240377/500000)⟩⟩, ⟨.polynomial 55, [51, 84, 18], ⟨235, true, (519841/1000000)⟩⟩, ⟨.polynomial 57, [87, 83, 18], ⟨247, true, (155733/500000)⟩⟩, ⟨.polynomial 165, [85, 27, 30], ⟨125, true, (505329/1000000)⟩⟩, ⟨.polynomial 109, [86, 29, 77], ⟨259, true, (46349/125000)⟩⟩, ⟨.polynomial 147, [22, 28, 48], ⟨135, true, (37377/50000)⟩⟩]
def state123 : List Endpoint := [⟨135, true, (37377/50000)⟩, ⟨259, true, (46349/125000)⟩, ⟨125, true, (505329/1000000)⟩, ⟨247, true, (155733/500000)⟩, ⟨235, true, (519841/1000000)⟩, ⟨78, true, (240377/500000)⟩, ⟨18, false, (200027/500000)⟩, ⟨58, true, (50099/62500)⟩] ++ state122
theorem checked123 : replayWithCorners facts clauses state122 steps123 = some state123 := by
  decide +kernel

def steps124 : List Step := [⟨.polynomial 166, [29, 85, 64], ⟨139, true, (102769/200000)⟩⟩, ⟨.polynomial 110, [43, 84, 34], ⟨145, true, (62891/200000)⟩⟩, ⟨.polynomial 66, [35, 83, 37], ⟨156, true, (15063/40000)⟩⟩, ⟨.polynomial 67, [74, 29, 81], ⟨156, false, (28339/62500)⟩⟩, ⟨.polynomial 67, [1, 30, 82], ⟨158, true, (93509/125000)⟩⟩, ⟨.polynomial 167, [76, 24, 52], ⟨159, true, (50523/500000)⟩⟩, ⟨.polynomial 69, [41, 84, 66], ⟨178, true, (410793/1000000)⟩⟩, ⟨.polynomial 70, [85, 71, 41], ⟨189, true, (265331/500000)⟩⟩]
def state124 : List Endpoint := [⟨189, true, (265331/500000)⟩, ⟨178, true, (410793/1000000)⟩, ⟨159, true, (50523/500000)⟩, ⟨158, true, (93509/125000)⟩, ⟨156, false, (28339/62500)⟩, ⟨156, true, (15063/40000)⟩, ⟨145, true, (62891/200000)⟩, ⟨139, true, (102769/200000)⟩] ++ state123
theorem checked124 : replayWithCorners facts clauses state123 steps124 = some state124 := by
  decide +kernel

def kept125 : List Endpoint := [⟨189, true, (265331/500000)⟩, ⟨178, true, (410793/1000000)⟩, ⟨159, true, (50523/500000)⟩, ⟨158, true, (93509/125000)⟩, ⟨156, false, (28339/62500)⟩, ⟨156, true, (15063/40000)⟩, ⟨145, true, (62891/200000)⟩, ⟨139, true, (102769/200000)⟩, ⟨135, true, (37377/50000)⟩, ⟨259, true, (46349/125000)⟩, ⟨125, true, (505329/1000000)⟩, ⟨247, true, (155733/500000)⟩, ⟨235, true, (519841/1000000)⟩, ⟨78, true, (240377/500000)⟩, ⟨18, false, (200027/500000)⟩, ⟨58, true, (50099/62500)⟩, ⟨56, true, (47037/125000)⟩, ⟨48, true, (13907/31250)⟩, ⟨37, true, (501551/1000000)⟩, ⟨36, false, (258097/1000000)⟩, ⟨37, false, (112031/200000)⟩, ⟨35, true, (199057/250000)⟩, ⟨56, false, (437529/1000000)⟩, ⟨34, true, (9813/20000)⟩, ⟨25, true, (467723/1000000)⟩, ⟨23, true, (53997/500000)⟩, ⟨234, true, (132707/500000)⟩, ⟨68, true, (146791/1000000)⟩, ⟨136, true, (156023/1000000)⟩, ⟨279, true, (23099/125000)⟩, ⟨357, true, (8677/40000)⟩, ⟨167, true, (87063/500000)⟩, ⟨16, false, (273217/1000000)⟩, ⟨67, true, (23787/125000)⟩, ⟨18, true, (39777/250000)⟩, ⟨13, true, (74379/500000)⟩, ⟨578, true, (221217/1000000)⟩, ⟨345, true, (132499/1000000)⟩, ⟨389, true, (8551/50000)⟩, ⟨358, true, (124417/1000000)⟩, ⟨138, true, (3531/25000)⟩, ⟨15, true, (63819/500000)⟩, ⟨489, true, (94197/250000)⟩, ⟨148, true, (457787/1000000)⟩, ⟨237, true, (79709/200000)⟩, ⟨367, true, (55881/500000)⟩, ⟨36, true, (199493/1000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (2733218627/3125000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨25, false, (290846920123/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked125 : references state124 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 37, 39, 40, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 58, 59, 61, 65, 67, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 93, 94, 98, 99, 100, 101, 102] = some kept125 := by decide +kernel

def steps125 : List Step := [⟨.polynomial 112, [9, 52], ⟨59, true, (159953/1000000)⟩⟩, ⟨.polynomial 168, [20, 33], ⟨13, false, (352147/1000000)⟩⟩, ⟨.polynomial 74, [28], ⟨123, true, (132707/500000)⟩⟩, ⟨.polynomial 75, [9], ⟨134, false, (137109/200000)⟩⟩, ⟨.polynomial 76, [41], ⟨135, false, (867501/1000000)⟩⟩, ⟨.polynomial 76, [13], ⟨345, false, (12623/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [57, 36, 71, 24, 57], ⟨357, false, (275529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,1, false⟩, [58, 37, 72, 25, 42, 2], ⟨137, false, (521407/1000000)⟩⟩]
def state125 : List Endpoint := [⟨137, false, (521407/1000000)⟩, ⟨357, false, (275529/1000000)⟩, ⟨345, false, (12623/50000)⟩, ⟨135, false, (867501/1000000)⟩, ⟨134, false, (137109/200000)⟩, ⟨123, true, (132707/500000)⟩, ⟨13, false, (352147/1000000)⟩, ⟨59, true, (159953/1000000)⟩] ++ kept125
theorem checked125 : replayWithCorners facts clauses kept125 steps125 = some state125 := by
  decide +kernel

def steps126 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,8, true⟩, [59, 38, 73, 26, 42, 48, 55], ⟨178, false, (476317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [29, 54, 42, 55, 30, 39], ⟨356, true, (118059/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [30, 55, 43, 56, 45, 2], ⟨136, false, (52641/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [31, 56, 44, 57, 26, 50, 47], ⟨568, true, (293999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,8, true⟩, [32, 57, 45, 58, 46, 52, 3], ⟨168, false, (139741/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [35, 69, 46, 78, 34, 3], ⟨357, true, (27429/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [36, 70, 47, 79, 29, 2], ⟨578, true, (116437/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,9, false⟩, [37, 71, 48, 80, 14, 70], ⟨579, true, (46651/500000)⟩⟩]
def state126 : List Endpoint := [⟨579, true, (46651/500000)⟩, ⟨578, true, (116437/500000)⟩, ⟨357, true, (27429/125000)⟩, ⟨168, false, (139741/1000000)⟩, ⟨568, true, (293999/1000000)⟩, ⟨136, false, (52641/250000)⟩, ⟨356, true, (118059/500000)⟩, ⟨178, false, (476317/1000000)⟩] ++ state125
theorem checked126 : replayWithCorners facts clauses state125 steps126 = some state126 := by
  decide +kernel

def steps127 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [38, 72, 49, 81, 50, 63, 3], ⟨178, false, (235059/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [67, 5, 44, 33, 81, 19, 17], ⟨169, true, (282647/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [68, 3, 31, 83, 59, 21], ⟨157, true, (113527/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [69, 4, 32, 84, 83, 21, 19], ⟨179, true, (143959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 77, 49, 31, 83, 80, 58], ⟨378, true, (120929/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [69, 3, 80, 49, 81, 64, 63], ⟨468, true, (209623/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [70, 4, 81, 50, 1, 23, 75], ⟨678, true, (148847/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [27, 54, 79, 4, 81, 66, 1], ⟨478, true, (197019/1000000)⟩⟩]
def state127 : List Endpoint := [⟨478, true, (197019/1000000)⟩, ⟨678, true, (148847/1000000)⟩, ⟨468, true, (209623/1000000)⟩, ⟨378, true, (120929/1000000)⟩, ⟨179, true, (143959/1000000)⟩, ⟨157, true, (113527/1000000)⟩, ⟨169, true, (282647/1000000)⟩, ⟨178, false, (235059/500000)⟩] ++ state126
theorem checked127 : replayWithCorners facts clauses state126 steps127 = some state127 := by
  decide +kernel

def kept128 : List Endpoint := [⟨478, true, (197019/1000000)⟩, ⟨678, true, (148847/1000000)⟩, ⟨468, true, (209623/1000000)⟩, ⟨179, true, (143959/1000000)⟩, ⟨157, true, (113527/1000000)⟩, ⟨169, true, (282647/1000000)⟩, ⟨178, false, (235059/500000)⟩, ⟨579, true, (46651/500000)⟩, ⟨578, true, (116437/500000)⟩, ⟨357, true, (27429/125000)⟩, ⟨568, true, (293999/1000000)⟩, ⟨136, false, (52641/250000)⟩, ⟨356, true, (118059/500000)⟩, ⟨357, false, (275529/1000000)⟩, ⟨345, false, (12623/50000)⟩, ⟨134, false, (137109/200000)⟩, ⟨123, true, (132707/500000)⟩, ⟨13, false, (352147/1000000)⟩, ⟨189, true, (265331/500000)⟩, ⟨178, true, (410793/1000000)⟩, ⟨158, true, (93509/125000)⟩, ⟨156, true, (15063/40000)⟩, ⟨139, true, (102769/200000)⟩, ⟨125, true, (505329/1000000)⟩, ⟨235, true, (519841/1000000)⟩, ⟨78, true, (240377/500000)⟩, ⟨18, false, (200027/500000)⟩, ⟨58, true, (50099/62500)⟩, ⟨56, true, (47037/125000)⟩, ⟨48, true, (13907/31250)⟩, ⟨36, false, (258097/1000000)⟩, ⟨35, true, (199057/250000)⟩, ⟨34, true, (9813/20000)⟩, ⟨25, true, (467723/1000000)⟩, ⟨23, true, (53997/500000)⟩, ⟨167, true, (87063/500000)⟩, ⟨148, true, (457787/1000000)⟩, ⟨237, true, (79709/200000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked128 : references state127 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 20, 21, 22, 24, 25, 27, 29, 31, 34, 36, 37, 38, 39, 40, 41, 43, 45, 47, 48, 49, 55, 67, 68, 71, 77, 78, 80, 81, 83, 84, 85, 86, 87, 88, 89] = some kept128 := by decide +kernel

def steps128 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [38, 19, 8, 4, 14, 15, 44], ⟨347, false, (362733/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [7, 2, 41, 36, 17, 38, 48], ⟨236, true, (6501/31250)⟩⟩]
def state128 : List Endpoint := [⟨236, true, (6501/31250)⟩, ⟨347, false, (362733/1000000)⟩] ++ kept128
theorem checked128 : replayWithCorners facts clauses kept128 steps128 = some state128 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-53997/500000),[])]
def factor1 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-467723/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-9813/20000),[])]
def factor3 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-199057/250000),[])]
def factor4 : Polynomial := [(-1,[2, 5]), (1,[0, 2]), ((352147/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-13907/31250),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-50099/62500),[])]
def factor7 : Polynomial := [(-1,[5, 10]), (1,[0, 10]), ((200027/500000),[])]
def factor8 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2]), (-1,[1]), ((-519841/1000000),[])]
def factor11 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor12 : Polynomial := [(1,[4, 5]), (-1,[1, 5]), (1,[1]), ((-505329/1000000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [((-37377/50000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor15 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((137109/200000),[])]
def factor16 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-102769/200000),[])]
def factor17 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-457787/1000000),[])]
def factor18 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-93509/125000),[])]
def factor19 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-265331/500000),[])]
def factor20 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-6501/31250),[])]
def factor21 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-209623/1000000),[])]
def factor22 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-282647/1000000),[])]
def factor23 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((52641/250000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-15063/40000),[])]
def factor25 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-79709/200000),[])]
def factor26 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-197019/1000000),[])]
def factor27 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-46651/500000),[])]
def factor28 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-143959/1000000),[])]
def factor29 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((362733/1000000),[])]
def factor30 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-113527/1000000),[])]
def factor31 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-118059/500000),[])]
def factor33 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-27429/125000),[])]
def factor34 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((275529/1000000),[])]
def factor35 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-47037/125000),[])]
def factor36 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((258097/1000000),[])]
def factor42 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-240377/500000),[])]
def factor43 : Polynomial := [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10]), ((-293999/1000000),[])]
def factor44 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-410793/1000000),[])]
def factor45 : Polynomial := [(1,[8, 11]), (-1,[8]), (-1,[4, 11]), (-1,[9, 10]), (1,[4, 9]), (1,[10]), ((-116437/500000),[])]
def factor46 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[5]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state128, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (53997/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((53997/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (467723/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((467723/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (9813/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((9813/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (199057/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((199057/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, false, (352147/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,1)) ≤ (((352147/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (13907/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((13907/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (50099/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((50099/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, false, (200027/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,1,8)) ≤ (((200027/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (519841/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((519841/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨125, true, (505329/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,1) true hs (by decide) (by decide +kernel)
    change (((505329/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (12623/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((12623/50000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (137109/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((137109/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (102769/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((102769/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (457787/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((457787/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (93509/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((93509/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (265331/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((265331/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (6501/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((6501/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (209623/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((209623/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (282647/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((282647/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, false, (52641/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,6)) ≤ (((52641/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (15063/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((15063/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (79709/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((79709/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (197019/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((197019/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (46651/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((46651/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (143959/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((143959/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, false, (362733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((362733/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (113527/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((113527/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (118059/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((118059/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (27429/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((27429/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (275529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((275529/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (47037/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((47037/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, false, (258097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,6)) ≤ (((258097/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (240377/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((240377/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨568, true, (293999/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,8) true hs (by decide) (by decide +kernel)
    change (((293999/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (410793/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((410793/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨578, true, (116437/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,8) true hs (by decide) (by decide +kernel)
    change (((116437/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((12797/62500),(697831/2000000)), ((2521/10000),(350239/1000000)), ((102507/125000),(173071/200000)), ((301259/500000),(369/500)), ((358131/500000),(2719/3125)), ((126999/250000),(22473/40000)), ((282501/500000),(594797/1000000)), ((378413/1000000),(79513/200000)), ((14861/31250),(321951/500000)), ((343237/500000),(806609/1000000)), ((926117/1000000),1), ((15049/100000),(9011/50000)), ((5191/20000),(346597/1000000)), ((914747/1000000),1)]

def box0 : Box := [((72953/500000),(697831/2000000)), ((2521/10000),(106787/250000)), ((15133/20000),(2719/3125)), ((570393/1000000),(841191/1000000)), ((135859/250000),(2719/3125)), ((126999/250000),(814319/1000000)), ((84023/250000),(664403/1000000)), ((145817/500000),(598669/1000000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((458799/500000),1), ((125369/1000000),(69121/250000)), ((64961/500000),(477311/1000000)), ((823381/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(72953/500000)⟩, ⟨1,1,true,(2521/10000)⟩, ⟨1,4,true,(135859/250000)⟩, ⟨2,3,true,(511813/1000000)⟩, ⟨3,2,true,(15133/20000)⟩, ⟨4,5,false,(814319/1000000)⟩, ⟨5,3,true,(570393/1000000)⟩, ⟨6,10,true,(458799/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((72953/500000),(697831/2000000)), ((2521/10000),(350239/1000000)), ((771941/1000000),(2719/3125)), ((570393/1000000),(841191/1000000)), ((68479/125000),(2719/3125)), ((126999/250000),(12264/15625)), ((84023/250000),(664403/1000000)), ((145817/500000),(598669/1000000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((458799/500000),1), ((15049/100000),(60633/250000)), ((72771/500000),(346597/1000000)), ((823381/1000000),1)]
def cutGroup1 : List Cut := [⟨6,11,false,(60633/250000)⟩, ⟨7,5,false,(12264/15625)⟩, ⟨8,12,true,(72771/500000)⟩, ⟨9,11,true,(15049/100000)⟩, ⟨10,1,false,(350239/1000000)⟩, ⟨10,2,true,(771941/1000000)⟩, ⟨11,12,false,(346597/1000000)⟩, ⟨12,4,true,(68479/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((72953/500000),(697831/2000000)), ((2521/10000),(350239/1000000)), ((771941/1000000),(173071/200000)), ((301259/500000),(369/500)), ((164701/250000),(2719/3125)), ((126999/250000),(847/1250)), ((84023/250000),(664403/1000000)), ((145817/500000),(598669/1000000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((461649/500000),1), ((15049/100000),(60633/250000)), ((867/5000),(346597/1000000)), ((898327/1000000),1)]
def cutGroup2 : List Cut := [⟨13,2,false,(173071/200000)⟩, ⟨13,10,true,(461649/500000)⟩, ⟨14,4,true,(164701/250000)⟩, ⟨15,3,false,(369/500)⟩, ⟨16,5,false,(847/1250)⟩, ⟨16,12,true,(867/5000)⟩, ⟨16,13,true,(898327/1000000)⟩, ⟨17,3,true,(301259/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((72953/500000),(697831/2000000)), ((2521/10000),(350239/1000000)), ((771941/1000000),(173071/200000)), ((301259/500000),(369/500)), ((358131/500000),(2719/3125)), ((126999/250000),(638471/1000000)), ((113897/250000),(643201/1000000)), ((13569/40000),(545659/1000000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((461649/500000),1), ((15049/100000),(213693/1000000)), ((867/5000),(346597/1000000)), ((914747/1000000),1)]
def cutGroup3 : List Cut := [⟨18,4,true,(358131/500000)⟩, ⟨18,11,false,(213693/1000000)⟩, ⟨19,5,false,(638471/1000000)⟩, ⟨19,13,true,(914747/1000000)⟩, ⟨20,7,true,(13569/40000)⟩, ⟨21,6,false,(643201/1000000)⟩, ⟨22,6,true,(113897/250000)⟩, ⟨23,7,false,(545659/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((72953/500000),(697831/2000000)), ((2521/10000),(350239/1000000)), ((771941/1000000),(173071/200000)), ((301259/500000),(369/500)), ((358131/500000),(2719/3125)), ((126999/250000),(638471/1000000)), ((113897/250000),(643201/1000000)), ((13569/40000),(118231/250000)), ((102139/250000),(669063/1000000)), ((162471/250000),(103057/125000)), ((461649/500000),1), ((15049/100000),(213693/1000000)), ((867/5000),(346597/1000000)), ((914747/1000000),1)]
def cutGroup4 : List Cut := [⟨24,7,false,(118231/250000)⟩, ⟨25,9,true,(162471/250000)⟩, ⟨26,8,false,(170623/250000)⟩, ⟨27,9,false,(866077/1000000)⟩, ⟨28,8,true,(342603/1000000)⟩, ⟨29,8,true,(102139/250000)⟩, ⟨30,9,false,(103057/125000)⟩, ⟨31,8,false,(669063/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((72953/500000),(697831/2000000)), ((2521/10000),(350239/1000000)), ((771941/1000000),(173071/200000)), ((301259/500000),(369/500)), ((358131/500000),(2719/3125)), ((126999/250000),(638471/1000000)), ((282501/500000),(4997/8000)), ((13569/40000),(79513/200000)), ((94787/200000),(649819/1000000)), ((162471/250000),(809763/1000000)), ((461649/500000),1), ((15049/100000),(213693/1000000)), ((867/5000),(346597/1000000)), ((914747/1000000),1)]
def cutGroup5 : List Cut := [⟨32,6,false,(39467/62500)⟩, ⟨33,8,false,(649819/1000000)⟩, ⟨34,8,true,(450507/1000000)⟩, ⟨35,6,true,(282501/500000)⟩, ⟨35,7,false,(79513/200000)⟩, ⟨36,8,true,(94787/200000)⟩, ⟨36,9,false,(809763/1000000)⟩, ⟨37,6,false,(4997/8000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((72953/500000),(697831/2000000)), ((2521/10000),(350239/1000000)), ((102507/125000),(173071/200000)), ((301259/500000),(369/500)), ((358131/500000),(2719/3125)), ((126999/250000),(22473/40000)), ((282501/500000),(594797/1000000)), ((378413/1000000),(79513/200000)), ((94787/200000),(649819/1000000)), ((162471/250000),(806609/1000000)), ((461649/500000),1), ((15049/100000),(9011/50000)), ((5191/20000),(346597/1000000)), ((914747/1000000),1)]
def cutGroup6 : List Cut := [⟨37,7,true,(342277/1000000)⟩, ⟨38,2,true,(102507/125000)⟩, ⟨38,6,false,(594797/1000000)⟩, ⟨38,12,true,(5191/20000)⟩, ⟨39,9,false,(806609/1000000)⟩, ⟨40,5,false,(22473/40000)⟩, ⟨40,7,true,(378413/1000000)⟩, ⟨40,11,false,(9011/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨41,0,true,(12797/62500)⟩, ⟨42,9,true,(130049/200000)⟩, ⟨43,10,true,(926117/1000000)⟩, ⟨44,9,true,(343237/500000)⟩, ⟨45,8,false,(321951/500000)⟩, ⟨46,8,true,(14861/31250)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state128, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  have hbox := refineBox_sound hbox hf cutCheck6
  have hbox := refineBox_sound hbox hf cutCheck7
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state128, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor47.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor47 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hkept84 := retain_endpoints hstate83 retainChecked84
  have hstate84 := replayWithCorners_sound hs hx hr hkept84 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hkept101 := retain_endpoints hstate100 retainChecked101
  have hstate101 := replayWithCorners_sound hs hx hr hkept101 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hkept106 := retain_endpoints hstate105 retainChecked106
  have hstate106 := replayWithCorners_sound hs hx hr hkept106 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hstate108 := replayWithCorners_sound hs hx hr hstate107 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hkept111 := retain_endpoints hstate110 retainChecked111
  have hstate111 := replayWithCorners_sound hs hx hr hkept111 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hstate113 := replayWithCorners_sound hs hx hr hstate112 checked113
  have hkept114 := retain_endpoints hstate113 retainChecked114
  have hstate114 := replayWithCorners_sound hs hx hr hkept114 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hstate117 := replayWithCorners_sound hs hx hr hstate116 checked117
  have hkept118 := retain_endpoints hstate117 retainChecked118
  have hstate118 := replayWithCorners_sound hs hx hr hkept118 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hkept121 := retain_endpoints hstate120 retainChecked121
  have hstate121 := replayWithCorners_sound hs hx hr hkept121 checked121
  have hstate122 := replayWithCorners_sound hs hx hr hstate121 checked122
  have hstate123 := replayWithCorners_sound hs hx hr hstate122 checked123
  have hstate124 := replayWithCorners_sound hs hx hr hstate123 checked124
  have hkept125 := retain_endpoints hstate124 retainChecked125
  have hstate125 := replayWithCorners_sound hs hx hr hkept125 checked125
  have hstate126 := replayWithCorners_sound hs hx hr hstate125 checked126
  have hstate127 := replayWithCorners_sound hs hx hr hstate126 checked127
  have hkept128 := retain_endpoints hstate127 retainChecked128
  have hstate128 := replayWithCorners_sound hs hx hr hkept128 checked128
  exact coordinate_false p hbox hs hstate128


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨0,(697831/2000000),true⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hbox := BoundsRpmmmmpmmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR
  have hbox := CoordinateCut.sound hbox hcut0 (by decide +kernel)
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmml
