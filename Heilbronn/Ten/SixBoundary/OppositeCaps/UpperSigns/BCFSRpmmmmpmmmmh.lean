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

/-! The scalar contradiction of the BC/FS route Rpmmmmpmmmmh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmmh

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

def splitBox : Box := [((697831/2000000),(286227/500000)), ((64961/500000),(106787/250000)), ((572903/1000000),(2719/3125)), ((126999/250000),(841191/1000000)), ((262203/500000),(2719/3125)), ((126999/250000),(841191/1000000)), ((84023/250000),(664403/1000000)), ((145817/500000),(598669/1000000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((373101/500000),1), ((125369/1000000),(69121/250000)), ((64961/500000),(477311/1000000)), ((823381/1000000),1)]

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
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((6492331979/125000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-35602265249/200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3220317279/80000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-51984455089/500000000000))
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
          [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((567661731317/1000000000000))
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

def seeds : List Endpoint := [⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨159, false, (45520087079/125000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨148, false, (357911/500000)⟩, ⟨145, false, (123001/250000)⟩, ⟨389, false, (137393539701/250000000000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨358, false, (110126411137/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨258, false, (205155483851/250000000000)⟩, ⟨125, false, (199934603003/250000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨124, false, (841191/1000000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨56, false, (264199355319/500000000000)⟩, ⟨49, false, (630416443279/1000000000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨14, false, (984551/2000000)⟩, ⟨45, false, (567661731317/1000000000000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨38, false, (40289189909/100000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨34, false, (2519614653/3125000000)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨25, false, (85088274391/125000000000)⟩, ⟨24, false, (171811118019/250000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (144975833311/1000000000000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20644893379/62500000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨27, true, (16465901857/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (369583556721/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (5,1,9) false (45520087079/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((45520087079/125000000000))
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
    cap_seed hs (3,8,9) true (137393539701/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((137393539701/250000000000))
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
    cap_seed hs (3,5,8) false (110126411137/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((110126411137/250000000000))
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
    cap_seed hs (2,5,1) true (199934603003/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((199934603003/250000000000))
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
    cap_seed hs (2,3,8) true (25580230559/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((25580230559/125000000000))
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
    cap_seed hs (0,8,9) true (1515571406923/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((1515571406923/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (660615499/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((660615499/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (264199355319/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((264199355319/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (630416443279/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((630416443279/1000000000000))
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
    cap_seed hs (0,4,1) true (984551/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((984551/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (567661731317/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((567661731317/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (1466073615961/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((1466073615961/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (40289189909/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((40289189909/100000000000))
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
    cap_seed hs (0,3,4) true (2519614653/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2519614653/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (227932005001/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((227932005001/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (85088274391/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((85088274391/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (171811118019/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((171811118019/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (105926601933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((105926601933/250000000000))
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
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (126999/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-126999/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,8) true (164874003549/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-164874003549/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (16465901857/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-16465901857/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (369583556721/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-369583556721/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,5,1,8⟩
def clause : Clause := [[(1,[25, 18]), (-1,[12, 58]), (-1,[28, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,6,8⟩
def clause : Clause := [[(1,[35, 568]), (-1,[56, 358]), (-1,[58, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(1,[136, 58]), (-1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 3 5 6 9
def clause : Clause := [[(1,[356, 89]), (-1,[569, 38]), (-1,[369, 58]), (-1,[359, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 6 4 1 8 9
def clause : Clause := [[(-1,[148, 369]), (1,[189, 346]), (-1,[489, 136]), (-1,[149, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 6 5 1 8 9
def clause : Clause := [[(-1,[158, 369]), (1,[189, 356]), (-1,[589, 136]), (-1,[159, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 9 5 1 6 8
def clause : Clause := [[(-1,[156, 389]), (-1,[168, 359]), (1,[568, 139]), (-1,[158, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 8 3 1 6 9
def clause : Clause := [[(-1,[136, 489]), (-1,[169, 348]), (-1,[369, 148]), (1,[139, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 5 8 0 4 1 6
def clause : Clause := [[(-1,[14, 568]), (1,[146, 58]), (-1,[16, 458]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (-1,[17, 458]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 8 0 3 5 6
def clause : Clause := [[(-1,[35, 168]), (-1,[356, 18]), (-1,[56, 138]), (1,[36, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 1 8 0 5 6 9
def clause : Clause := [[(-1,[56, 189]), (-1,[569, 18]), (1,[69, 158]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 1 8 2 5 6 9
def clause : Clause := [[(-1,[256, 189]), (-1,[569, 128]), (1,[269, 158]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(1,[356, 189]), (-1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(1,[135, 678]), (-1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (1,[178]), (-1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (1,7,8) 6
def clause : Clause := [[(1,[178]), (-1,[167]), (-1,[678]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (1,8,9) 6
def clause : Clause := [[(1,[189]), (-1,[168]), (-1,[689]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 6 5 1 8 9
def clause : Clause := [[(1,[158, 69]), (-1,[189, 56]), (-1,[589, 16]), (-1,[159, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 5 0 1 6 8
def clause : Clause := [[(-1,[16, 358]), (-1,[168, 35]), (1,[68, 135]), (-1,[18, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 1 9 0 5 6 8
def clause : Clause := [[(-1,[56, 189]), (-1,[568, 19]), (-1,[68, 159]), (1,[58, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(-1,[235, 168]), (1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(-1,[15, 578]), (-1,[57, 158]), (1,[58, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 7 5 1 8 9
def clause : Clause := [[(1,[158, 79]), (-1,[189, 57]), (-1,[589, 17]), (-1,[159, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 1 7 0 2 5 8
def clause : Clause := [[(-1,[25, 178]), (-1,[258, 17]), (1,[58, 127]), (-1,[28, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.supportPent (8,7,9,6,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C116

namespace C117
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 0 5 2 3 7 9
def clause : Clause := [[(-1,[237, 59]), (-1,[379, 25]), (1,[279, 35]), (-1,[239, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 6 7 4 5 1 8
def clause : Clause := [[(-1,[145, 678]), (1,[158, 467]), (-1,[148, 567]), (-1,[458, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 8 9 5 1 6 7
def clause : Clause := [[(-1,[156, 789]), (1,[167, 589]), (-1,[567, 189]), (-1,[157, 689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (-1,[56, 367]), (1,[67, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,5,1,7,8⟩
def clause : Clause := [[(-1,[156, 678]), (-1,[567, 168]), (1,[568, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 0 5 2 7 8 9
def clause : Clause := [[(-1,[278, 59]), (-1,[789, 25]), (-1,[289, 57]), (1,[279, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 1 8 3 5 6 7
def clause : Clause := [[(1,[356, 178]), (-1,[567, 138]), (-1,[367, 158]), (-1,[357, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨5,0,4,6,7⟩
def clause : Clause := [[(-1,[45, 567]), (1,[56, 457]), (-1,[57, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 6 8 2 3 1 7
def clause : Clause := [[(-1,[123, 678]), (1,[137, 268]), (-1,[127, 368]), (-1,[237, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(-1,[157, 678]), (-1,[567, 178]), (1,[578, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(-1,[57, 678]), (1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨8,2,3,4,7⟩
def clause : Clause := [[(-1,[238, 478]), (1,[248, 378]), (-1,[278, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(-1,[356, 168]), (1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (-1,[17, 578]), (1,[78, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 0 5 2 1 7 8
def clause : Clause := [[(1,[127, 58]), (-1,[178, 25]), (-1,[278, 15]), (-1,[128, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 6 8 0 3 1 7
def clause : Clause := [[(-1,[13, 678]), (1,[137, 68]), (-1,[17, 368]), (-1,[37, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.affine (5,1,8,9)
def clause : Clause := [[(1,[158]), (-1,[589]), (1,[159]), (-1,[189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by simpa [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C67.terms (by simpa [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C68.terms (by
      have h := p.upper_area.1
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C69.terms (by
      have h := p.upper_area.2
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,9,6,3) true (by decide +kernel) (by decide +kernel),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [99, 92, 78], ⟨25, true, (317727/1000000)⟩⟩, ⟨.polynomial 1, [71, 61, 51], ⟨349, true, (13239/40000)⟩⟩, ⟨.polynomial 2, [7, 56, 52], ⟨179, false, (76501/250000)⟩⟩, ⟨.polynomial 3, [105, 97, 103, 100, 35], ⟨13, true, (53761/500000)⟩⟩, ⟨.polynomial 4, [105, 91, 104, 99, 29], ⟨29, true, (122529/1000000)⟩⟩, ⟨.polynomial 5, [105, 96, 103, 99, 37], ⟨18, true, (117341/1000000)⟩⟩, ⟨.polynomial 6, [103, 93, 2, 96, 33], ⟨15, true, (12711/125000)⟩⟩, ⟨.polynomial 7, [109, 74, 104, 92, 26], ⟨38, true, (19777/200000)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (19777/200000)⟩, ⟨15, true, (12711/125000)⟩, ⟨18, true, (117341/1000000)⟩, ⟨29, true, (122529/1000000)⟩, ⟨13, true, (53761/500000)⟩, ⟨179, false, (76501/250000)⟩, ⟨349, true, (13239/40000)⟩, ⟨25, true, (317727/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [105, 77, 0, 80, 38], ⟨358, true, (95983/1000000)⟩⟩, ⟨.polynomial 9, [77, 70, 75, 74, 18], ⟨356, true, (67473/500000)⟩⟩, ⟨.polynomial 10, [81, 60, 8, 64, 15], ⟨347, true, (19823/125000)⟩⟩, ⟨.polynomial 11, [104, 2, 102, 1, 40], ⟨568, true, (69207/500000)⟩⟩, ⟨.polynomial 12, [5, 53, 103, 57, 15], ⟨59, true, (14079/125000)⟩⟩, ⟨.polynomial 13, [105, 1, 104, 57, 35], ⟨578, true, (146507/1000000)⟩⟩, ⟨.polynomial 14, [114, 66, 101, 98, 26], ⟨14, true, (77971/500000)⟩⟩, ⟨.polynomial 15, [9, 60, 102, 61, 15], ⟨15, true, (22369/200000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (22369/200000)⟩, ⟨14, true, (77971/500000)⟩, ⟨578, true, (146507/1000000)⟩, ⟨59, true, (14079/125000)⟩, ⟨568, true, (69207/500000)⟩, ⟨347, true, (19823/125000)⟩, ⟨356, true, (67473/500000)⟩, ⟨358, true, (95983/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [70, 51, 66, 55, 13], ⟨478, true, (113057/1000000)⟩⟩, ⟨.polynomial 17, [9, 73, 108, 86, 41], ⟨358, true, (25753/250000)⟩⟩, ⟨.polynomial 18, [109, 58, 12, 6, 21], ⟨68, true, (97929/1000000)⟩⟩, ⟨.polynomial 19, [104, 65, 95, 1, 32], ⟨138, true, (105717/1000000)⟩⟩, ⟨.polynomial 20, [89, 66, 0, 76, 26], ⟨358, true, (103899/1000000)⟩⟩, ⟨.polynomial 21, [16, 73, 108, 102, 44], ⟨129, true, (78303/500000)⟩⟩, ⟨.polynomial 22, [103, 57, 95, 72, 26], ⟨279, true, (68229/500000)⟩⟩, ⟨.polynomial 23, [107, 115, 77, 22, 105, 7, 49], ⟨127, true, (23781/125000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (23781/125000)⟩, ⟨279, true, (68229/500000)⟩, ⟨129, true, (78303/500000)⟩, ⟨358, true, (103899/1000000)⟩, ⟨138, true, (105717/1000000)⟩, ⟨68, true, (97929/1000000)⟩, ⟨358, true, (25753/250000)⟩, ⟨478, true, (113057/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [64, 121, 86, 8, 4, 117, 45], ⟨136, true, (12351/100000)⟩⟩, ⟨.polynomial 25, [68, 17, 86, 116, 91, 6, 45], ⟨356, true, (78817/500000)⟩⟩, ⟨.polynomial 26, [1, 103, 87, 106, 90, 105, 45], ⟨169, true, (30779/250000)⟩⟩, ⟨.polynomial 27, [12, 1, 116, 99, 123, 95, 56], ⟨146, true, (58159/500000)⟩⟩, ⟨.polynomial 28, [81, 89, 77, 3, 80, 90, 28], ⟨346, true, (127999/1000000)⟩⟩, ⟨.polynomial 29, [75, 90, 70, 4, 74, 91, 29], ⟨356, true, (159567/1000000)⟩⟩, ⟨.polynomial 30, [78, 89, 70, 96, 76, 91, 39], ⟨568, true, (173641/1000000)⟩⟩, ⟨.polynomial 31, [30, 85, 109, 16, 123, 115, 38], ⟨27, true, (185557/1000000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (185557/1000000)⟩, ⟨568, true, (173641/1000000)⟩, ⟨356, true, (159567/1000000)⟩, ⟨346, true, (127999/1000000)⟩, ⟨146, true, (58159/500000)⟩, ⟨169, true, (30779/250000)⟩, ⟨356, true, (78817/500000)⟩, ⟨136, true, (12351/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [125, 86, 76, 17, 124, 4, 39], ⟨67, true, (521/5000)⟩⟩, ⟨.polynomial 33, [8, 82, 6, 102, 94, 86, 42], ⟨468, true, (107159/1000000)⟩⟩, ⟨.polynomial 34, [19, 3, 123, 90, 130, 80, 55], ⟨146, true, (59289/500000)⟩⟩, ⟨.polynomial 35, [20, 21, 89, 126, 123, 91, 38], ⟨47, true, (5821/50000)⟩⟩, ⟨.polynomial 36, [133, 76, 6, 30, 129, 16, 39], ⟨36, true, (34173/250000)⟩⟩, ⟨.polynomial 37, [130, 74, 80, 31, 24, 77, 40], ⟨69, true, (73373/500000)⟩⟩, ⟨.polynomial 38, [117, 75, 81, 114, 115, 78, 41], ⟨269, true, (33959/250000)⟩⟩, ⟨.polynomial 39, [82, 19, 100, 85, 105, 79, 39], ⟨356, true, (3557/20000)⟩⟩]
def state4 : List Endpoint := [⟨356, true, (3557/20000)⟩, ⟨269, true, (33959/250000)⟩, ⟨69, true, (73373/500000)⟩, ⟨36, true, (34173/250000)⟩, ⟨47, true, (5821/50000)⟩, ⟨146, true, (59289/500000)⟩, ⟨468, true, (107159/1000000)⟩, ⟨67, true, (521/5000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨356, true, (3557/20000)⟩, ⟨269, true, (33959/250000)⟩, ⟨69, true, (73373/500000)⟩, ⟨36, true, (34173/250000)⟩, ⟨47, true, (5821/50000)⟩, ⟨146, true, (59289/500000)⟩, ⟨468, true, (107159/1000000)⟩, ⟨67, true, (521/5000)⟩, ⟨27, true, (185557/1000000)⟩, ⟨568, true, (173641/1000000)⟩, ⟨346, true, (127999/1000000)⟩, ⟨169, true, (30779/250000)⟩, ⟨136, true, (12351/100000)⟩, ⟨127, true, (23781/125000)⟩, ⟨279, true, (68229/500000)⟩, ⟨129, true, (78303/500000)⟩, ⟨358, true, (103899/1000000)⟩, ⟨138, true, (105717/1000000)⟩, ⟨478, true, (113057/1000000)⟩, ⟨15, true, (22369/200000)⟩, ⟨14, true, (77971/500000)⟩, ⟨578, true, (146507/1000000)⟩, ⟨347, true, (19823/125000)⟩, ⟨38, true, (19777/200000)⟩, ⟨13, true, (53761/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨159, false, (45520087079/125000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨148, false, (357911/500000)⟩, ⟨145, false, (123001/250000)⟩, ⟨389, false, (137393539701/250000000000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨358, false, (110126411137/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨258, false, (205155483851/250000000000)⟩, ⟨125, false, (199934603003/250000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨124, false, (841191/1000000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨56, false, (264199355319/500000000000)⟩, ⟨49, false, (630416443279/1000000000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨45, false, (567661731317/1000000000000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨38, false, (40289189909/100000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨34, false, (2519614653/3125000000)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨25, false, (85088274391/125000000000)⟩, ⟨24, false, (171811118019/250000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (369583556721/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 29, 32, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 82, 83, 84, 85, 86, 87, 90, 91, 92, 94, 95, 96, 97, 98, 101, 102, 103, 108, 109, 111, 112, 114, 115, 116, 118, 119, 121, 123, 124, 125, 126, 127, 128, 131, 132, 136, 137, 138, 140, 141, 142] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [91, 60, 71, 85, 15, 70, 40], ⟨167, true, (50429/500000)⟩⟩, ⟨.polynomial 41, [84, 0, 77, 80, 83, 66, 37], ⟨467, true, (99179/1000000)⟩⟩, ⟨.polynomial 42, [69, 81, 19, 67, 18, 1, 38], ⟨678, true, (48761/500000)⟩⟩, ⟨.polynomial 43, [102, 65, 22, 81, 27, 12, 39], ⟨68, true, (13449/125000)⟩⟩, ⟨.polynomial 44, [20, 6, 100, 81, 27, 68, 57], ⟨689, true, (123411/1000000)⟩⟩, ⟨.polynomial 45, [85, 64, 22, 68, 21, 66, 33], ⟨379, true, (6367/62500)⟩⟩, ⟨.polynomial 46, [14, 103, 93], ⟨25, true, (371557/1000000)⟩⟩, ⟨.polynomial 47, [11, 104, 82], ⟨45, true, (15121/50000)⟩⟩]
def state5 : List Endpoint := [⟨45, true, (15121/50000)⟩, ⟨25, true, (371557/1000000)⟩, ⟨379, true, (6367/62500)⟩, ⟨689, true, (123411/1000000)⟩, ⟨68, true, (13449/125000)⟩, ⟨678, true, (48761/500000)⟩, ⟨467, true, (99179/1000000)⟩, ⟨167, true, (50429/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [106, 4, 14], ⟨48, true, (307751/1000000)⟩⟩, ⟨.polynomial 49, [106, 16, 74], ⟨56, true, (1451/5000)⟩⟩, ⟨.polynomial 50, [17, 6, 7], ⟨78, true, (154657/500000)⟩⟩, ⟨.polynomial 51, [104, 99, 11], ⟨235, true, (7277/20000)⟩⟩, ⟨.polynomial 52, [99, 26, 75], ⟨259, true, (161229/500000)⟩⟩, ⟨.polynomial 53, [97, 14, 8], ⟨289, true, (352247/1000000)⟩⟩, ⟨.polynomial 54, [36, 8, 83], ⟨349, true, (22091/62500)⟩⟩, ⟨.polynomial 55, [27, 94, 14], ⟨137, true, (39671/125000)⟩⟩]
def state6 : List Endpoint := [⟨137, true, (39671/125000)⟩, ⟨349, true, (22091/62500)⟩, ⟨289, true, (352247/1000000)⟩, ⟨259, true, (161229/500000)⟩, ⟨235, true, (7277/20000)⟩, ⟨78, true, (154657/500000)⟩, ⟨56, true, (1451/5000)⟩, ⟨48, true, (307751/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [21, 22, 78], ⟨148, true, (318737/1000000)⟩⟩, ⟨.polynomial 57, [15, 86, 77], ⟨469, true, (285179/1000000)⟩⟩, ⟨.polynomial 58, [36, 87, 77], ⟨489, true, (299057/1000000)⟩⟩, ⟨.polynomial 59, [87, 84, 18], ⟨156, true, (143429/500000)⟩⟩, ⟨.polynomial 60, [48, 29, 82], ⟨156, false, (13957/25000)⟩⟩, ⟨.polynomial 61, [42, 84, 80], ⟨589, true, (332507/1000000)⟩⟩, ⟨.polynomial 62, [21, 84, 19], ⟨178, true, (14569/50000)⟩⟩, ⟨.polynomial 63, [85, 34, 18], ⟨189, true, (339527/1000000)⟩⟩]
def state7 : List Endpoint := [⟨189, true, (339527/1000000)⟩, ⟨178, true, (14569/50000)⟩, ⟨589, true, (332507/1000000)⟩, ⟨156, false, (13957/25000)⟩, ⟨156, true, (143429/500000)⟩, ⟨489, true, (299057/1000000)⟩, ⟨469, true, (285179/1000000)⟩, ⟨148, true, (318737/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [6, 54], ⟨146, true, (18503/125000)⟩⟩, ⟨.polynomial 65, [13, 67], ⟨234, true, (3927/31250)⟩⟩, ⟨.polynomial 66, [0], ⟨123, true, (3927/31250)⟩⟩, ⟨.polynomial 67, [46], ⟨13, true, (22369/200000)⟩⟩, ⟨.polynomial 68, [104], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 69, [109], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,3, true⟩, [86, 117, 127, 38, 88, 74], ⟨237, false, (297901/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [87, 118, 128, 39, 54, 123, 47], ⟨378, true, (3871/40000)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (3871/40000)⟩, ⟨237, false, (297901/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (22369/200000)⟩, ⟨123, true, (3927/31250)⟩, ⟨234, true, (3927/31250)⟩, ⟨146, true, (18503/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [86, 42, 130, 35, 127, 16, 104], ⟨167, true, (118879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [84, 110, 35, 36, 24, 114, 14], ⟨468, true, (158669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [85, 111, 36, 37, 130, 50, 12], ⟨568, true, (110697/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [86, 112, 37, 38, 24, 3, 94], ⟨678, true, (121199/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [86, 111, 133, 40, 130, 107, 102], ⟨179, true, (7717/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [84, 102, 44, 134, 136, 37], ⟨357, true, (19181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [85, 103, 45, 135, 29, 112, 4], ⟨478, true, (71177/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [86, 104, 46, 136, 135, 4], ⟨578, true, (20139/125000)⟩⟩]
def state9 : List Endpoint := [⟨578, true, (20139/125000)⟩, ⟨478, true, (71177/500000)⟩, ⟨357, true, (19181/125000)⟩, ⟨179, true, (7717/62500)⟩, ⟨678, true, (121199/1000000)⟩, ⟨568, true, (110697/500000)⟩, ⟨468, true, (158669/1000000)⟩, ⟨167, true, (118879/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨578, true, (20139/125000)⟩, ⟨478, true, (71177/500000)⟩, ⟨357, true, (19181/125000)⟩, ⟨179, true, (7717/62500)⟩, ⟨678, true, (121199/1000000)⟩, ⟨568, true, (110697/500000)⟩, ⟨167, true, (118879/1000000)⟩, ⟨237, false, (297901/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (22369/200000)⟩, ⟨123, true, (3927/31250)⟩, ⟨146, true, (18503/125000)⟩, ⟨189, true, (339527/1000000)⟩, ⟨178, true, (14569/50000)⟩, ⟨589, true, (332507/1000000)⟩, ⟨156, false, (13957/25000)⟩, ⟨156, true, (143429/500000)⟩, ⟨489, true, (299057/1000000)⟩, ⟨469, true, (285179/1000000)⟩, ⟨148, true, (318737/1000000)⟩, ⟨349, true, (22091/62500)⟩, ⟨289, true, (352247/1000000)⟩, ⟨259, true, (161229/500000)⟩, ⟨235, true, (7277/20000)⟩, ⟨78, true, (154657/500000)⟩, ⟨56, true, (1451/5000)⟩, ⟨45, true, (15121/50000)⟩, ⟨25, true, (371557/1000000)⟩, ⟨379, true, (6367/62500)⟩, ⟨689, true, (123411/1000000)⟩, ⟨68, true, (13449/125000)⟩, ⟨467, true, (99179/1000000)⟩, ⟨356, true, (3557/20000)⟩, ⟨67, true, (521/5000)⟩, ⟨136, true, (12351/100000)⟩, ⟨127, true, (23781/125000)⟩, ⟨129, true, (78303/500000)⟩, ⟨358, true, (103899/1000000)⟩, ⟨138, true, (105717/1000000)⟩, ⟨15, true, (22369/200000)⟩, ⟨14, true, (77971/500000)⟩, ⟨38, true, (19777/200000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨159, false, (45520087079/125000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨148, false, (357911/500000)⟩, ⟨145, false, (123001/250000)⟩, ⟨389, false, (137393539701/250000000000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨358, false, (110126411137/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨258, false, (205155483851/250000000000)⟩, ⟨125, false, (199934603003/250000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨124, false, (841191/1000000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨49, false, (630416443279/1000000000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨45, false, (567661731317/1000000000000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨38, false, (40289189909/100000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨25, false, (85088274391/125000000000)⟩, ⟨24, false, (171811118019/250000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (369583556721/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 38, 40, 47, 52, 53, 55, 56, 57, 59, 60, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 109, 112, 113, 114, 115, 117, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 134, 136, 137, 138, 139, 140, 141, 142, 143] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [64, 5, 31, 26, 101, 81, 13], ⟨169, true, (88803/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [65, 1, 26, 104, 65], ⟨78, false, (147869/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [66, 2, 27, 105, 42, 84], ⟨157, true, (48819/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [1, 7, 34, 37, 30, 90, 89], ⟨456, true, (16989/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [64, 0, 100, 102, 111, 45, 44], ⟨16, true, (104357/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [65, 1, 101, 103, 102, 28], ⟨269, true, (141157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [66, 2, 102, 104, 106, 96, 44], ⟨368, true, (94513/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [64, 4, 43, 102, 107, 45, 46], ⟨378, true, (97071/1000000)⟩⟩]
def state10 : List Endpoint := [⟨378, true, (97071/1000000)⟩, ⟨368, true, (94513/1000000)⟩, ⟨269, true, (141157/1000000)⟩, ⟨16, true, (104357/1000000)⟩, ⟨456, true, (16989/125000)⟩, ⟨157, true, (48819/500000)⟩, ⟨78, false, (147869/250000)⟩, ⟨169, true, (88803/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [60, 7, 96, 43, 99, 29], ⟨346, true, (135557/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [61, 8, 97, 44, 99, 29, 27], ⟨468, true, (162261/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [62, 9, 98, 45, 48, 92, 25], ⟨568, true, (28481/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [63, 10, 99, 46, 3, 25, 86], ⟨678, true, (121591/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [62, 9, 96, 99, 120, 40, 119], ⟨27, true, (200541/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 10, 97, 100, 117, 39, 8], ⟨67, true, (66211/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,9, true⟩, [63, 91, 4, 26, 62, 61], ⟨469, false, (538183/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [0, 91, 98, 47, 56, 10, 116], ⟨17, true, (105839/1000000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (105839/1000000)⟩, ⟨469, false, (538183/1000000)⟩, ⟨67, true, (66211/500000)⟩, ⟨27, true, (200541/1000000)⟩, ⟨678, true, (121591/1000000)⟩, ⟨568, true, (28481/125000)⟩, ⟨468, true, (162261/1000000)⟩, ⟨346, true, (135557/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [63, 91, 99, 17, 115, 110, 53], ⟨127, true, (53541/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [64, 92, 100, 18, 114, 39], ⟨279, true, (14673/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [34, 24, 98, 15, 110, 109, 9], ⟨347, true, (96943/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [65, 96, 8, 36, 124, 29, 61], ⟨36, true, (42389/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [66, 97, 9, 37, 60, 84], ⟨56, false, (485809/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [67, 98, 10, 38, 45, 32, 121], ⟨236, true, (132557/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [68, 99, 11, 39, 30, 31, 112], ⟨346, false, (195577/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 4,9, true⟩, [69, 100, 12, 40, 108, 71, 70], ⟨469, false, (265309/500000)⟩⟩]
def state12 : List Endpoint := [⟨469, false, (265309/500000)⟩, ⟨346, false, (195577/500000)⟩, ⟨236, true, (132557/1000000)⟩, ⟨56, false, (485809/1000000)⟩, ⟨36, true, (42389/250000)⟩, ⟨347, true, (96943/500000)⟩, ⟨279, true, (14673/100000)⟩, ⟨127, true, (53541/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨469, false, (265309/500000)⟩, ⟨346, false, (195577/500000)⟩, ⟨236, true, (132557/1000000)⟩, ⟨56, false, (485809/1000000)⟩, ⟨36, true, (42389/250000)⟩, ⟨347, true, (96943/500000)⟩, ⟨279, true, (14673/100000)⟩, ⟨127, true, (53541/250000)⟩, ⟨17, true, (105839/1000000)⟩, ⟨67, true, (66211/500000)⟩, ⟨27, true, (200541/1000000)⟩, ⟨678, true, (121591/1000000)⟩, ⟨568, true, (28481/125000)⟩, ⟨468, true, (162261/1000000)⟩, ⟨368, true, (94513/1000000)⟩, ⟨269, true, (141157/1000000)⟩, ⟨16, true, (104357/1000000)⟩, ⟨157, true, (48819/500000)⟩, ⟨169, true, (88803/500000)⟩, ⟨578, true, (20139/125000)⟩, ⟨357, true, (19181/125000)⟩, ⟨179, true, (7717/62500)⟩, ⟨167, true, (118879/1000000)⟩, ⟨237, false, (297901/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (22369/200000)⟩, ⟨146, true, (18503/125000)⟩, ⟨589, true, (332507/1000000)⟩, ⟨156, true, (143429/500000)⟩, ⟨489, true, (299057/1000000)⟩, ⟨469, true, (285179/1000000)⟩, ⟨379, true, (6367/62500)⟩, ⟨689, true, (123411/1000000)⟩, ⟨356, true, (3557/20000)⟩, ⟨129, true, (78303/500000)⟩, ⟨138, true, (105717/1000000)⟩, ⟨15, true, (22369/200000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨159, false, (45520087079/125000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨389, false, (137393539701/250000000000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨358, false, (110126411137/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨258, false, (205155483851/250000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨124, false, (841191/1000000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨49, false, (630416443279/1000000000000)⟩, ⟨48, false, (357911/500000)⟩, ⟨45, false, (567661731317/1000000000000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨38, false, (40289189909/100000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨25, false, (85088274391/125000000000)⟩, ⟨24, false, (171811118019/250000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (369583556721/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 17, 18, 19, 21, 23, 24, 26, 27, 30, 31, 32, 33, 34, 36, 39, 41, 42, 43, 53, 54, 57, 61, 63, 64, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [41, 70, 12, 29, 41], ⟨156, false, (504073/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,9, true⟩, [42, 71, 13, 30, 41, 40], ⟨569, false, (255091/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [43, 72, 14, 31, 30, 40], ⟨689, false, (65299/200000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [1, 72, 74, 76, 81, 16, 33], ⟨478, true, (143187/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 72, 75, 23, 38, 18, 84], ⟨367, true, (52491/500000)⟩⟩, ⟨.polynomial 0, [15, 100, 92], ⟨25, true, (386541/1000000)⟩⟩, ⟨.polynomial 70, [101, 15, 79], ⟨56, true, (159211/500000)⟩⟩, ⟨.polynomial 71, [9, 95, 41], ⟨235, true, (403407/1000000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (403407/1000000)⟩, ⟨56, true, (159211/500000)⟩, ⟨25, true, (386541/1000000)⟩, ⟨367, true, (52491/500000)⟩, ⟨478, true, (143187/1000000)⟩, ⟨689, false, (65299/200000)⟩, ⟨569, false, (255091/500000)⟩, ⟨156, false, (504073/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [10, 93, 3], ⟨237, true, (330539/1000000)⟩⟩, ⟨.polynomial 73, [11, 24, 89], ⟨239, true, (183357/500000)⟩⟩, ⟨.polynomial 74, [97, 17, 27], ⟨125, true, (202401/500000)⟩⟩, ⟨.polynomial 75, [98, 17, 82], ⟨259, true, (33273/100000)⟩⟩, ⟨.polynomial 1, [17, 44, 88], ⟨349, true, (194379/500000)⟩⟩, ⟨.polynomial 76, [33, 45, 84], ⟨359, true, (2177/6250)⟩⟩, ⟨.polynomial 77, [93, 91, 31], ⟨145, true, (141819/500000)⟩⟩, ⟨.polynomial 78, [42, 28, 85], ⟨148, true, (80657/200000)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (80657/200000)⟩, ⟨145, true, (141819/500000)⟩, ⟨359, true, (2177/6250)⟩, ⟨349, true, (194379/500000)⟩, ⟨259, true, (33273/100000)⟩, ⟨125, true, (202401/500000)⟩, ⟨239, true, (183357/500000)⟩, ⟨237, true, (330539/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 2, [93, 92, 37], ⟨149, true, (9671/31250)⟩⟩, ⟨.polynomial 79, [13, 93, 85], ⟨489, true, (329187/1000000)⟩⟩, ⟨.polynomial 80, [35, 91, 40], ⟨156, true, (309517/1000000)⟩⟩, ⟨.polynomial 81, [38, 90, 87], ⟨589, true, (43389/125000)⟩⟩, ⟨.polynomial 82, [42, 90, 31], ⟨178, true, (33347/100000)⟩⟩, ⟨.polynomial 83, [91, 39, 54], ⟨189, true, (394017/1000000)⟩⟩, ⟨.polynomial 5, [121, 116, 120, 59, 87], ⟨18, true, (60953/500000)⟩⟩, ⟨.polynomial 84, [123, 58, 122, 112, 75], ⟨29, true, (36383/250000)⟩⟩]
def state15 : List Endpoint := [⟨29, true, (36383/250000)⟩, ⟨18, true, (60953/500000)⟩, ⟨189, true, (394017/1000000)⟩, ⟨178, true, (33347/100000)⟩, ⟨589, true, (43389/125000)⟩, ⟨156, true, (309517/1000000)⟩, ⟨489, true, (329187/1000000)⟩, ⟨149, true, (9671/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 85, [125, 105, 50, 16, 87], ⟨123, true, (25207/200000)⟩⟩, ⟨.polynomial 86, [117, 12, 15, 107, 70], ⟨234, true, (63921/500000)⟩⟩, ⟨.polynomial 87, [110, 62, 108, 107, 51], ⟨358, true, (54283/500000)⟩⟩, ⟨.polynomial 88, [109, 107, 14, 41, 28], ⟨389, true, (23209/200000)⟩⟩, ⟨.polynomial 89, [2, 12, 119, 110, 53], ⟨248, true, (17129/125000)⟩⟩, ⟨.polynomial 13, [124, 41, 123, 102, 32], ⟨578, true, (22059/125000)⟩⟩, ⟨.polynomial 14, [129, 13, 123, 121, 79], ⟨14, true, (8099/50000)⟩⟩, ⟨.polynomial 15, [8, 105, 124, 106, 69], ⟨15, true, (56237/500000)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (56237/500000)⟩, ⟨14, true, (8099/50000)⟩, ⟨578, true, (22059/125000)⟩, ⟨248, true, (17129/125000)⟩, ⟨389, true, (23209/200000)⟩, ⟨358, true, (54283/500000)⟩, ⟨234, true, (63921/500000)⟩, ⟨123, true, (25207/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 90, [130, 5, 126, 124, 82], ⟨38, true, (50231/500000)⟩⟩, ⟨.polynomial 18, [127, 103, 10, 45, 74], ⟨68, true, (111911/1000000)⟩⟩, ⟨.polynomial 19, [126, 109, 120, 7, 84], ⟨138, true, (107177/1000000)⟩⟩, ⟨.polynomial 21, [11, 18, 128, 124, 93], ⟨129, true, (173821/1000000)⟩⟩, ⟨.polynomial 24, [106, 133, 50, 4, 1, 29, 93], ⟨136, true, (64629/500000)⟩⟩, ⟨.polynomial 91, [15, 30, 17, 53, 111, 3, 78], ⟨69, true, (10431/50000)⟩⟩, ⟨.polynomial 92, [54, 11, 108, 135, 15, 72, 86], ⟨68, true, (112119/1000000)⟩⟩, ⟨.polynomial 28, [23, 119, 21, 2, 22, 53, 77], ⟨346, true, (8101/50000)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (8101/50000)⟩, ⟨68, true, (112119/1000000)⟩, ⟨69, true, (10431/50000)⟩, ⟨136, true, (64629/500000)⟩, ⟨129, true, (173821/1000000)⟩, ⟨138, true, (107177/1000000)⟩, ⟨68, true, (111911/1000000)⟩, ⟨38, true, (50231/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨346, true, (8101/50000)⟩, ⟨68, true, (112119/1000000)⟩, ⟨69, true, (10431/50000)⟩, ⟨136, true, (64629/500000)⟩, ⟨129, true, (173821/1000000)⟩, ⟨138, true, (107177/1000000)⟩, ⟨38, true, (50231/500000)⟩, ⟨15, true, (56237/500000)⟩, ⟨14, true, (8099/50000)⟩, ⟨578, true, (22059/125000)⟩, ⟨248, true, (17129/125000)⟩, ⟨389, true, (23209/200000)⟩, ⟨358, true, (54283/500000)⟩, ⟨123, true, (25207/200000)⟩, ⟨18, true, (60953/500000)⟩, ⟨189, true, (394017/1000000)⟩, ⟨178, true, (33347/100000)⟩, ⟨156, true, (309517/1000000)⟩, ⟨489, true, (329187/1000000)⟩, ⟨149, true, (9671/31250)⟩, ⟨148, true, (80657/200000)⟩, ⟨145, true, (141819/500000)⟩, ⟨359, true, (2177/6250)⟩, ⟨259, true, (33273/100000)⟩, ⟨125, true, (202401/500000)⟩, ⟨237, true, (330539/1000000)⟩, ⟨235, true, (403407/1000000)⟩, ⟨56, true, (159211/500000)⟩, ⟨25, true, (386541/1000000)⟩, ⟨367, true, (52491/500000)⟩, ⟨689, false, (65299/200000)⟩, ⟨156, false, (504073/1000000)⟩, ⟨469, false, (265309/500000)⟩, ⟨56, false, (485809/1000000)⟩, ⟨36, true, (42389/250000)⟩, ⟨17, true, (105839/1000000)⟩, ⟨67, true, (66211/500000)⟩, ⟨27, true, (200541/1000000)⟩, ⟨678, true, (121591/1000000)⟩, ⟨568, true, (28481/125000)⟩, ⟨468, true, (162261/1000000)⟩, ⟨368, true, (94513/1000000)⟩, ⟨179, true, (7717/62500)⟩, ⟨167, true, (118879/1000000)⟩, ⟨237, false, (297901/500000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (22369/200000)⟩, ⟨469, true, (285179/1000000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨159, false, (45520087079/125000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨358, false, (110126411137/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨48, false, (357911/500000)⟩, ⟨45, false, (567661731317/1000000000000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨38, false, (40289189909/100000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨25, false, (85088274391/125000000000)⟩, ⟨24, false, (171811118019/250000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 39, 40, 43, 44, 48, 49, 50, 51, 52, 53, 54, 61, 62, 63, 64, 66, 71, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 35, [8, 9, 83, 100, 35, 84, 51], ⟨47, true, (15603/125000)⟩⟩, ⟨.polynomial 38, [95, 16, 79, 93, 24, 77, 52], ⟨269, true, (154861/1000000)⟩⟩, ⟨.polynomial 39, [80, 7, 88, 83, 24, 78, 50], ⟨356, true, (188009/1000000)⟩⟩, ⟨.polynomial 93, [30, 18, 42, 102, 4, 83, 67], ⟨169, true, (46441/250000)⟩⟩, ⟨.polynomial 41, [94, 47, 25, 33, 93, 83, 61], ⟨467, true, (3321/31250)⟩⟩, ⟨.polynomial 43, [108, 81, 12, 46, 51, 44, 62], ⟨68, true, (23137/200000)⟩⟩, ⟨.polynomial 94, [32, 82, 30, 47, 19, 45, 63], ⟨268, true, (24019/200000)⟩⟩, ⟨.polynomial 44, [19, 9, 107, 93, 13, 85, 76], ⟨689, true, (16553/125000)⟩⟩]
def state18 : List Endpoint := [⟨689, true, (16553/125000)⟩, ⟨268, true, (24019/200000)⟩, ⟨68, true, (23137/200000)⟩, ⟨467, true, (3321/31250)⟩, ⟨169, true, (46441/250000)⟩, ⟨356, true, (188009/1000000)⟩, ⟨269, true, (154861/1000000)⟩, ⟨47, true, (15603/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 95, [96, 6, 18, 94, 106, 55, 38], ⟨234, true, (263/1600)⟩⟩, ⟨.polynomial 45, [96, 83, 14, 86, 21, 51, 60], ⟨379, true, (106573/1000000)⟩⟩, ⟨.polynomial 48, [112, 4, 50], ⟨48, true, (185473/500000)⟩⟩, ⟨.polynomial 96, [38, 75, 5], ⟨568, false, (411481/1000000)⟩⟩, ⟨.polynomial 50, [48, 6, 50], ⟨78, true, (184849/500000)⟩⟩, ⟨.polynomial 53, [6, 11, 5], ⟨289, true, (20369/50000)⟩⟩, ⟨.polynomial 57, [9, 96, 89], ⟨469, true, (18267/62500)⟩⟩, ⟨.polynomial 61, [24, 92, 89], ⟨589, true, (45309/125000)⟩⟩]
def state19 : List Endpoint := [⟨589, true, (45309/125000)⟩, ⟨469, true, (18267/62500)⟩, ⟨289, true, (20369/50000)⟩, ⟨78, true, (184849/500000)⟩, ⟨568, false, (411481/1000000)⟩, ⟨48, true, (185473/500000)⟩, ⟨379, true, (106573/1000000)⟩, ⟨234, true, (263/1600)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 63, [92, 12, 8], ⟨189, true, (102797/250000)⟩⟩, ⟨.polynomial 64, [2, 70], ⟨146, true, (75853/500000)⟩⟩, ⟨.polynomial 97, [96, 51], ⟨59, true, (73253/500000)⟩⟩, ⟨.polynomial 66, [10], ⟨123, true, (263/1600)⟩⟩, ⟨.polynomial 67, [27], ⟨13, true, (56237/500000)⟩⟩, ⟨.polynomial 68, [42], ⟨134, false, (358181/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [93, 115, 123, 59, 28, 120, 34], ⟨378, true, (19721/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [90, 109, 25, 57, 12, 111, 41], ⟨468, true, (91447/500000)⟩⟩]
def state20 : List Endpoint := [⟨468, true, (91447/500000)⟩, ⟨378, true, (19721/200000)⟩, ⟨134, false, (358181/500000)⟩, ⟨13, true, (56237/500000)⟩, ⟨123, true, (263/1600)⟩, ⟨59, true, (73253/500000)⟩, ⟨146, true, (75853/500000)⟩, ⟨189, true, (102797/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [91, 110, 26, 58, 124, 36, 8], ⟨568, true, (241569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [92, 111, 27, 59, 12, 2, 99], ⟨678, true, (129699/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [92, 111, 127, 25, 98, 86], ⟨247, false, (71349/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [93, 112, 128, 26, 126, 46, 107], ⟨179, true, (8029/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [93, 4, 22, 130, 63, 111, 44], ⟨167, true, (63761/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [62, 108, 65, 130, 132, 26], ⟨357, true, (33769/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [63, 109, 66, 131, 19, 114, 6], ⟨478, true, (20427/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [64, 110, 67, 132, 131, 6], ⟨578, true, (179099/1000000)⟩⟩]
def state21 : List Endpoint := [⟨578, true, (179099/1000000)⟩, ⟨478, true, (20427/125000)⟩, ⟨357, true, (33769/200000)⟩, ⟨167, true, (63761/500000)⟩, ⟨179, true, (8029/62500)⟩, ⟨247, false, (71349/125000)⟩, ⟨678, true, (129699/1000000)⟩, ⟨568, true, (241569/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [65, 111, 68, 133, 26, 20], ⟨678, false, (231793/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,8, true⟩, [97, 8, 27, 60, 101, 89], ⟨368, false, (6597/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [98, 9, 28, 61, 48, 85], ⟨168, false, (243791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [99, 10, 29, 62, 134, 115, 18], ⟨169, true, (212819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [100, 4, 23, 137, 43, 117], ⟨157, true, (2003/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [101, 5, 24, 138, 51, 88], ⟨178, false, (133413/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [11, 33, 129, 134, 143, 46, 73], ⟨16, true, (10633/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [98, 24, 37, 135, 137, 127, 50], ⟨368, true, (95463/1000000)⟩⟩]
def state22 : List Endpoint := [⟨368, true, (95463/1000000)⟩, ⟨16, true, (10633/100000)⟩, ⟨178, false, (133413/250000)⟩, ⟨157, true, (2003/20000)⟩, ⟨169, true, (212819/1000000)⟩, ⟨168, false, (243791/1000000)⟩, ⟨368, false, (6597/25000)⟩, ⟨678, false, (231793/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨368, true, (95463/1000000)⟩, ⟨16, true, (10633/100000)⟩, ⟨178, false, (133413/250000)⟩, ⟨157, true, (2003/20000)⟩, ⟨169, true, (212819/1000000)⟩, ⟨168, false, (243791/1000000)⟩, ⟨368, false, (6597/25000)⟩, ⟨678, false, (231793/1000000)⟩, ⟨578, true, (179099/1000000)⟩, ⟨478, true, (20427/125000)⟩, ⟨357, true, (33769/200000)⟩, ⟨167, true, (63761/500000)⟩, ⟨179, true, (8029/62500)⟩, ⟨678, true, (129699/1000000)⟩, ⟨568, true, (241569/1000000)⟩, ⟨468, true, (91447/500000)⟩, ⟨134, false, (358181/500000)⟩, ⟨13, true, (56237/500000)⟩, ⟨123, true, (263/1600)⟩, ⟨59, true, (73253/500000)⟩, ⟨146, true, (75853/500000)⟩, ⟨589, true, (45309/125000)⟩, ⟨469, true, (18267/62500)⟩, ⟨289, true, (20369/50000)⟩, ⟨379, true, (106573/1000000)⟩, ⟨234, true, (263/1600)⟩, ⟨689, true, (16553/125000)⟩, ⟨268, true, (24019/200000)⟩, ⟨68, true, (23137/200000)⟩, ⟨467, true, (3321/31250)⟩, ⟨356, true, (188009/1000000)⟩, ⟨346, true, (8101/50000)⟩, ⟨136, true, (64629/500000)⟩, ⟨129, true, (173821/1000000)⟩, ⟨38, true, (50231/500000)⟩, ⟨15, true, (56237/500000)⟩, ⟨14, true, (8099/50000)⟩, ⟨389, true, (23209/200000)⟩, ⟨358, true, (54283/500000)⟩, ⟨178, true, (33347/100000)⟩, ⟨156, true, (309517/1000000)⟩, ⟨148, true, (80657/200000)⟩, ⟨237, true, (330539/1000000)⟩, ⟨56, true, (159211/500000)⟩, ⟨25, true, (386541/1000000)⟩, ⟨156, false, (504073/1000000)⟩, ⟨469, false, (265309/500000)⟩, ⟨237, false, (297901/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨159, false, (45520087079/125000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨139, false, (167638729769/250000000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨48, false, (357911/500000)⟩, ⟨45, false, (567661731317/1000000000000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨24, false, (171811118019/250000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 30, 31, 32, 33, 34, 35, 37, 40, 43, 44, 46, 47, 48, 51, 52, 56, 57, 60, 65, 67, 68, 71, 72, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 3, 81, 83, 100, 43, 1], ⟨67, true, (138129/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [55, 13, 81, 82, 17, 57], ⟨137, false, (114459/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [48, 75, 82, 31, 38, 3, 99], ⟨17, true, (53713/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,1, true⟩, [56, 75, 83, 12, 98, 93, 36], ⟨127, true, (4531/20000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [57, 76, 84, 13, 97, 27], ⟨279, true, (77231/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [50, 16, 82, 8, 93, 92, 36], ⟨347, true, (206051/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [51, 17, 83, 9, 88, 47, 21], ⟨478, true, (84053/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [59, 81, 21, 47, 108, 24, 41], ⟨36, true, (170893/1000000)⟩⟩]
def state23 : List Endpoint := [⟨36, true, (170893/1000000)⟩, ⟨478, true, (84053/500000)⟩, ⟨347, true, (206051/1000000)⟩, ⟨279, true, (77231/500000)⟩, ⟨127, true, (4531/20000)⟩, ⟨17, true, (53713/500000)⟩, ⟨137, false, (114459/200000)⟩, ⟨67, true, (138129/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [60, 82, 22, 48, 43, 72], ⟨56, false, (4697/10000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [61, 83, 23, 49, 57, 25, 95], ⟨346, false, (18321/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [62, 84, 24, 50, 62], ⟨156, false, (30647/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,9, true⟩, [63, 85, 25, 51, 62, 61], ⟨569, false, (505089/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [64, 86, 26, 52, 33, 61], ⟨689, false, (152293/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [65, 52, 21, 16, 57, 116, 115], ⟨27, true, (55097/250000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,8, false⟩, [2, 87, 89, 91, 52, 14, 51], ⟨378, true, (20333/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [65, 87, 90, 23, 45, 15, 99], ⟨367, true, (106523/1000000)⟩⟩]
def state24 : List Endpoint := [⟨367, true, (106523/1000000)⟩, ⟨378, true, (20333/200000)⟩, ⟨27, true, (55097/250000)⟩, ⟨689, false, (152293/500000)⟩, ⟨569, false, (505089/1000000)⟩, ⟨156, false, (30647/62500)⟩, ⟨346, false, (18321/50000)⟩, ⟨56, false, (4697/10000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [18, 29, 90, 27, 34, 58, 112], ⟨236, true, (151743/1000000)⟩⟩, ⟨.polynomial 0, [3, 116, 108], ⟨25, true, (101597/250000)⟩⟩, ⟨.polynomial 70, [117, 17, 95], ⟨56, true, (324129/1000000)⟩⟩, ⟨.polynomial 98, [18, 47, 32], ⟨78, true, (383513/1000000)⟩⟩, ⟨.polynomial 71, [3, 112, 50], ⟨235, true, (27047/62500)⟩⟩, ⟨.polynomial 72, [4, 110, 5], ⟨237, true, (175633/500000)⟩⟩, ⟨.polynomial 74, [113, 18, 25], ⟨125, true, (4197/10000)⟩⟩, ⟨.polynomial 99, [115, 50, 37], ⟨258, true, (56833/125000)⟩⟩]
def state25 : List Endpoint := [⟨258, true, (56833/125000)⟩, ⟨125, true, (4197/10000)⟩, ⟨237, true, (175633/500000)⟩, ⟨235, true, (27047/62500)⟩, ⟨78, true, (383513/1000000)⟩, ⟨56, true, (324129/1000000)⟩, ⟨25, true, (101597/250000)⟩, ⟨236, true, (151743/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 75, [115, 19, 99], ⟨259, true, (170231/500000)⟩⟩, ⟨.polynomial 1, [19, 49, 105], ⟨349, true, (50703/125000)⟩⟩, ⟨.polynomial 76, [36, 50, 101], ⟨359, true, (184209/500000)⟩⟩, ⟨.polynomial 100, [59, 111, 31], ⟨139, true, (435077/1000000)⟩⟩, ⟨.polynomial 77, [111, 109, 31], ⟨145, true, (5723/20000)⟩⟩, ⟨.polynomial 78, [49, 44, 103], ⟨148, true, (1069/2500)⟩⟩, ⟨.polynomial 2, [111, 110, 42], ⟨149, true, (9827/31250)⟩⟩, ⟨.polynomial 79, [24, 111, 103], ⟨489, true, (177053/500000)⟩⟩]
def state26 : List Endpoint := [⟨489, true, (177053/500000)⟩, ⟨149, true, (9827/31250)⟩, ⟨148, true, (1069/2500)⟩, ⟨145, true, (5723/20000)⟩, ⟨139, true, (435077/1000000)⟩, ⟨359, true, (184209/500000)⟩, ⟨349, true, (50703/125000)⟩, ⟨259, true, (170231/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨489, true, (177053/500000)⟩, ⟨149, true, (9827/31250)⟩, ⟨148, true, (1069/2500)⟩, ⟨145, true, (5723/20000)⟩, ⟨139, true, (435077/1000000)⟩, ⟨359, true, (184209/500000)⟩, ⟨349, true, (50703/125000)⟩, ⟨259, true, (170231/500000)⟩, ⟨258, true, (56833/125000)⟩, ⟨125, true, (4197/10000)⟩, ⟨237, true, (175633/500000)⟩, ⟨235, true, (27047/62500)⟩, ⟨78, true, (383513/1000000)⟩, ⟨56, true, (324129/1000000)⟩, ⟨25, true, (101597/250000)⟩, ⟨236, true, (151743/1000000)⟩, ⟨367, true, (106523/1000000)⟩, ⟨378, true, (20333/200000)⟩, ⟨689, false, (152293/500000)⟩, ⟨156, false, (30647/62500)⟩, ⟨346, false, (18321/50000)⟩, ⟨56, false, (4697/10000)⟩, ⟨36, true, (170893/1000000)⟩, ⟨17, true, (53713/500000)⟩, ⟨137, false, (114459/200000)⟩, ⟨67, true, (138129/1000000)⟩, ⟨368, true, (95463/1000000)⟩, ⟨169, true, (212819/1000000)⟩, ⟨168, false, (243791/1000000)⟩, ⟨368, false, (6597/25000)⟩, ⟨678, false, (231793/1000000)⟩, ⟨578, true, (179099/1000000)⟩, ⟨167, true, (63761/500000)⟩, ⟨678, true, (129699/1000000)⟩, ⟨568, true, (241569/1000000)⟩, ⟨468, true, (91447/500000)⟩, ⟨134, false, (358181/500000)⟩, ⟨123, true, (263/1600)⟩, ⟨59, true, (73253/500000)⟩, ⟨469, true, (18267/62500)⟩, ⟨234, true, (263/1600)⟩, ⟨689, true, (16553/125000)⟩, ⟨356, true, (188009/1000000)⟩, ⟨358, true, (54283/500000)⟩, ⟨237, false, (297901/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨159, false, (45520087079/125000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨48, false, (357911/500000)⟩, ⟨45, false, (567661731317/1000000000000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨24, false, (171811118019/250000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (53907318349/250000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 29, 30, 31, 32, 36, 37, 38, 39, 40, 43, 45, 46, 47, 48, 50, 51, 54, 57, 58, 62, 70, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 81, [31, 71, 68], ⟨589, true, (365099/1000000)⟩⟩, ⟨.polynomial 82, [33, 71, 34], ⟨178, true, (350221/1000000)⟩⟩, ⟨.polynomial 83, [72, 29, 43], ⟨189, true, (438243/1000000)⟩⟩, ⟨.polynomial 101, [17, 96, 102, 41, 68], ⟨15, true, (56397/500000)⟩⟩, ⟨.polynomial 7, [104, 47, 101, 96, 62], ⟨38, true, (100841/1000000)⟩⟩, ⟨.polynomial 102, [42, 48, 97, 86, 63], ⟨138, true, (11131/100000)⟩⟩, ⟨.polynomial 87, [90, 0, 88, 87, 42], ⟨358, true, (27571/250000)⟩⟩, ⟨.polynomial 88, [89, 87, 13, 33, 27], ⟨389, true, (404/3125)⟩⟩]
def state27 : List Endpoint := [⟨389, true, (404/3125)⟩, ⟨358, true, (27571/250000)⟩, ⟨138, true, (11131/100000)⟩, ⟨38, true, (100841/1000000)⟩, ⟨15, true, (56397/500000)⟩, ⟨189, true, (438243/1000000)⟩, ⟨178, true, (350221/1000000)⟩, ⟨589, true, (365099/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 89, [48, 10, 99, 90, 44], ⟨248, true, (32813/200000)⟩⟩, ⟨.polynomial 103, [106, 82, 104, 51, 30], ⟨357, true, (43659/250000)⟩⟩, ⟨.polynomial 104, [6, 41, 105, 85, 70], ⟨157, true, (50109/500000)⟩⟩, ⟨.polynomial 13, [106, 45, 105, 84, 32], ⟨578, true, (185241/1000000)⟩⟩, ⟨.polynomial 105, [111, 16, 105, 49, 66], ⟨13, true, (5939/50000)⟩⟩, ⟨.polynomial 14, [112, 14, 106, 104, 67], ⟨14, true, (162969/1000000)⟩⟩, ⟨.polynomial 106, [113, 11, 107, 100, 68], ⟨18, true, (129563/1000000)⟩⟩, ⟨.polynomial 15, [0, 89, 108, 90, 61], ⟨15, true, (113529/1000000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (113529/1000000)⟩, ⟨18, true, (129563/1000000)⟩, ⟨14, true, (162969/1000000)⟩, ⟨13, true, (5939/50000)⟩, ⟨578, true, (185241/1000000)⟩, ⟨157, true, (50109/500000)⟩, ⟨357, true, (43659/250000)⟩, ⟨248, true, (32813/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 24, [86, 113, 42, 0, 10, 29, 76], ⟨136, true, (131811/1000000)⟩⟩, ⟨.polynomial 107, [43, 55, 9, 30, 97, 111, 81], ⟨689, true, (69207/500000)⟩⟩, ⟨.polynomial 108, [35, 56, 86, 115, 10, 113, 78], ⟨379, true, (338/3125)⟩⟩, ⟨.polynomial 109, [16, 114, 18, 42, 93, 31, 68], ⟨79, true, (35047/250000)⟩⟩, ⟨.polynomial 28, [22, 100, 20, 3, 21, 46, 66], ⟨346, true, (43157/250000)⟩⟩, ⟨.polynomial 35, [7, 9, 98, 115, 44, 99, 70], ⟨47, true, (126947/1000000)⟩⟩, ⟨.polynomial 110, [36, 20, 30, 45, 120, 11, 82], ⟨127, true, (122809/500000)⟩⟩, ⟨.polynomial 37, [36, 20, 95, 8, 61, 93, 72], ⟨69, true, (58133/250000)⟩⟩]
def state29 : List Endpoint := [⟨69, true, (58133/250000)⟩, ⟨127, true, (122809/500000)⟩, ⟨47, true, (126947/1000000)⟩, ⟨346, true, (43157/250000)⟩, ⟨79, true, (35047/250000)⟩, ⟨379, true, (338/3125)⟩, ⟨689, true, (69207/500000)⟩, ⟨136, true, (131811/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 38, [112, 21, 96, 110, 31, 94, 73], ⟨269, true, (80359/500000)⟩⟩, ⟨.polynomial 39, [97, 19, 105, 100, 30, 95, 71], ⟨356, true, (192489/1000000)⟩⟩, ⟨.polynomial 41, [110, 58, 29, 42, 109, 99, 79], ⟨467, true, (27093/250000)⟩⟩, ⟨.polynomial 43, [124, 97, 11, 53, 14, 61, 80], ⟨68, true, (119613/1000000)⟩⟩, ⟨.polynomial 94, [39, 98, 37, 54, 65, 62, 81], ⟨268, true, (6897/50000)⟩⟩, ⟨.polynomial 95, [111, 4, 20, 109, 121, 68, 47], ⟨234, true, (94203/500000)⟩⟩, ⟨.polynomial 111, [94, 43, 4], ⟨36, false, (176731/500000)⟩⟩, ⟨.polynomial 112, [95, 126, 21], ⟨37, false, (150611/250000)⟩⟩]
def state30 : List Endpoint := [⟨37, false, (150611/250000)⟩, ⟨36, false, (176731/500000)⟩, ⟨234, true, (94203/500000)⟩, ⟨268, true, (6897/50000)⟩, ⟨68, true, (119613/1000000)⟩, ⟨467, true, (27093/250000)⟩, ⟨356, true, (192489/1000000)⟩, ⟨269, true, (80359/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 48, [128, 4, 67], ⟨48, true, (395507/1000000)⟩⟩, ⟨.polynomial 113, [11, 13, 109], ⟨49, true, (72027/200000)⟩⟩, ⟨.polynomial 96, [47, 94, 6], ⟨568, false, (200923/500000)⟩⟩, ⟨.polynomial 50, [60, 7, 68], ⟨78, true, (387441/1000000)⟩⟩, ⟨.polynomial 114, [8, 12, 18], ⟨89, true, (490559/1000000)⟩⟩, ⟨.polynomial 53, [8, 12, 19], ⟨289, true, (27317/62500)⟩⟩, ⟨.polynomial 115, [117, 115, 27], ⟨145, true, (143109/500000)⟩⟩, ⟨.polynomial 57, [12, 115, 108], ⟨469, true, (73593/250000)⟩⟩]
def state31 : List Endpoint := [⟨469, true, (73593/250000)⟩, ⟨145, true, (143109/500000)⟩, ⟨289, true, (27317/62500)⟩, ⟨89, true, (490559/1000000)⟩, ⟨78, true, (387441/1000000)⟩, ⟨568, false, (200923/500000)⟩, ⟨49, true, (72027/200000)⟩, ⟨48, true, (395507/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨469, true, (73593/250000)⟩, ⟨145, true, (143109/500000)⟩, ⟨289, true, (27317/62500)⟩, ⟨89, true, (490559/1000000)⟩, ⟨78, true, (387441/1000000)⟩, ⟨568, false, (200923/500000)⟩, ⟨49, true, (72027/200000)⟩, ⟨48, true, (395507/1000000)⟩, ⟨37, false, (150611/250000)⟩, ⟨36, false, (176731/500000)⟩, ⟨234, true, (94203/500000)⟩, ⟨268, true, (6897/50000)⟩, ⟨68, true, (119613/1000000)⟩, ⟨467, true, (27093/250000)⟩, ⟨356, true, (192489/1000000)⟩, ⟨269, true, (80359/500000)⟩, ⟨69, true, (58133/250000)⟩, ⟨127, true, (122809/500000)⟩, ⟨47, true, (126947/1000000)⟩, ⟨346, true, (43157/250000)⟩, ⟨379, true, (338/3125)⟩, ⟨689, true, (69207/500000)⟩, ⟨136, true, (131811/1000000)⟩, ⟨15, true, (113529/1000000)⟩, ⟨18, true, (129563/1000000)⟩, ⟨14, true, (162969/1000000)⟩, ⟨13, true, (5939/50000)⟩, ⟨578, true, (185241/1000000)⟩, ⟨157, true, (50109/500000)⟩, ⟨389, true, (404/3125)⟩, ⟨358, true, (27571/250000)⟩, ⟨38, true, (100841/1000000)⟩, ⟨178, true, (350221/1000000)⟩, ⟨489, true, (177053/500000)⟩, ⟨148, true, (1069/2500)⟩, ⟨237, true, (175633/500000)⟩, ⟨56, true, (324129/1000000)⟩, ⟨25, true, (101597/250000)⟩, ⟨236, true, (151743/1000000)⟩, ⟨367, true, (106523/1000000)⟩, ⟨378, true, (20333/200000)⟩, ⟨156, false, (30647/62500)⟩, ⟨56, false, (4697/10000)⟩, ⟨36, true, (170893/1000000)⟩, ⟨17, true, (53713/500000)⟩, ⟨137, false, (114459/200000)⟩, ⟨67, true, (138129/1000000)⟩, ⟨169, true, (212819/1000000)⟩, ⟨168, false, (243791/1000000)⟩, ⟨368, false, (6597/25000)⟩, ⟨678, false, (231793/1000000)⟩, ⟨167, true, (63761/500000)⟩, ⟨237, false, (297901/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨159, false, (45520087079/125000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨48, false, (357911/500000)⟩, ⟨45, false, (567661731317/1000000000000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨24, false, (171811118019/250000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 35, 38, 40, 42, 50, 53, 54, 55, 56, 57, 59, 61, 62, 63, 64, 65, 67, 68, 69, 70, 72, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 59, [28, 81, 51], ⟨156, true, (16037/50000)⟩⟩, ⟨.polynomial 61, [28, 80, 77], ⟨589, true, (371241/1000000)⟩⟩, ⟨.polynomial 63, [80, 49, 23], ⟨189, true, (444233/1000000)⟩⟩, ⟨.polynomial 64, [3, 62], ⟨146, true, (38199/250000)⟩⟩, ⟨.polynomial 97, [84, 46], ⟨59, true, (1509/10000)⟩⟩, ⟨.polynomial 116, [55, 54], ⟨378, false, (19523/62500)⟩⟩, ⟨.polynomial 66, [16], ⟨123, true, (94203/500000)⟩⟩, ⟨.polynomial 68, [8], ⟨134, false, (356891/500000)⟩⟩]
def state32 : List Endpoint := [⟨134, false, (356891/500000)⟩, ⟨123, true, (94203/500000)⟩, ⟨378, false, (19523/62500)⟩, ⟨59, true, (1509/10000)⟩, ⟨146, true, (38199/250000)⟩, ⟨189, true, (444233/1000000)⟩, ⟨589, true, (371241/1000000)⟩, ⟨156, true, (16037/50000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [16, 47, 54, 51, 34, 53], ⟨136, false, (63777/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [80, 97, 25, 52, 16, 99, 42], ⟨468, true, (769/4000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [81, 98, 26, 53, 111, 40, 8], ⟨568, true, (30647/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [82, 99, 27, 54, 15, 51, 87], ⟨678, true, (8319/62500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [82, 99, 114, 30, 86, 76], ⟨247, false, (285363/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [82, 3, 25, 116, 57, 98, 45], ⟨167, true, (32573/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [56, 95, 60, 116, 86, 23], ⟨37, false, (148879/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,5, false⟩, [57, 96, 61, 117, 119, 29], ⟨357, true, (175523/1000000)⟩⟩]
def state33 : List Endpoint := [⟨357, true, (175523/1000000)⟩, ⟨37, false, (148879/250000)⟩, ⟨167, true, (32573/250000)⟩, ⟨247, false, (285363/500000)⟩, ⟨678, true, (8319/62500)⟩, ⟨568, true, (30647/125000)⟩, ⟨468, true, (769/4000)⟩, ⟨136, false, (63777/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [58, 97, 62, 118, 42, 77, 7], ⟨137, false, (17661/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [59, 98, 63, 119, 24, 103, 7], ⟨478, true, (172547/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [60, 99, 64, 120, 119, 7], ⟨578, true, (37191/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [61, 100, 65, 121, 43, 76, 67], ⟨178, false, (520871/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [62, 101, 66, 122, 32, 25], ⟨678, false, (219033/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [89, 10, 33, 57, 45, 78], ⟨168, false, (57991/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [90, 11, 34, 58, 122, 104, 19], ⟨169, true, (227633/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [91, 4, 27, 125, 46, 106], ⟨157, true, (50647/500000)⟩⟩]
def state34 : List Endpoint := [⟨157, true, (50647/500000)⟩, ⟨169, true, (227633/1000000)⟩, ⟨168, false, (57991/250000)⟩, ⟨678, false, (219033/1000000)⟩, ⟨178, false, (520871/1000000)⟩, ⟨578, true, (37191/200000)⟩, ⟨478, true, (172547/1000000)⟩, ⟨137, false, (17661/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [92, 5, 28, 126, 124, 106, 21], ⟨179, true, (131629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,8, true⟩, [77, 64, 118, 63, 90, 19], ⟨368, false, (4887/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [13, 39, 119, 123, 132, 51, 70], ⟨16, true, (1668/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [90, 27, 42, 124, 126, 117, 56], ⟨368, true, (96877/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [88, 4, 113, 115, 131, 64, 1], ⟨67, true, (17411/125000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [87, 105, 113, 11, 54, 53, 129], ⟨17, true, (5397/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [88, 106, 114, 12, 126, 32], ⟨279, true, (79313/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [72, 17, 112, 7, 123, 122, 50], ⟨347, true, (13153/62500)⟩⟩]
def state35 : List Endpoint := [⟨347, true, (13153/62500)⟩, ⟨279, true, (79313/500000)⟩, ⟨17, true, (5397/50000)⟩, ⟨67, true, (17411/125000)⟩, ⟨368, true, (96877/1000000)⟩, ⟨16, true, (1668/15625)⟩, ⟨368, false, (4887/20000)⟩, ⟨179, true, (131629/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨347, true, (13153/62500)⟩, ⟨279, true, (79313/500000)⟩, ⟨17, true, (5397/50000)⟩, ⟨67, true, (17411/125000)⟩, ⟨368, true, (96877/1000000)⟩, ⟨368, false, (4887/20000)⟩, ⟨179, true, (131629/1000000)⟩, ⟨157, true, (50647/500000)⟩, ⟨169, true, (227633/1000000)⟩, ⟨168, false, (57991/250000)⟩, ⟨678, false, (219033/1000000)⟩, ⟨178, false, (520871/1000000)⟩, ⟨578, true, (37191/200000)⟩, ⟨137, false, (17661/31250)⟩, ⟨357, true, (175523/1000000)⟩, ⟨37, false, (148879/250000)⟩, ⟨167, true, (32573/250000)⟩, ⟨678, true, (8319/62500)⟩, ⟨568, true, (30647/125000)⟩, ⟨468, true, (769/4000)⟩, ⟨134, false, (356891/500000)⟩, ⟨123, true, (94203/500000)⟩, ⟨59, true, (1509/10000)⟩, ⟨146, true, (38199/250000)⟩, ⟨589, true, (371241/1000000)⟩, ⟨156, true, (16037/50000)⟩, ⟨469, true, (73593/250000)⟩, ⟨89, true, (490559/1000000)⟩, ⟨49, true, (72027/200000)⟩, ⟨234, true, (94203/500000)⟩, ⟨268, true, (6897/50000)⟩, ⟨68, true, (119613/1000000)⟩, ⟨356, true, (192489/1000000)⟩, ⟨269, true, (80359/500000)⟩, ⟨127, true, (122809/500000)⟩, ⟨379, true, (338/3125)⟩, ⟨689, true, (69207/500000)⟩, ⟨136, true, (131811/1000000)⟩, ⟨15, true, (113529/1000000)⟩, ⟨13, true, (5939/50000)⟩, ⟨389, true, (404/3125)⟩, ⟨358, true, (27571/250000)⟩, ⟨38, true, (100841/1000000)⟩, ⟨178, true, (350221/1000000)⟩, ⟨148, true, (1069/2500)⟩, ⟨237, true, (175633/500000)⟩, ⟨25, true, (101597/250000)⟩, ⟨156, false, (30647/62500)⟩, ⟨237, false, (297901/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨159, false, (45520087079/125000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨48, false, (357911/500000)⟩, ⟨45, false, (567661731317/1000000000000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨24, false, (171811118019/250000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 35, 38, 42, 43, 44, 46, 47, 49, 52, 53, 54, 55, 58, 61, 62, 63, 64, 66, 67, 69, 73, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [47, 16, 77, 7, 82, 44, 19], ⟨478, true, (88481/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [54, 75, 19, 26, 101, 40, 43], ⟨36, true, (43261/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [55, 76, 20, 27, 40, 66], ⟨56, false, (465197/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [56, 77, 21, 28, 52, 23, 89], ⟨346, false, (177061/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [57, 78, 22, 29, 57], ⟨156, false, (97349/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,9, true⟩, [58, 79, 23, 30, 57, 56], ⟨569, false, (503751/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [59, 80, 24, 31, 30, 56], ⟨689, false, (294419/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [60, 50, 19, 14, 53, 109, 108], ⟨27, true, (117437/500000)⟩⟩]
def state36 : List Endpoint := [⟨27, true, (117437/500000)⟩, ⟨689, false, (294419/1000000)⟩, ⟨569, false, (503751/1000000)⟩, ⟨156, false, (97349/200000)⟩, ⟨346, false, (177061/500000)⟩, ⟨56, false, (465197/1000000)⟩, ⟨36, true, (43261/250000)⟩, ⟨478, true, (88481/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 3,8, false⟩, [2, 81, 83, 85, 49, 12, 48], ⟨378, true, (52667/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [60, 81, 84, 21, 41, 13, 93], ⟨367, true, (107341/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [21, 27, 84, 26, 31, 55, 105], ⟨236, true, (40873/250000)⟩⟩, ⟨.polynomial 0, [3, 109, 101], ⟨25, true, (210437/500000)⟩⟩, ⟨.polynomial 117, [27, 15, 2], ⟨36, false, (348887/1000000)⟩⟩, ⟨.polynomial 118, [112, 44, 32], ⟨48, true, (404863/1000000)⟩⟩, ⟨.polynomial 70, [112, 17, 91], ⟨56, true, (40661/125000)⟩⟩, ⟨.polynomial 98, [18, 46, 32], ⟨78, true, (78401/200000)⟩⟩]
def state37 : List Endpoint := [⟨78, true, (78401/200000)⟩, ⟨56, true, (40661/125000)⟩, ⟨48, true, (404863/1000000)⟩, ⟨36, false, (348887/1000000)⟩, ⟨25, true, (210437/500000)⟩, ⟨236, true, (40873/250000)⟩, ⟨367, true, (107341/1000000)⟩, ⟨378, true, (52667/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 71, [5, 107, 48], ⟨235, true, (448981/1000000)⟩⟩, ⟨.polynomial 72, [6, 106, 7], ⟨237, true, (363833/1000000)⟩⟩, ⟨.polynomial 73, [7, 51, 102], ⟨239, true, (41721/100000)⟩⟩, ⟨.polynomial 74, [109, 53, 26], ⟨125, true, (54989/125000)⟩⟩, ⟨.polynomial 99, [111, 50, 38], ⟨258, true, (119029/250000)⟩⟩, ⟨.polynomial 75, [111, 22, 96], ⟨259, true, (172313/500000)⟩⟩, ⟨.polynomial 1, [22, 57, 102], ⟨349, true, (51451/125000)⟩⟩, ⟨.polynomial 76, [37, 58, 98], ⟨359, true, (376683/1000000)⟩⟩]
def state38 : List Endpoint := [⟨359, true, (376683/1000000)⟩, ⟨349, true, (51451/125000)⟩, ⟨259, true, (172313/500000)⟩, ⟨258, true, (119029/250000)⟩, ⟨125, true, (54989/125000)⟩, ⟨239, true, (41721/100000)⟩, ⟨237, true, (363833/1000000)⟩, ⟨235, true, (448981/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 100, [61, 108, 32], ⟨139, true, (113111/250000)⟩⟩, ⟨.polynomial 77, [108, 106, 32], ⟨145, true, (143647/500000)⟩⟩, ⟨.polynomial 78, [49, 45, 100], ⟨148, true, (219023/500000)⟩⟩, ⟨.polynomial 2, [108, 107, 33], ⟨149, true, (317629/1000000)⟩⟩, ⟨.polynomial 79, [27, 108, 100], ⟨489, true, (181481/500000)⟩⟩, ⟨.polynomial 80, [36, 106, 45], ⟨156, true, (162293/500000)⟩⟩, ⟨.polynomial 81, [42, 105, 102], ⟨589, true, (74391/200000)⟩⟩, ⟨.polynomial 82, [47, 105, 48], ⟨178, true, (89099/250000)⟩⟩]
def state39 : List Endpoint := [⟨178, true, (89099/250000)⟩, ⟨589, true, (74391/200000)⟩, ⟨156, true, (162293/500000)⟩, ⟨489, true, (181481/500000)⟩, ⟨149, true, (317629/1000000)⟩, ⟨148, true, (219023/500000)⟩, ⟨145, true, (143647/500000)⟩, ⟨139, true, (113111/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 83, [106, 40, 68], ⟨189, true, (459047/1000000)⟩⟩, ⟨.polynomial 101, [21, 129, 135, 55, 102], ⟨15, true, (58323/500000)⟩⟩, ⟨.polynomial 119, [136, 61, 135, 130, 103], ⟨18, true, (133713/1000000)⟩⟩, ⟨.polynomial 7, [138, 76, 135, 130, 97], ⟨38, true, (101057/1000000)⟩⟩, ⟨.polynomial 102, [57, 77, 131, 121, 98], ⟨138, true, (14409/125000)⟩⟩, ⟨.polynomial 87, [125, 0, 123, 122, 57], ⟨358, true, (111403/1000000)⟩⟩, ⟨.polynomial 88, [124, 122, 15, 42, 34], ⟨389, true, (137027/1000000)⟩⟩, ⟨.polynomial 89, [68, 12, 133, 125, 59], ⟨248, true, (181811/1000000)⟩⟩]
def state40 : List Endpoint := [⟨248, true, (181811/1000000)⟩, ⟨389, true, (137027/1000000)⟩, ⟨358, true, (111403/1000000)⟩, ⟨138, true, (14409/125000)⟩, ⟨38, true, (101057/1000000)⟩, ⟨18, true, (133713/1000000)⟩, ⟨15, true, (58323/500000)⟩, ⟨189, true, (459047/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨248, true, (181811/1000000)⟩, ⟨389, true, (137027/1000000)⟩, ⟨358, true, (111403/1000000)⟩, ⟨138, true, (14409/125000)⟩, ⟨38, true, (101057/1000000)⟩, ⟨18, true, (133713/1000000)⟩, ⟨15, true, (58323/500000)⟩, ⟨189, true, (459047/1000000)⟩, ⟨178, true, (89099/250000)⟩, ⟨589, true, (74391/200000)⟩, ⟨156, true, (162293/500000)⟩, ⟨489, true, (181481/500000)⟩, ⟨149, true, (317629/1000000)⟩, ⟨148, true, (219023/500000)⟩, ⟨145, true, (143647/500000)⟩, ⟨139, true, (113111/250000)⟩, ⟨359, true, (376683/1000000)⟩, ⟨259, true, (172313/500000)⟩, ⟨258, true, (119029/250000)⟩, ⟨125, true, (54989/125000)⟩, ⟨239, true, (41721/100000)⟩, ⟨237, true, (363833/1000000)⟩, ⟨235, true, (448981/1000000)⟩, ⟨78, true, (78401/200000)⟩, ⟨56, true, (40661/125000)⟩, ⟨48, true, (404863/1000000)⟩, ⟨36, false, (348887/1000000)⟩, ⟨25, true, (210437/500000)⟩, ⟨236, true, (40873/250000)⟩, ⟨367, true, (107341/1000000)⟩, ⟨378, true, (52667/500000)⟩, ⟨689, false, (294419/1000000)⟩, ⟨156, false, (97349/200000)⟩, ⟨56, false, (465197/1000000)⟩, ⟨36, true, (43261/250000)⟩, ⟨478, true, (88481/500000)⟩, ⟨17, true, (5397/50000)⟩, ⟨67, true, (17411/125000)⟩, ⟨368, true, (96877/1000000)⟩, ⟨368, false, (4887/20000)⟩, ⟨169, true, (227633/1000000)⟩, ⟨168, false, (57991/250000)⟩, ⟨678, false, (219033/1000000)⟩, ⟨578, true, (37191/200000)⟩, ⟨137, false, (17661/31250)⟩, ⟨37, false, (148879/250000)⟩, ⟨167, true, (32573/250000)⟩, ⟨678, true, (8319/62500)⟩, ⟨568, true, (30647/125000)⟩, ⟨468, true, (769/4000)⟩, ⟨123, true, (94203/500000)⟩, ⟨59, true, (1509/10000)⟩, ⟨469, true, (73593/250000)⟩, ⟨49, true, (72027/200000)⟩, ⟨379, true, (338/3125)⟩, ⟨237, false, (297901/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨48, false, (357911/500000)⟩, ⟨45, false, (567661731317/1000000000000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨24, false, (171811118019/250000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 37, 38, 39, 42, 43, 44, 45, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 61, 62, 66, 68, 75, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 104, [6, 43, 104, 85, 70], ⟨157, true, (101979/1000000)⟩⟩, ⟨.polynomial 13, [105, 49, 104, 84, 34], ⟨578, true, (37551/200000)⟩⟩, ⟨.polynomial 105, [110, 17, 104, 52, 66], ⟨13, true, (126983/1000000)⟩⟩, ⟨.polynomial 14, [111, 15, 105, 103, 67], ⟨14, true, (40899/250000)⟩⟩, ⟨.polynomial 120, [54, 107, 7, 31, 105, 10, 78], ⟨128, true, (27313/125000)⟩⟩, ⟨.polynomial 121, [26, 56, 59, 32, 25, 109, 79], ⟨279, true, (160013/1000000)⟩⟩, ⟨.polynomial 24, [86, 112, 44, 12, 9, 30, 76], ⟨136, true, (26807/200000)⟩⟩, ⟨.polynomial 107, [45, 58, 8, 31, 97, 110, 81], ⟨689, true, (142209/1000000)⟩⟩]
def state41 : List Endpoint := [⟨689, true, (142209/1000000)⟩, ⟨136, true, (26807/200000)⟩, ⟨279, true, (160013/1000000)⟩, ⟨128, true, (27313/125000)⟩, ⟨14, true, (40899/250000)⟩, ⟨13, true, (126983/1000000)⟩, ⟨578, true, (37551/200000)⟩, ⟨157, true, (101979/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 108, [38, 59, 86, 114, 9, 112, 78], ⟨379, true, (27549/250000)⟩⟩, ⟨.polynomial 109, [16, 113, 18, 45, 93, 32, 68], ⟨79, true, (18077/125000)⟩⟩, ⟨.polynomial 122, [35, 100, 21, 44, 63, 48, 79], ⟨346, true, (178611/1000000)⟩⟩, ⟨.polynomial 35, [7, 9, 98, 114, 47, 99, 70], ⟨47, true, (31911/250000)⟩⟩, ⟨.polynomial 110, [39, 20, 30, 48, 119, 11, 82], ⟨127, true, (258049/1000000)⟩⟩, ⟨.polynomial 37, [37, 20, 95, 18, 64, 93, 72], ⟨69, true, (973/4000)⟩⟩, ⟨.polynomial 38, [111, 21, 96, 9, 31, 94, 73], ⟨269, true, (32901/200000)⟩⟩, ⟨.polynomial 39, [97, 18, 105, 100, 31, 95, 72], ⟨356, true, (195267/1000000)⟩⟩]
def state42 : List Endpoint := [⟨356, true, (195267/1000000)⟩, ⟨269, true, (32901/200000)⟩, ⟨69, true, (973/4000)⟩, ⟨127, true, (258049/1000000)⟩, ⟨47, true, (31911/250000)⟩, ⟨346, true, (178611/1000000)⟩, ⟨79, true, (18077/125000)⟩, ⟨379, true, (27549/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 123, [30, 63, 29, 99, 104, 62, 75], ⟨467, true, (110429/1000000)⟩⟩, ⟨.polynomial 43, [123, 97, 23, 55, 14, 65, 80], ⟨68, true, (122949/1000000)⟩⟩, ⟨.polynomial 94, [40, 98, 37, 56, 68, 66, 81], ⟨268, true, (150061/1000000)⟩⟩, ⟨.polynomial 95, [111, 4, 19, 109, 120, 71, 50], ⟨234, true, (101189/500000)⟩⟩, ⟨.polynomial 124, [30, 98, 103, 27, 19, 12, 78], ⟨167, true, (130357/1000000)⟩⟩, ⟨.polynomial 48, [126, 3, 70], ⟨48, true, (408199/1000000)⟩⟩, ⟨.polynomial 113, [10, 12, 108], ⟨49, true, (18263/50000)⟩⟩, ⟨.polynomial 96, [47, 93, 5], ⟨568, false, (397351/1000000)⟩⟩]
def state43 : List Endpoint := [⟨568, false, (397351/1000000)⟩, ⟨49, true, (18263/50000)⟩, ⟨48, true, (408199/1000000)⟩, ⟨167, true, (130357/1000000)⟩, ⟨234, true, (101189/500000)⟩, ⟨268, true, (150061/1000000)⟩, ⟨68, true, (122949/1000000)⟩, ⟨467, true, (110429/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 50, [61, 6, 71], ⟨78, true, (395341/1000000)⟩⟩, ⟨.polynomial 114, [7, 11, 17], ⟨89, true, (63551/125000)⟩⟩, ⟨.polynomial 125, [125, 121, 9], ⟨247, true, (296429/1000000)⟩⟩, ⟨.polynomial 53, [8, 12, 19], ⟨289, true, (18271/40000)⟩⟩, ⟨.polynomial 115, [117, 115, 27], ⟨145, true, (287979/1000000)⟩⟩, ⟨.polynomial 57, [12, 115, 108], ⟨469, true, (296429/1000000)⟩⟩, ⟨.polynomial 59, [29, 113, 9], ⟨156, true, (40667/125000)⟩⟩, ⟨.polynomial 61, [29, 112, 109], ⟨589, true, (74751/200000)⟩⟩]
def state44 : List Endpoint := [⟨589, true, (74751/200000)⟩, ⟨156, true, (40667/125000)⟩, ⟨469, true, (296429/1000000)⟩, ⟨145, true, (287979/1000000)⟩, ⟨289, true, (18271/40000)⟩, ⟨247, true, (296429/1000000)⟩, ⟨89, true, (63551/125000)⟩, ⟨78, true, (395341/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨589, true, (74751/200000)⟩, ⟨156, true, (40667/125000)⟩, ⟨469, true, (296429/1000000)⟩, ⟨145, true, (287979/1000000)⟩, ⟨289, true, (18271/40000)⟩, ⟨247, true, (296429/1000000)⟩, ⟨89, true, (63551/125000)⟩, ⟨78, true, (395341/1000000)⟩, ⟨568, false, (397351/1000000)⟩, ⟨49, true, (18263/50000)⟩, ⟨48, true, (408199/1000000)⟩, ⟨167, true, (130357/1000000)⟩, ⟨234, true, (101189/500000)⟩, ⟨268, true, (150061/1000000)⟩, ⟨68, true, (122949/1000000)⟩, ⟨467, true, (110429/1000000)⟩, ⟨356, true, (195267/1000000)⟩, ⟨269, true, (32901/200000)⟩, ⟨69, true, (973/4000)⟩, ⟨127, true, (258049/1000000)⟩, ⟨47, true, (31911/250000)⟩, ⟨346, true, (178611/1000000)⟩, ⟨379, true, (27549/250000)⟩, ⟨689, true, (142209/1000000)⟩, ⟨136, true, (26807/200000)⟩, ⟨279, true, (160013/1000000)⟩, ⟨14, true, (40899/250000)⟩, ⟨13, true, (126983/1000000)⟩, ⟨389, true, (137027/1000000)⟩, ⟨358, true, (111403/1000000)⟩, ⟨38, true, (101057/1000000)⟩, ⟨18, true, (133713/1000000)⟩, ⟨15, true, (58323/500000)⟩, ⟨489, true, (181481/500000)⟩, ⟨148, true, (219023/500000)⟩, ⟨237, true, (363833/1000000)⟩, ⟨56, true, (40661/125000)⟩, ⟨36, false, (348887/1000000)⟩, ⟨25, true, (210437/500000)⟩, ⟨236, true, (40873/250000)⟩, ⟨367, true, (107341/1000000)⟩, ⟨378, true, (52667/500000)⟩, ⟨156, false, (97349/200000)⟩, ⟨56, false, (465197/1000000)⟩, ⟨36, true, (43261/250000)⟩, ⟨478, true, (88481/500000)⟩, ⟨17, true, (5397/50000)⟩, ⟨67, true, (17411/125000)⟩, ⟨368, false, (4887/20000)⟩, ⟨169, true, (227633/1000000)⟩, ⟨168, false, (57991/250000)⟩, ⟨678, false, (219033/1000000)⟩, ⟨137, false, (17661/31250)⟩, ⟨37, false, (148879/250000)⟩, ⟨678, true, (8319/62500)⟩, ⟨237, false, (297901/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨145, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨245, false, (41855106621/62500000000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨48, false, (357911/500000)⟩, ⟨45, false, (567661731317/1000000000000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨24, false, (171811118019/250000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 33, 34, 36, 37, 38, 43, 45, 53, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 79, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 62, [11, 80, 54], ⟨178, true, (356461/1000000)⟩⟩, ⟨.polynomial 63, [81, 50, 24], ⟨189, true, (231421/500000)⟩⟩, ⟨.polynomial 64, [4, 63], ⟨146, true, (153863/1000000)⟩⟩, ⟨.polynomial 97, [85, 46], ⟨59, true, (2377/15625)⟩⟩, ⟨.polynomial 116, [55, 52], ⟨378, false, (287769/1000000)⟩⟩, ⟨.polynomial 66, [17], ⟨123, true, (101189/500000)⟩⟩, ⟨.polynomial 68, [9], ⟨134, false, (712021/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [60, 47, 54, 51, 34, 59], ⟨136, false, (30821/100000)⟩⟩]
def state45 : List Endpoint := [⟨136, false, (30821/100000)⟩, ⟨134, false, (712021/1000000)⟩, ⟨123, true, (101189/500000)⟩, ⟨378, false, (287769/1000000)⟩, ⟨59, true, (2377/15625)⟩, ⟨146, true, (153863/1000000)⟩, ⟨189, true, (231421/500000)⟩, ⟨178, true, (356461/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [81, 98, 26, 52, 18, 100, 41], ⟨468, true, (196717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [82, 99, 27, 53, 112, 38, 9], ⟨568, true, (15453/62500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [83, 100, 28, 54, 17, 51, 88], ⟨678, true, (2709/20000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [83, 100, 115, 31, 87, 77], ⟨247, false, (114141/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [83, 3, 26, 117, 58, 99, 11], ⟨167, true, (65667/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [56, 96, 60, 117, 87, 50], ⟨37, false, (73993/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [57, 97, 61, 118, 41, 77, 6], ⟨137, false, (279213/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [58, 98, 62, 119, 118, 5], ⟨578, true, (188169/1000000)⟩⟩]
def state46 : List Endpoint := [⟨578, true, (188169/1000000)⟩, ⟨137, false, (279213/500000)⟩, ⟨37, false, (73993/125000)⟩, ⟨167, true, (65667/500000)⟩, ⟨247, false, (114141/200000)⟩, ⟨678, true, (2709/20000)⟩, ⟨568, true, (15453/62500)⟩, ⟨468, true, (196717/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [59, 99, 63, 120, 47, 75, 66], ⟨178, false, (257367/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [60, 100, 64, 121, 31, 25], ⟨678, false, (213899/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [88, 8, 32, 54, 92, 47], ⟨356, false, (73201/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [89, 9, 33, 55, 50, 78], ⟨168, false, (227281/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [90, 10, 34, 56, 122, 104, 18], ⟨169, true, (117637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [91, 5, 28, 125, 53, 106], ⟨157, true, (20457/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [92, 6, 29, 126, 124, 106, 20], ⟨179, true, (33419/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,8, true⟩, [78, 63, 118, 62, 90, 18], ⟨368, false, (1823/8000)⟩⟩]
def state47 : List Endpoint := [⟨368, false, (1823/8000)⟩, ⟨179, true, (33419/250000)⟩, ⟨157, true, (20457/200000)⟩, ⟨169, true, (117637/500000)⟩, ⟨168, false, (227281/1000000)⟩, ⟨356, false, (73201/200000)⟩, ⟨678, false, (213899/1000000)⟩, ⟨178, false, (257367/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [12, 39, 119, 123, 132, 50, 70], ⟨16, true, (53469/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [90, 27, 42, 124, 126, 117, 53], ⟨368, true, (19541/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [91, 112, 51, 31, 127, 118, 54], ⟨378, true, (107999/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [89, 5, 114, 116, 132, 63, 2], ⟨67, true, (69771/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [88, 106, 114, 73, 54, 59, 130], ⟨17, true, (10861/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [89, 107, 115, 74, 127, 33], ⟨279, true, (16139/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [72, 17, 113, 8, 124, 123, 51], ⟨347, true, (212389/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [73, 18, 114, 9, 119, 65, 22], ⟨478, true, (180721/1000000)⟩⟩]
def state48 : List Endpoint := [⟨478, true, (180721/1000000)⟩, ⟨347, true, (212389/1000000)⟩, ⟨279, true, (16139/100000)⟩, ⟨17, true, (10861/100000)⟩, ⟨67, true, (69771/500000)⟩, ⟨378, true, (107999/1000000)⟩, ⟨368, true, (19541/200000)⟩, ⟨16, true, (53469/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨478, true, (180721/1000000)⟩, ⟨347, true, (212389/1000000)⟩, ⟨279, true, (16139/100000)⟩, ⟨17, true, (10861/100000)⟩, ⟨67, true, (69771/500000)⟩, ⟨378, true, (107999/1000000)⟩, ⟨368, true, (19541/200000)⟩, ⟨368, false, (1823/8000)⟩, ⟨179, true, (33419/250000)⟩, ⟨157, true, (20457/200000)⟩, ⟨169, true, (117637/500000)⟩, ⟨168, false, (227281/1000000)⟩, ⟨356, false, (73201/200000)⟩, ⟨678, false, (213899/1000000)⟩, ⟨178, false, (257367/500000)⟩, ⟨578, true, (188169/1000000)⟩, ⟨137, false, (279213/500000)⟩, ⟨37, false, (73993/125000)⟩, ⟨167, true, (65667/500000)⟩, ⟨678, true, (2709/20000)⟩, ⟨568, true, (15453/62500)⟩, ⟨468, true, (196717/1000000)⟩, ⟨134, false, (712021/1000000)⟩, ⟨123, true, (101189/500000)⟩, ⟨59, true, (2377/15625)⟩, ⟨146, true, (153863/1000000)⟩, ⟨178, true, (356461/1000000)⟩, ⟨589, true, (74751/200000)⟩, ⟨156, true, (40667/125000)⟩, ⟨469, true, (296429/1000000)⟩, ⟨289, true, (18271/40000)⟩, ⟨89, true, (63551/125000)⟩, ⟨49, true, (18263/50000)⟩, ⟨234, true, (101189/500000)⟩, ⟨268, true, (150061/1000000)⟩, ⟨68, true, (122949/1000000)⟩, ⟨356, true, (195267/1000000)⟩, ⟨127, true, (258049/1000000)⟩, ⟨379, true, (27549/250000)⟩, ⟨689, true, (142209/1000000)⟩, ⟨136, true, (26807/200000)⟩, ⟨13, true, (126983/1000000)⟩, ⟨358, true, (111403/1000000)⟩, ⟨38, true, (101057/1000000)⟩, ⟨15, true, (58323/500000)⟩, ⟨237, true, (363833/1000000)⟩, ⟨56, true, (40661/125000)⟩, ⟨25, true, (210437/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 36, 38, 41, 44, 45, 46, 48, 51, 54, 55, 56, 59, 61, 62, 64, 67, 68, 70, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140, 141] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [51, 67, 20, 28, 92, 41, 43], ⟨36, true, (87837/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [52, 68, 21, 29, 45, 61], ⟨56, false, (230927/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [53, 69, 22, 30, 50, 24, 81], ⟨346, false, (348759/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [54, 70, 23, 31, 54], ⟨156, false, (484673/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [55, 71, 24, 32, 31, 53], ⟨689, false, (290377/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [56, 31, 20, 14, 52, 99, 98], ⟨27, true, (243591/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 71, 74, 21, 42, 12, 83], ⟨367, true, (107841/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [21, 26, 74, 25, 30, 52, 95], ⟨236, true, (34143/200000)⟩⟩]
def state49 : List Endpoint := [⟨236, true, (34143/200000)⟩, ⟨367, true, (107841/1000000)⟩, ⟨27, true, (243591/1000000)⟩, ⟨689, false, (290377/1000000)⟩, ⟨156, false, (484673/1000000)⟩, ⟨346, false, (348759/1000000)⟩, ⟨56, false, (230927/500000)⟩, ⟨36, true, (87837/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 0, [2, 98, 91], ⟨25, true, (429591/1000000)⟩⟩, ⟨.polynomial 126, [8, 55, 45], ⟨35, true, (696229/1000000)⟩⟩, ⟨.polynomial 118, [101, 45, 31], ⟨48, true, (206333/500000)⟩⟩, ⟨.polynomial 70, [101, 15, 81], ⟨56, true, (162771/500000)⟩⟩, ⟨.polynomial 127, [0, 47, 32], ⟨58, true, (695739/1000000)⟩⟩, ⟨.polynomial 127, [73, 1, 48], ⟨568, false, (397097/1000000)⟩⟩, ⟨.polynomial 98, [18, 49, 33], ⟨78, true, (397941/1000000)⟩⟩, ⟨.polynomial 71, [7, 99, 51], ⟨235, true, (229491/500000)⟩⟩]
def state50 : List Endpoint := [⟨235, true, (229491/500000)⟩, ⟨78, true, (397941/1000000)⟩, ⟨568, false, (397097/1000000)⟩, ⟨58, true, (695739/1000000)⟩, ⟨56, true, (162771/500000)⟩, ⟨48, true, (206333/500000)⟩, ⟨35, true, (696229/1000000)⟩, ⟨25, true, (429591/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 72, [8, 98, 9], ⟨237, true, (92889/250000)⟩⟩, ⟨.polynomial 74, [100, 54, 26], ⟨125, true, (226667/500000)⟩⟩, ⟨.polynomial 75, [101, 20, 86], ⟨259, true, (34739/100000)⟩⟩, ⟨.polynomial 128, [101, 53, 38], ⟨278, true, (378511/1000000)⟩⟩, ⟨.polynomial 1, [21, 58, 93], ⟨349, true, (83117/200000)⟩⟩, ⟨.polynomial 100, [61, 98, 31], ⟨139, true, (462309/1000000)⟩⟩, ⟨.polynomial 77, [98, 96, 31], ⟨145, true, (57657/200000)⟩⟩, ⟨.polynomial 78, [48, 44, 90], ⟨148, true, (22179/50000)⟩⟩]
def state51 : List Endpoint := [⟨148, true, (22179/50000)⟩, ⟨145, true, (57657/200000)⟩, ⟨139, true, (462309/1000000)⟩, ⟨349, true, (83117/200000)⟩, ⟨278, true, (378511/1000000)⟩, ⟨259, true, (34739/100000)⟩, ⟨125, true, (226667/500000)⟩, ⟨237, true, (92889/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 2, [98, 97, 32], ⟨149, true, (79919/250000)⟩⟩, ⟨.polynomial 79, [25, 98, 90], ⟨489, true, (366721/1000000)⟩⟩, ⟨.polynomial 80, [35, 96, 44], ⟨156, true, (326619/1000000)⟩⟩, ⟨.polynomial 81, [42, 95, 92], ⟨589, true, (374169/1000000)⟩⟩, ⟨.polynomial 83, [95, 38, 67], ⟨189, true, (470483/1000000)⟩⟩, ⟨.polynomial 101, [20, 118, 123, 53, 92], ⟨15, true, (4747/40000)⟩⟩, ⟨.polynomial 119, [124, 61, 123, 119, 93], ⟨18, true, (27471/200000)⟩⟩, ⟨.polynomial 7, [126, 73, 21, 119, 89], ⟨38, true, (50739/500000)⟩⟩]
def state52 : List Endpoint := [⟨38, true, (50739/500000)⟩, ⟨18, true, (27471/200000)⟩, ⟨15, true, (4747/40000)⟩, ⟨189, true, (470483/1000000)⟩, ⟨589, true, (374169/1000000)⟩, ⟨156, true, (326619/1000000)⟩, ⟨489, true, (366721/1000000)⟩, ⟨149, true, (79919/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 102, [55, 74, 120, 110, 90], ⟨138, true, (5883/50000)⟩⟩, ⟨.polynomial 87, [114, 0, 112, 111, 55], ⟨358, true, (22423/200000)⟩⟩, ⟨.polynomial 88, [113, 111, 13, 40, 31], ⟨389, true, (5649/40000)⟩⟩, ⟨.polynomial 89, [68, 11, 122, 114, 57], ⟨248, true, (19243/100000)⟩⟩, ⟨.polynomial 103, [26, 106, 126, 72, 34], ⟨357, true, (179513/1000000)⟩⟩, ⟨.polynomial 104, [7, 52, 127, 109, 97], ⟨157, true, (6421/62500)⟩⟩, ⟨.polynomial 13, [128, 58, 25, 108, 36], ⟨578, true, (94941/500000)⟩⟩, ⟨.polynomial 105, [133, 17, 128, 62, 94], ⟨13, true, (65853/500000)⟩⟩]
def state53 : List Endpoint := [⟨13, true, (65853/500000)⟩, ⟨578, true, (94941/500000)⟩, ⟨157, true, (6421/62500)⟩, ⟨357, true, (179513/1000000)⟩, ⟨248, true, (19243/100000)⟩, ⟨389, true, (5649/40000)⟩, ⟨358, true, (22423/200000)⟩, ⟨138, true, (5883/50000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨13, true, (65853/500000)⟩, ⟨578, true, (94941/500000)⟩, ⟨157, true, (6421/62500)⟩, ⟨357, true, (179513/1000000)⟩, ⟨248, true, (19243/100000)⟩, ⟨389, true, (5649/40000)⟩, ⟨358, true, (22423/200000)⟩, ⟨138, true, (5883/50000)⟩, ⟨38, true, (50739/500000)⟩, ⟨18, true, (27471/200000)⟩, ⟨15, true, (4747/40000)⟩, ⟨189, true, (470483/1000000)⟩, ⟨589, true, (374169/1000000)⟩, ⟨156, true, (326619/1000000)⟩, ⟨489, true, (366721/1000000)⟩, ⟨149, true, (79919/250000)⟩, ⟨148, true, (22179/50000)⟩, ⟨145, true, (57657/200000)⟩, ⟨278, true, (378511/1000000)⟩, ⟨259, true, (34739/100000)⟩, ⟨125, true, (226667/500000)⟩, ⟨237, true, (92889/250000)⟩, ⟨235, true, (229491/500000)⟩, ⟨78, true, (397941/1000000)⟩, ⟨568, false, (397097/1000000)⟩, ⟨58, true, (695739/1000000)⟩, ⟨56, true, (162771/500000)⟩, ⟨48, true, (206333/500000)⟩, ⟨35, true, (696229/1000000)⟩, ⟨25, true, (429591/1000000)⟩, ⟨236, true, (34143/200000)⟩, ⟨367, true, (107841/1000000)⟩, ⟨689, false, (290377/1000000)⟩, ⟨156, false, (484673/1000000)⟩, ⟨56, false, (230927/500000)⟩, ⟨36, true, (87837/500000)⟩, ⟨478, true, (180721/1000000)⟩, ⟨17, true, (10861/100000)⟩, ⟨378, true, (107999/1000000)⟩, ⟨368, true, (19541/200000)⟩, ⟨368, false, (1823/8000)⟩, ⟨169, true, (117637/500000)⟩, ⟨168, false, (227281/1000000)⟩, ⟨356, false, (73201/200000)⟩, ⟨678, false, (213899/1000000)⟩, ⟨178, false, (257367/500000)⟩, ⟨137, false, (279213/500000)⟩, ⟨37, false, (73993/125000)⟩, ⟨678, true, (2709/20000)⟩, ⟨568, true, (15453/62500)⟩, ⟨468, true, (196717/1000000)⟩, ⟨123, true, (101189/500000)⟩, ⟨59, true, (2377/15625)⟩, ⟨469, true, (296429/1000000)⟩, ⟨289, true, (18271/40000)⟩, ⟨49, true, (18263/50000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 43, 45, 46, 47, 50, 51, 52, 53, 54, 56, 57, 59, 60, 61, 63, 64, 69, 70, 72, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 133, 134, 135] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 14, [101, 15, 97, 95, 63], ⟨14, true, (82001/500000)⟩⟩, ⟨.polynomial 129, [36, 79, 27, 32, 44], ⟨67, true, (35139/250000)⟩⟩, ⟨.polynomial 130, [15, 50, 80, 77, 26], ⟨167, true, (13319/100000)⟩⟩, ⟨.polynomial 120, [54, 28, 10, 32, 99, 13, 73], ⟨128, true, (58151/250000)⟩⟩, ⟨.polynomial 131, [22, 56, 77, 33, 58, 102, 72], ⟨279, true, (82791/500000)⟩⟩, ⟨.polynomial 24, [80, 33, 44, 15, 12, 31, 73], ⟨136, true, (135583/1000000)⟩⟩, ⟨.polynomial 107, [45, 58, 11, 32, 91, 31, 76], ⟨689, true, (144287/1000000)⟩⟩, ⟨.polynomial 108, [45, 59, 80, 35, 12, 105, 75], ⟨379, true, (22307/200000)⟩⟩]
def state54 : List Endpoint := [⟨379, true, (22307/200000)⟩, ⟨689, true, (144287/1000000)⟩, ⟨136, true, (135583/1000000)⟩, ⟨279, true, (82791/500000)⟩, ⟨128, true, (58151/250000)⟩, ⟨167, true, (13319/100000)⟩, ⟨67, true, (35139/250000)⟩, ⟨14, true, (82001/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 109, [19, 106, 20, 45, 87, 31, 67], ⟨79, true, (4599/31250)⟩⟩, ⟨.polynomial 122, [36, 94, 23, 44, 64, 48, 76], ⟨346, true, (91377/500000)⟩⟩, ⟨.polynomial 35, [9, 11, 92, 35, 47, 93, 69], ⟨47, true, (128431/1000000)⟩⟩, ⟨.polynomial 37, [37, 22, 88, 20, 63, 86, 70], ⟨69, true, (124637/500000)⟩⟩, ⟨.polynomial 38, [104, 23, 89, 8, 31, 87, 71], ⟨269, true, (1367/8000)⟩⟩, ⟨.polynomial 132, [91, 20, 44, 93, 16, 88, 58], ⟨356, true, (19909/100000)⟩⟩, ⟨.polynomial 123, [31, 62, 30, 92, 97, 11, 73], ⟨467, true, (112359/1000000)⟩⟩, ⟨.polynomial 43, [43, 90, 25, 54, 15, 64, 77], ⟨68, true, (12517/100000)⟩⟩]
def state55 : List Endpoint := [⟨68, true, (12517/100000)⟩, ⟨467, true, (112359/1000000)⟩, ⟨356, true, (19909/100000)⟩, ⟨269, true, (1367/8000)⟩, ⟨69, true, (124637/500000)⟩, ⟨47, true, (128431/1000000)⟩, ⟨346, true, (91377/500000)⟩, ⟨79, true, (4599/31250)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 94, [38, 91, 36, 55, 67, 65, 78], ⟨268, true, (6299/40000)⟩⟩, ⟨.polynomial 95, [104, 4, 21, 102, 113, 70, 49], ⟨234, true, (42259/200000)⟩⟩, ⟨.polynomial 111, [53, 44, 4], ⟨35, true, (350153/500000)⟩⟩, ⟨.polynomial 133, [66, 17, 50], ⟨36, false, (343547/1000000)⟩⟩, ⟨.polynomial 133, [55, 18, 51], ⟨37, true, (424071/1000000)⟩⟩, ⟨.polynomial 47, [10, 119, 105], ⟨45, true, (314431/1000000)⟩⟩, ⟨.polynomial 48, [121, 6, 72], ⟨48, true, (414887/1000000)⟩⟩, ⟨.polynomial 113, [12, 14, 104], ⟨49, true, (368599/1000000)⟩⟩]
def state56 : List Endpoint := [⟨49, true, (368599/1000000)⟩, ⟨48, true, (414887/1000000)⟩, ⟨45, true, (314431/1000000)⟩, ⟨37, true, (424071/1000000)⟩, ⟨36, false, (343547/1000000)⟩, ⟨35, true, (350153/500000)⟩, ⟨234, true, (42259/200000)⟩, ⟨268, true, (6299/40000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 49, [122, 22, 102], ⟨56, true, (81639/250000)⟩⟩, ⟨.polynomial 96, [0, 93, 74], ⟨68, false, (33973/125000)⟩⟩, ⟨.polynomial 96, [1, 10, 75], ⟨58, true, (349487/500000)⟩⟩, ⟨.polynomial 96, [2, 95, 11], ⟨568, false, (196931/500000)⟩⟩, ⟨.polynomial 50, [26, 12, 76], ⟨78, true, (50147/125000)⟩⟩, ⟨.polynomial 125, [123, 119, 14], ⟨247, true, (298359/1000000)⟩⟩, ⟨.polynomial 52, [121, 25, 106], ⟨259, true, (175791/500000)⟩⟩, ⟨.polynomial 53, [14, 18, 24], ⟨289, true, (472637/1000000)⟩⟩]
def state57 : List Endpoint := [⟨289, true, (472637/1000000)⟩, ⟨259, true, (175791/500000)⟩, ⟨247, true, (298359/1000000)⟩, ⟨78, true, (50147/125000)⟩, ⟨568, false, (196931/500000)⟩, ⟨58, true, (349487/500000)⟩, ⟨68, false, (33973/125000)⟩, ⟨56, true, (81639/250000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 115, [116, 114, 34], ⟨145, true, (9023/31250)⟩⟩, ⟨.polynomial 57, [18, 114, 107], ⟨469, true, (298359/1000000)⟩⟩, ⟨.polynomial 59, [36, 112, 31], ⟨156, true, (164463/500000)⟩⟩, ⟨.polynomial 61, [36, 111, 108], ⟨589, true, (187941/500000)⟩⟩, ⟨.polynomial 62, [33, 111, 84], ⟨178, true, (9041/25000)⟩⟩, ⟨.polynomial 63, [112, 78, 30], ⟨189, true, (472561/1000000)⟩⟩, ⟨.polynomial 64, [4, 99], ⟨146, true, (30973/200000)⟩⟩, ⟨.polynomial 97, [116, 73], ⟨59, true, (153039/1000000)⟩⟩]
def state58 : List Endpoint := [⟨59, true, (153039/1000000)⟩, ⟨146, true, (30973/200000)⟩, ⟨189, true, (472561/1000000)⟩, ⟨178, true, (9041/25000)⟩, ⟨589, true, (187941/500000)⟩, ⟨156, true, (164463/500000)⟩, ⟨469, true, (298359/1000000)⟩, ⟨145, true, (9023/31250)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨59, true, (153039/1000000)⟩, ⟨146, true, (30973/200000)⟩, ⟨189, true, (472561/1000000)⟩, ⟨178, true, (9041/25000)⟩, ⟨589, true, (187941/500000)⟩, ⟨156, true, (164463/500000)⟩, ⟨469, true, (298359/1000000)⟩, ⟨145, true, (9023/31250)⟩, ⟨289, true, (472637/1000000)⟩, ⟨259, true, (175791/500000)⟩, ⟨247, true, (298359/1000000)⟩, ⟨78, true, (50147/125000)⟩, ⟨568, false, (196931/500000)⟩, ⟨58, true, (349487/500000)⟩, ⟨68, false, (33973/125000)⟩, ⟨56, true, (81639/250000)⟩, ⟨49, true, (368599/1000000)⟩, ⟨48, true, (414887/1000000)⟩, ⟨45, true, (314431/1000000)⟩, ⟨37, true, (424071/1000000)⟩, ⟨36, false, (343547/1000000)⟩, ⟨35, true, (350153/500000)⟩, ⟨234, true, (42259/200000)⟩, ⟨268, true, (6299/40000)⟩, ⟨68, true, (12517/100000)⟩, ⟨356, true, (19909/100000)⟩, ⟨269, true, (1367/8000)⟩, ⟨69, true, (124637/500000)⟩, ⟨346, true, (91377/500000)⟩, ⟨379, true, (22307/200000)⟩, ⟨689, true, (144287/1000000)⟩, ⟨136, true, (135583/1000000)⟩, ⟨279, true, (82791/500000)⟩, ⟨128, true, (58151/250000)⟩, ⟨167, true, (13319/100000)⟩, ⟨67, true, (35139/250000)⟩, ⟨14, true, (82001/500000)⟩, ⟨13, true, (65853/500000)⟩, ⟨357, true, (179513/1000000)⟩, ⟨389, true, (5649/40000)⟩, ⟨358, true, (22423/200000)⟩, ⟨38, true, (50739/500000)⟩, ⟨18, true, (27471/200000)⟩, ⟨15, true, (4747/40000)⟩, ⟨489, true, (366721/1000000)⟩, ⟨148, true, (22179/50000)⟩, ⟨237, true, (92889/250000)⟩, ⟨25, true, (429591/1000000)⟩, ⟨236, true, (34143/200000)⟩, ⟨367, true, (107841/1000000)⟩, ⟨156, false, (484673/1000000)⟩, ⟨56, false, (230927/500000)⟩, ⟨36, true, (87837/500000)⟩, ⟨478, true, (180721/1000000)⟩, ⟨378, true, (107999/1000000)⟩, ⟨368, false, (1823/8000)⟩, ⟨168, false, (227281/1000000)⟩, ⟨678, false, (213899/1000000)⟩, ⟨137, false, (279213/500000)⟩, ⟨37, false, (73993/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 45, 46, 48, 49, 50, 54, 56, 61, 69, 70, 71, 73, 74, 75, 76, 78, 80, 82, 84, 86, 87, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 116, [57, 55], ⟨378, false, (275201/1000000)⟩⟩, ⟨.polynomial 66, [23], ⟨123, true, (42259/200000)⟩⟩, ⟨.polynomial 68, [9], ⟨134, false, (22227/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [77, 41, 105, 22, 79, 73], ⟨237, false, (148939/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [63, 53, 39, 56, 41, 62], ⟨136, false, (3001/10000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [78, 94, 32, 57, 22, 96, 49], ⟨468, true, (39887/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [79, 95, 33, 58, 19, 46, 10], ⟨568, true, (249781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [80, 96, 34, 59, 18, 61, 84], ⟨678, true, (68599/500000)⟩⟩]
def state59 : List Endpoint := [⟨678, true, (68599/500000)⟩, ⟨568, true, (249781/1000000)⟩, ⟨468, true, (39887/200000)⟩, ⟨136, false, (3001/10000)⟩, ⟨237, false, (148939/250000)⟩, ⟨134, false, (22227/31250)⟩, ⟨123, true, (42259/200000)⟩, ⟨378, false, (275201/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [59, 90, 43, 110, 82, 28], ⟨37, false, (117771/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [60, 91, 44, 111, 81, 23], ⟨78, false, (17493/31250)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [61, 92, 45, 112, 47, 76, 5], ⟨137, false, (276793/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [62, 93, 46, 113, 24, 4], ⟨578, true, (191043/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [63, 94, 47, 114, 54, 75, 68], ⟨178, false, (510813/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [64, 95, 48, 115, 37, 25], ⟨678, false, (5251/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [86, 7, 38, 29, 88, 54], ⟨356, false, (361973/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, true⟩, [87, 8, 39, 30, 57, 78], ⟨168, false, (222097/1000000)⟩⟩]
def state60 : List Endpoint := [⟨168, false, (222097/1000000)⟩, ⟨356, false, (361973/1000000)⟩, ⟨678, false, (5251/25000)⟩, ⟨178, false, (510813/1000000)⟩, ⟨578, true, (191043/1000000)⟩, ⟨137, false, (276793/500000)⟩, ⟨78, false, (17493/31250)⟩, ⟨37, false, (117771/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [88, 9, 40, 31, 117, 99, 18], ⟨169, true, (239581/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [89, 5, 28, 119, 60, 101], ⟨157, true, (5157/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [90, 6, 29, 120, 119, 101, 20], ⟨179, true, (26949/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 11, 43, 54, 37, 107, 106], ⟨456, true, (147271/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,8, true⟩, [16, 69, 114, 68, 89, 19], ⟨368, false, (219469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [89, 27, 47, 119, 121, 112, 60], ⟨368, true, (49077/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [90, 107, 54, 32, 122, 113, 61], ⟨378, true, (3423/31250)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [87, 100, 108, 76, 59, 65, 124], ⟨17, true, (54589/500000)⟩⟩]
def state61 : List Endpoint := [⟨17, true, (54589/500000)⟩, ⟨378, true, (3423/31250)⟩, ⟨368, true, (49077/500000)⟩, ⟨368, false, (219469/1000000)⟩, ⟨456, true, (147271/1000000)⟩, ⟨179, true, (26949/200000)⟩, ⟨157, true, (5157/50000)⟩, ⟨169, true, (239581/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨17, true, (54589/500000)⟩, ⟨378, true, (3423/31250)⟩, ⟨368, true, (49077/500000)⟩, ⟨368, false, (219469/1000000)⟩, ⟨456, true, (147271/1000000)⟩, ⟨179, true, (26949/200000)⟩, ⟨157, true, (5157/50000)⟩, ⟨169, true, (239581/1000000)⟩, ⟨168, false, (222097/1000000)⟩, ⟨356, false, (361973/1000000)⟩, ⟨678, false, (5251/25000)⟩, ⟨178, false, (510813/1000000)⟩, ⟨578, true, (191043/1000000)⟩, ⟨137, false, (276793/500000)⟩, ⟨37, false, (117771/200000)⟩, ⟨678, true, (68599/500000)⟩, ⟨568, true, (249781/1000000)⟩, ⟨468, true, (39887/200000)⟩, ⟨134, false, (22227/31250)⟩, ⟨123, true, (42259/200000)⟩, ⟨59, true, (153039/1000000)⟩, ⟨146, true, (30973/200000)⟩, ⟨178, true, (9041/25000)⟩, ⟨589, true, (187941/500000)⟩, ⟨156, true, (164463/500000)⟩, ⟨469, true, (298359/1000000)⟩, ⟨289, true, (472637/1000000)⟩, ⟨259, true, (175791/500000)⟩, ⟨568, false, (196931/500000)⟩, ⟨56, true, (81639/250000)⟩, ⟨49, true, (368599/1000000)⟩, ⟨45, true, (314431/1000000)⟩, ⟨35, true, (350153/500000)⟩, ⟨234, true, (42259/200000)⟩, ⟨268, true, (6299/40000)⟩, ⟨68, true, (12517/100000)⟩, ⟨356, true, (19909/100000)⟩, ⟨346, true, (91377/500000)⟩, ⟨379, true, (22307/200000)⟩, ⟨689, true, (144287/1000000)⟩, ⟨136, true, (135583/1000000)⟩, ⟨128, true, (58151/250000)⟩, ⟨167, true, (13319/100000)⟩, ⟨67, true, (35139/250000)⟩, ⟨13, true, (65853/500000)⟩, ⟨358, true, (22423/200000)⟩, ⟨38, true, (50739/500000)⟩, ⟨15, true, (4747/40000)⟩, ⟨148, true, (22179/50000)⟩, ⟨237, true, (92889/250000)⟩, ⟨25, true, (429591/1000000)⟩, ⟨156, false, (484673/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 24, 25, 27, 28, 29, 30, 32, 33, 36, 39, 40, 42, 45, 46, 47, 48, 49, 52, 53, 54, 55, 57, 58, 59, 61, 64, 65, 67, 69, 70, 71, 74, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [51, 42, 74, 6, 85, 84, 37], ⟨347, true, (213709/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [52, 43, 75, 7, 80, 49, 18], ⟨478, true, (182919/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [57, 73, 18, 26, 34, 46, 48], ⟨36, true, (178141/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [58, 74, 19, 27, 50, 67], ⟨56, false, (91657/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [59, 75, 20, 28, 56, 22, 87], ⟨346, false, (172443/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [60, 76, 21, 29, 60], ⟨156, false, (24107/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [61, 77, 22, 30, 29, 59], ⟨689, false, (287201/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [62, 29, 19, 13, 57, 104, 103], ⟨27, true, (49909/200000)⟩⟩]
def state62 : List Endpoint := [⟨27, true, (49909/200000)⟩, ⟨689, false, (287201/1000000)⟩, ⟨156, false, (24107/50000)⟩, ⟨346, false, (172443/500000)⟩, ⟨56, false, (91657/200000)⟩, ⟨36, true, (178141/1000000)⟩, ⟨478, true, (182919/1000000)⟩, ⟨347, true, (213709/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [62, 77, 80, 20, 44, 10, 89], ⟨367, true, (54217/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [20, 24, 80, 51, 28, 58, 101], ⟨236, true, (175487/1000000)⟩⟩, ⟨.polynomial 0, [2, 104, 97], ⟨25, true, (87109/200000)⟩⟩, ⟨.polynomial 126, [8, 40, 47], ⟨35, true, (703787/1000000)⟩⟩, ⟨.polynomial 118, [107, 47, 29], ⟨48, true, (83521/200000)⟩⟩, ⟨.polynomial 127, [42, 48, 29], ⟨58, true, (701507/1000000)⟩⟩, ⟨.polynomial 98, [57, 49, 29], ⟨78, true, (100731/250000)⟩⟩, ⟨.polynomial 72, [5, 101, 6], ⟨237, true, (376921/1000000)⟩⟩]
def state63 : List Endpoint := [⟨237, true, (376921/1000000)⟩, ⟨78, true, (100731/250000)⟩, ⟨58, true, (701507/1000000)⟩, ⟨48, true, (83521/200000)⟩, ⟨35, true, (703787/1000000)⟩, ⟨25, true, (87109/200000)⟩, ⟨236, true, (175487/1000000)⟩, ⟨367, true, (54217/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 99, [104, 50, 32], ⟨258, true, (15633/31250)⟩⟩, ⟨.polynomial 128, [103, 51, 32], ⟨278, true, (387673/1000000)⟩⟩, ⟨.polynomial 1, [17, 56, 95], ⟨349, true, (104561/250000)⟩⟩, ⟨.polynomial 100, [59, 100, 26], ⟨139, true, (117041/250000)⟩⟩, ⟨.polynomial 77, [100, 98, 26], ⟨145, true, (14457/50000)⟩⟩, ⟨.polynomial 78, [42, 38, 92], ⟨148, true, (4473/10000)⟩⟩, ⟨.polynomial 2, [100, 99, 27], ⟨149, true, (64149/200000)⟩⟩, ⟨.polynomial 79, [21, 100, 92], ⟨489, true, (368919/1000000)⟩⟩]
def state64 : List Endpoint := [⟨489, true, (368919/1000000)⟩, ⟨149, true, (64149/200000)⟩, ⟨148, true, (4473/10000)⟩, ⟨145, true, (14457/50000)⟩, ⟨139, true, (117041/250000)⟩, ⟨349, true, (104561/250000)⟩, ⟨278, true, (387673/1000000)⟩, ⟨258, true, (15633/31250)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 80, [30, 98, 66], ⟨156, true, (32933/100000)⟩⟩, ⟨.polynomial 81, [37, 97, 94], ⟨589, true, (377043/1000000)⟩⟩, ⟨.polynomial 82, [68, 97, 41], ⟨178, true, (90847/250000)⟩⟩, ⟨.polynomial 83, [98, 34, 66], ⟨189, true, (119217/250000)⟩⟩, ⟨.polynomial 101, [17, 121, 125, 48, 95], ⟨15, true, (4803/40000)⟩⟩, ⟨.polynomial 7, [127, 74, 17, 121, 91], ⟨38, true, (102517/1000000)⟩⟩, ⟨.polynomial 102, [49, 75, 122, 112, 92], ⟨138, true, (59603/500000)⟩⟩, ⟨.polynomial 87, [116, 0, 114, 113, 49], ⟨358, true, (28129/250000)⟩⟩]
def state65 : List Endpoint := [⟨358, true, (28129/250000)⟩, ⟨138, true, (59603/500000)⟩, ⟨38, true, (102517/1000000)⟩, ⟨15, true, (4803/40000)⟩, ⟨189, true, (119217/250000)⟩, ⟨178, true, (90847/250000)⟩, ⟨589, true, (377043/1000000)⟩, ⟨156, true, (32933/100000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 88, [115, 113, 13, 34, 27], ⟨389, true, (144109/1000000)⟩⟩, ⟨.polynomial 89, [66, 11, 124, 116, 51], ⟨248, true, (199301/1000000)⟩⟩, ⟨.polynomial 103, [22, 108, 128, 70, 30], ⟨357, true, (183221/1000000)⟩⟩, ⟨.polynomial 134, [66, 109, 129, 39, 31], ⟨457, true, (93693/1000000)⟩⟩, ⟨.polynomial 104, [7, 48, 130, 112, 100], ⟨157, true, (3233/31250)⟩⟩, ⟨.polynomial 13, [131, 53, 23, 111, 33], ⟨578, true, (38609/200000)⟩⟩, ⟨.polynomial 105, [135, 18, 131, 57, 97], ⟨13, true, (134633/1000000)⟩⟩, ⟨.polynomial 14, [136, 16, 132, 130, 98], ⟨14, true, (164213/1000000)⟩⟩]
def state66 : List Endpoint := [⟨14, true, (164213/1000000)⟩, ⟨13, true, (134633/1000000)⟩, ⟨578, true, (38609/200000)⟩, ⟨157, true, (3233/31250)⟩, ⟨457, true, (93693/1000000)⟩, ⟨357, true, (183221/1000000)⟩, ⟨248, true, (199301/1000000)⟩, ⟨389, true, (144109/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨14, true, (164213/1000000)⟩, ⟨13, true, (134633/1000000)⟩, ⟨578, true, (38609/200000)⟩, ⟨157, true, (3233/31250)⟩, ⟨457, true, (93693/1000000)⟩, ⟨357, true, (183221/1000000)⟩, ⟨248, true, (199301/1000000)⟩, ⟨389, true, (144109/1000000)⟩, ⟨358, true, (28129/250000)⟩, ⟨138, true, (59603/500000)⟩, ⟨38, true, (102517/1000000)⟩, ⟨15, true, (4803/40000)⟩, ⟨189, true, (119217/250000)⟩, ⟨178, true, (90847/250000)⟩, ⟨589, true, (377043/1000000)⟩, ⟨156, true, (32933/100000)⟩, ⟨489, true, (368919/1000000)⟩, ⟨148, true, (4473/10000)⟩, ⟨145, true, (14457/50000)⟩, ⟨278, true, (387673/1000000)⟩, ⟨258, true, (15633/31250)⟩, ⟨237, true, (376921/1000000)⟩, ⟨78, true, (100731/250000)⟩, ⟨58, true, (701507/1000000)⟩, ⟨48, true, (83521/200000)⟩, ⟨35, true, (703787/1000000)⟩, ⟨25, true, (87109/200000)⟩, ⟨236, true, (175487/1000000)⟩, ⟨367, true, (54217/500000)⟩, ⟨689, false, (287201/1000000)⟩, ⟨156, false, (24107/50000)⟩, ⟨56, false, (91657/200000)⟩, ⟨36, true, (178141/1000000)⟩, ⟨478, true, (182919/1000000)⟩, ⟨17, true, (54589/500000)⟩, ⟨378, true, (3423/31250)⟩, ⟨368, true, (49077/500000)⟩, ⟨368, false, (219469/1000000)⟩, ⟨456, true, (147271/1000000)⟩, ⟨169, true, (239581/1000000)⟩, ⟨168, false, (222097/1000000)⟩, ⟨356, false, (361973/1000000)⟩, ⟨678, false, (5251/25000)⟩, ⟨178, false, (510813/1000000)⟩, ⟨137, false, (276793/500000)⟩, ⟨37, false, (117771/200000)⟩, ⟨678, true, (68599/500000)⟩, ⟨568, true, (249781/1000000)⟩, ⟨468, true, (39887/200000)⟩, ⟨123, true, (42259/200000)⟩, ⟨59, true, (153039/1000000)⟩, ⟨469, true, (298359/1000000)⟩, ⟨289, true, (472637/1000000)⟩, ⟨259, true, (175791/500000)⟩, ⟨568, false, (196931/500000)⟩, ⟨56, true, (81639/250000)⟩, ⟨49, true, (368599/1000000)⟩, ⟨128, true, (58151/250000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 44, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 59, 60, 65, 66, 67, 68, 69, 70, 81, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 106, [102, 12, 98, 57, 65], ⟨18, true, (7029/50000)⟩⟩, ⟨.polynomial 129, [33, 81, 56, 29, 42], ⟨67, true, (143593/1000000)⟩⟩, ⟨.polynomial 130, [17, 48, 82, 79, 56], ⟨167, true, (68339/500000)⟩⟩, ⟨.polynomial 120, [52, 26, 12, 29, 100, 14, 75], ⟨128, true, (15179/62500)⟩⟩, ⟨.polynomial 131, [23, 54, 79, 30, 56, 103, 74], ⟨279, true, (170047/1000000)⟩⟩, ⟨.polynomial 24, [82, 30, 41, 16, 14, 60, 75], ⟨136, true, (68689/500000)⟩⟩, ⟨.polynomial 107, [42, 56, 13, 61, 92, 29, 78], ⟨689, true, (36583/250000)⟩⟩, ⟨.polynomial 108, [42, 57, 82, 32, 14, 106, 77], ⟨379, true, (56539/500000)⟩⟩]
def state67 : List Endpoint := [⟨379, true, (56539/500000)⟩, ⟨689, true, (36583/250000)⟩, ⟨136, true, (68689/500000)⟩, ⟨279, true, (170047/1000000)⟩, ⟨128, true, (15179/62500)⟩, ⟨167, true, (68339/500000)⟩, ⟨67, true, (143593/1000000)⟩, ⟨18, true, (7029/50000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 109, [20, 107, 22, 42, 89, 30, 69], ⟨79, true, (149087/1000000)⟩⟩, ⟨.polynomial 122, [33, 95, 25, 41, 65, 45, 78], ⟨346, true, (4643/25000)⟩⟩, ⟨.polynomial 35, [10, 12, 94, 33, 44, 95, 71], ⟨47, true, (129823/1000000)⟩⟩, ⟨.polynomial 110, [37, 24, 31, 45, 112, 14, 81], ⟨127, true, (4249/15625)⟩⟩, ⟨.polynomial 37, [67, 24, 91, 11, 62, 89, 73], ⟨69, true, (126787/500000)⟩⟩, ⟨.polynomial 38, [106, 25, 92, 9, 66, 90, 74], ⟨269, true, (87769/500000)⟩⟩, ⟨.polynomial 132, [94, 23, 42, 96, 19, 91, 57], ⟨356, true, (202381/1000000)⟩⟩, ⟨.polynomial 123, [33, 61, 32, 95, 100, 12, 76], ⟨467, true, (4557/40000)⟩⟩]
def state68 : List Endpoint := [⟨467, true, (4557/40000)⟩, ⟨356, true, (202381/1000000)⟩, ⟨269, true, (87769/500000)⟩, ⟨69, true, (126787/500000)⟩, ⟨127, true, (4249/15625)⟩, ⟨47, true, (129823/1000000)⟩, ⟨346, true, (4643/25000)⟩, ⟨79, true, (149087/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 43, [41, 93, 27, 52, 17, 63, 80], ⟨68, true, (127421/1000000)⟩⟩, ⟨.polynomial 135, [66, 63, 5, 53, 38, 94, 61], ⟨268, true, (163903/1000000)⟩⟩, ⟨.polynomial 95, [106, 4, 24, 104, 115, 69, 47], ⟨234, true, (217991/1000000)⟩⟩, ⟨.polynomial 111, [51, 74, 4], ⟨35, true, (353539/500000)⟩⟩, ⟨.polynomial 133, [65, 18, 48], ⟨36, false, (84207/250000)⟩⟩, ⟨.polynomial 133, [53, 19, 49], ⟨37, true, (53771/125000)⟩⟩, ⟨.polynomial 47, [11, 121, 26], ⟨45, true, (79129/250000)⟩⟩, ⟨.polynomial 48, [123, 6, 71], ⟨48, true, (26241/62500)⟩⟩]
def state69 : List Endpoint := [⟨48, true, (26241/62500)⟩, ⟨45, true, (79129/250000)⟩, ⟨37, true, (53771/125000)⟩, ⟨36, false, (84207/250000)⟩, ⟨35, true, (353539/500000)⟩, ⟨234, true, (217991/1000000)⟩, ⟨268, true, (163903/1000000)⟩, ⟨68, true, (127421/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 113, [13, 15, 107], ⟨49, true, (37191/100000)⟩⟩, ⟨.polynomial 49, [124, 23, 105], ⟨56, true, (329593/1000000)⟩⟩, ⟨.polynomial 96, [0, 96, 73], ⟨68, false, (133107/500000)⟩⟩, ⟨.polynomial 96, [1, 10, 74], ⟨58, true, (141359/200000)⟩⟩, ⟨.polynomial 96, [2, 98, 11], ⟨568, false, (194287/500000)⟩⟩, ⟨.polynomial 50, [27, 12, 75], ⟨78, true, (102053/250000)⟩⟩, ⟨.polynomial 125, [125, 121, 14], ⟨247, true, (11997/40000)⟩⟩, ⟨.polynomial 52, [123, 26, 109], ⟨259, true, (356047/1000000)⟩⟩]
def state70 : List Endpoint := [⟨259, true, (356047/1000000)⟩, ⟨247, true, (11997/40000)⟩, ⟨78, true, (102053/250000)⟩, ⟨568, false, (194287/500000)⟩, ⟨58, true, (141359/200000)⟩, ⟨68, false, (133107/500000)⟩, ⟨56, true, (329593/1000000)⟩, ⟨49, true, (37191/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 53, [14, 18, 25], ⟨289, true, (485773/1000000)⟩⟩, ⟨.polynomial 115, [37, 117, 36], ⟨145, true, (290149/1000000)⟩⟩, ⟨.polynomial 57, [18, 117, 110], ⟨469, true, (11997/40000)⟩⟩, ⟨.polynomial 59, [38, 115, 32], ⟨156, true, (166567/500000)⟩⟩, ⟨.polynomial 61, [38, 114, 111], ⟨589, true, (75809/200000)⟩⟩, ⟨.polynomial 62, [34, 114, 83], ⟨178, true, (91719/250000)⟩⟩, ⟨.polynomial 63, [115, 77, 31], ⟨189, true, (478913/1000000)⟩⟩, ⟨.polynomial 64, [4, 102], ⟨146, true, (77839/500000)⟩⟩]
def state71 : List Endpoint := [⟨146, true, (77839/500000)⟩, ⟨189, true, (478913/1000000)⟩, ⟨178, true, (91719/250000)⟩, ⟨589, true, (75809/200000)⟩, ⟨156, true, (166567/500000)⟩, ⟨469, true, (11997/40000)⟩, ⟨145, true, (290149/1000000)⟩, ⟨289, true, (485773/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨146, true, (77839/500000)⟩, ⟨189, true, (478913/1000000)⟩, ⟨178, true, (91719/250000)⟩, ⟨589, true, (75809/200000)⟩, ⟨156, true, (166567/500000)⟩, ⟨469, true, (11997/40000)⟩, ⟨145, true, (290149/1000000)⟩, ⟨289, true, (485773/1000000)⟩, ⟨259, true, (356047/1000000)⟩, ⟨247, true, (11997/40000)⟩, ⟨78, true, (102053/250000)⟩, ⟨568, false, (194287/500000)⟩, ⟨58, true, (141359/200000)⟩, ⟨68, false, (133107/500000)⟩, ⟨56, true, (329593/1000000)⟩, ⟨49, true, (37191/100000)⟩, ⟨48, true, (26241/62500)⟩, ⟨45, true, (79129/250000)⟩, ⟨37, true, (53771/125000)⟩, ⟨36, false, (84207/250000)⟩, ⟨35, true, (353539/500000)⟩, ⟨234, true, (217991/1000000)⟩, ⟨268, true, (163903/1000000)⟩, ⟨68, true, (127421/1000000)⟩, ⟨356, true, (202381/1000000)⟩, ⟨269, true, (87769/500000)⟩, ⟨69, true, (126787/500000)⟩, ⟨47, true, (129823/1000000)⟩, ⟨346, true, (4643/25000)⟩, ⟨379, true, (56539/500000)⟩, ⟨689, true, (36583/250000)⟩, ⟨136, true, (68689/500000)⟩, ⟨279, true, (170047/1000000)⟩, ⟨128, true, (15179/62500)⟩, ⟨167, true, (68339/500000)⟩, ⟨67, true, (143593/1000000)⟩, ⟨18, true, (7029/50000)⟩, ⟨14, true, (164213/1000000)⟩, ⟨13, true, (134633/1000000)⟩, ⟨357, true, (183221/1000000)⟩, ⟨389, true, (144109/1000000)⟩, ⟨358, true, (28129/250000)⟩, ⟨38, true, (102517/1000000)⟩, ⟨15, true, (4803/40000)⟩, ⟨489, true, (368919/1000000)⟩, ⟨148, true, (4473/10000)⟩, ⟨237, true, (376921/1000000)⟩, ⟨25, true, (87109/200000)⟩, ⟨236, true, (175487/1000000)⟩, ⟨367, true, (54217/500000)⟩, ⟨156, false, (24107/50000)⟩, ⟨56, false, (91657/200000)⟩, ⟨36, true, (178141/1000000)⟩, ⟨478, true, (182919/1000000)⟩, ⟨378, true, (3423/31250)⟩, ⟨368, false, (219469/1000000)⟩, ⟨456, true, (147271/1000000)⟩, ⟨168, false, (222097/1000000)⟩, ⟨678, false, (5251/25000)⟩, ⟨137, false, (276793/500000)⟩, ⟨37, false, (117771/200000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 45, 47, 48, 50, 51, 56, 57, 61, 66, 67, 68, 70, 71, 72, 73, 75, 77, 78, 80, 82, 84, 85, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 97, [82, 51], ⟨59, true, (154013/1000000)⟩⟩, ⟨.polynomial 116, [59, 56], ⟨378, false, (267409/1000000)⟩⟩, ⟨.polynomial 66, [23], ⟨123, true, (217991/1000000)⟩⟩, ⟨.polynomial 68, [9], ⟨134, false, (709851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [79, 43, 106, 22, 81, 75], ⟨237, false, (594407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [65, 54, 40, 57, 43, 64], ⟨136, false, (291863/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [80, 95, 32, 58, 22, 97, 50], ⟨468, true, (201521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [81, 96, 33, 59, 19, 48, 10], ⟨568, true, (252683/1000000)⟩⟩]
def state72 : List Endpoint := [⟨568, true, (252683/1000000)⟩, ⟨468, true, (201521/1000000)⟩, ⟨136, false, (291863/1000000)⟩, ⟨237, false, (594407/1000000)⟩, ⟨134, false, (709851/1000000)⟩, ⟨123, true, (217991/1000000)⟩, ⟨378, false, (267409/1000000)⟩, ⟨59, true, (154013/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [82, 97, 34, 60, 18, 62, 86], ⟨678, true, (13871/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [60, 92, 44, 111, 84, 28], ⟨37, false, (292651/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [61, 93, 45, 112, 83, 23], ⟨78, false, (27821/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [62, 94, 46, 113, 49, 78, 5], ⟨137, false, (68607/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [63, 95, 47, 114, 29, 68], ⟨457, true, (23529/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [64, 96, 48, 115, 25, 5], ⟨578, true, (194707/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [65, 97, 49, 116, 50, 78, 71], ⟨178, false, (25333/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [66, 98, 50, 117, 38, 26], ⟨678, false, (20501/100000)⟩⟩]
def state73 : List Endpoint := [⟨678, false, (20501/100000)⟩, ⟨178, false, (25333/50000)⟩, ⟨578, true, (194707/1000000)⟩, ⟨457, true, (23529/250000)⟩, ⟨137, false, (68607/125000)⟩, ⟨78, false, (27821/50000)⟩, ⟨37, false, (292651/500000)⟩, ⟨678, true, (13871/100000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [89, 8, 39, 30, 117, 100, 17], ⟨169, true, (243421/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [90, 3, 27, 119, 60, 102], ⟨157, true, (12997/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [91, 4, 28, 120, 91], ⟨578, false, (43047/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [92, 5, 29, 121, 120, 103, 20], ⟨179, true, (135443/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 11, 43, 55, 37, 7, 108], ⟨456, true, (5959/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,8, true⟩, [10, 12, 44, 56, 57, 6], ⟨168, false, (107279/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,8, true⟩, [17, 71, 116, 70, 92, 20], ⟨368, false, (214121/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [92, 28, 48, 121, 123, 114, 63], ⟨368, true, (49231/500000)⟩⟩]
def state74 : List Endpoint := [⟨368, true, (49231/500000)⟩, ⟨368, false, (214121/1000000)⟩, ⟨168, false, (107279/500000)⟩, ⟨456, true, (5959/40000)⟩, ⟨179, true, (135443/1000000)⟩, ⟨578, false, (43047/125000)⟩, ⟨157, true, (12997/125000)⟩, ⟨169, true, (243421/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [93, 110, 56, 33, 124, 115, 64], ⟨378, true, (110617/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [90, 103, 111, 78, 62, 61, 126], ⟨17, true, (5483/50000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [76, 60, 109, 8, 119, 118, 54], ⟨347, true, (1343/6250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [77, 61, 110, 9, 115, 72, 20], ⟨478, true, (23093/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [92, 108, 20, 32, 48, 66, 70], ⟨36, true, (180511/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [93, 109, 21, 33, 72, 102], ⟨56, false, (7101/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [94, 110, 22, 34, 91, 26, 121], ⟨346, false, (3401/10000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [95, 111, 23, 35, 95], ⟨156, false, (239619/500000)⟩⟩]
def state75 : List Endpoint := [⟨156, false, (239619/500000)⟩, ⟨346, false, (3401/10000)⟩, ⟨56, false, (7101/15625)⟩, ⟨36, true, (180511/1000000)⟩, ⟨478, true, (23093/125000)⟩, ⟨347, true, (1343/6250)⟩, ⟨17, true, (5483/50000)⟩, ⟨378, true, (110617/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨156, false, (239619/500000)⟩, ⟨346, false, (3401/10000)⟩, ⟨56, false, (7101/15625)⟩, ⟨36, true, (180511/1000000)⟩, ⟨478, true, (23093/125000)⟩, ⟨347, true, (1343/6250)⟩, ⟨17, true, (5483/50000)⟩, ⟨378, true, (110617/1000000)⟩, ⟨368, true, (49231/500000)⟩, ⟨368, false, (214121/1000000)⟩, ⟨168, false, (107279/500000)⟩, ⟨456, true, (5959/40000)⟩, ⟨179, true, (135443/1000000)⟩, ⟨578, false, (43047/125000)⟩, ⟨157, true, (12997/125000)⟩, ⟨169, true, (243421/1000000)⟩, ⟨678, false, (20501/100000)⟩, ⟨178, false, (25333/50000)⟩, ⟨578, true, (194707/1000000)⟩, ⟨457, true, (23529/250000)⟩, ⟨137, false, (68607/125000)⟩, ⟨37, false, (292651/500000)⟩, ⟨678, true, (13871/100000)⟩, ⟨568, true, (252683/1000000)⟩, ⟨468, true, (201521/1000000)⟩, ⟨134, false, (709851/1000000)⟩, ⟨123, true, (217991/1000000)⟩, ⟨59, true, (154013/1000000)⟩, ⟨146, true, (77839/500000)⟩, ⟨178, true, (91719/250000)⟩, ⟨589, true, (75809/200000)⟩, ⟨156, true, (166567/500000)⟩, ⟨469, true, (11997/40000)⟩, ⟨289, true, (485773/1000000)⟩, ⟨259, true, (356047/1000000)⟩, ⟨568, false, (194287/500000)⟩, ⟨56, true, (329593/1000000)⟩, ⟨49, true, (37191/100000)⟩, ⟨234, true, (217991/1000000)⟩, ⟨268, true, (163903/1000000)⟩, ⟨68, true, (127421/1000000)⟩, ⟨356, true, (202381/1000000)⟩, ⟨47, true, (129823/1000000)⟩, ⟨379, true, (56539/500000)⟩, ⟨689, true, (36583/250000)⟩, ⟨136, true, (68689/500000)⟩, ⟨128, true, (15179/62500)⟩, ⟨167, true, (68339/500000)⟩, ⟨67, true, (143593/1000000)⟩, ⟨358, true, (28129/250000)⟩, ⟨237, true, (376921/1000000)⟩, ⟨25, true, (87109/200000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 28, 29, 31, 32, 34, 35, 36, 37, 39, 40, 43, 46, 47, 53, 54, 55, 56, 59, 61, 62, 63, 65, 66, 67, 73, 78, 79, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [55, 71, 23, 31, 30, 53], ⟨689, false, (283403/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [56, 30, 19, 15, 52, 97, 96], ⟨27, true, (254403/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 71, 74, 20, 43, 10, 82], ⟨367, true, (108933/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [20, 25, 74, 50, 29, 53, 94], ⟨236, true, (89667/500000)⟩⟩, ⟨.polynomial 0, [2, 97, 90], ⟨25, true, (440403/1000000)⟩⟩, ⟨.polynomial 126, [8, 41, 46], ⟨35, true, (142497/200000)⟩⟩, ⟨.polynomial 117, [9, 54, 3], ⟨37, true, (433037/1000000)⟩⟩, ⟨.polynomial 136, [49, 100, 26], ⟨45, true, (316939/1000000)⟩⟩]
def state76 : List Endpoint := [⟨45, true, (316939/1000000)⟩, ⟨37, true, (433037/1000000)⟩, ⟨35, true, (142497/200000)⟩, ⟨25, true, (440403/1000000)⟩, ⟨236, true, (89667/500000)⟩, ⟨367, true, (108933/1000000)⟩, ⟨27, true, (254403/1000000)⟩, ⟨689, false, (283403/1000000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 118, [102, 48, 32], ⟨48, true, (210971/500000)⟩⟩, ⟨.polynomial 70, [11, 102, 83], ⟨67, false, (16779/62500)⟩⟩, ⟨.polynomial 127, [46, 50, 33], ⟨58, true, (709697/1000000)⟩⟩, ⟨.polynomial 98, [59, 51, 33], ⟨78, true, (102431/250000)⟩⟩, ⟨.polynomial 72, [8, 97, 9], ⟨237, true, (381267/1000000)⟩⟩, ⟨.polynomial 99, [100, 52, 36], ⟨258, true, (254793/500000)⟩⟩, ⟨.polynomial 128, [99, 53, 36], ⟨278, true, (395613/1000000)⟩⟩, ⟨.polynomial 1, [20, 58, 92], ⟨349, true, (210479/500000)⟩⟩]
def state77 : List Endpoint := [⟨349, true, (210479/500000)⟩, ⟨278, true, (395613/1000000)⟩, ⟨258, true, (254793/500000)⟩, ⟨237, true, (381267/1000000)⟩, ⟨78, true, (102431/250000)⟩, ⟨58, true, (709697/1000000)⟩, ⟨67, false, (16779/62500)⟩, ⟨48, true, (210971/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 100, [61, 96, 31], ⟨139, true, (473799/1000000)⟩⟩, ⟨.polynomial 77, [36, 95, 31], ⟨145, true, (72773/250000)⟩⟩, ⟨.polynomial 78, [46, 42, 89], ⟨148, true, (450199/1000000)⟩⟩, ⟨.polynomial 2, [97, 96, 31], ⟨149, true, (321443/1000000)⟩⟩, ⟨.polynomial 79, [24, 97, 89], ⟨489, true, (46343/125000)⟩⟩, ⟨.polynomial 81, [39, 93, 90], ⟨589, true, (380707/1000000)⟩⟩, ⟨.polynomial 82, [69, 93, 44], ⟨178, true, (92097/250000)⟩⟩, ⟨.polynomial 83, [94, 38, 67], ⟨189, true, (482753/1000000)⟩⟩]
def state78 : List Endpoint := [⟨189, true, (482753/1000000)⟩, ⟨178, true, (92097/250000)⟩, ⟨589, true, (380707/1000000)⟩, ⟨489, true, (46343/125000)⟩, ⟨149, true, (321443/1000000)⟩, ⟨148, true, (450199/1000000)⟩, ⟨145, true, (72773/250000)⟩, ⟨139, true, (473799/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 101, [19, 116, 120, 51, 91], ⟨15, true, (24253/200000)⟩⟩, ⟨.polynomial 7, [122, 74, 19, 116, 87], ⟨38, true, (5183/50000)⟩⟩, ⟨.polynomial 102, [52, 75, 117, 107, 88], ⟨138, true, (60169/500000)⟩⟩, ⟨.polynomial 87, [111, 0, 109, 108, 52], ⟨358, true, (28237/250000)⟩⟩, ⟨.polynomial 88, [110, 108, 12, 36, 29], ⟨389, true, (147301/1000000)⟩⟩, ⟨.polynomial 89, [67, 10, 119, 111, 54], ⟨248, true, (204807/1000000)⟩⟩, ⟨.polynomial 134, [22, 104, 123, 41, 32], ⟨457, true, (95343/1000000)⟩⟩, ⟨.polynomial 104, [6, 49, 124, 107, 95], ⟨157, true, (417/4000)⟩⟩]
def state79 : List Endpoint := [⟨157, true, (417/4000)⟩, ⟨457, true, (95343/1000000)⟩, ⟨248, true, (204807/1000000)⟩, ⟨389, true, (147301/1000000)⟩, ⟨358, true, (28237/250000)⟩, ⟨138, true, (60169/500000)⟩, ⟨38, true, (5183/50000)⟩, ⟨15, true, (24253/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 13, [125, 55, 21, 106, 34], ⟨578, true, (98469/500000)⟩⟩, ⟨.polynomial 105, [129, 16, 125, 59, 92], ⟨13, true, (137077/1000000)⟩⟩, ⟨.polynomial 14, [130, 14, 126, 124, 93], ⟨14, true, (2568/15625)⟩⟩, ⟨.polynomial 106, [131, 11, 127, 81, 94], ⟨18, true, (7189/50000)⟩⟩, ⟨.polynomial 137, [72, 58, 76, 110, 71], ⟨67, true, (148151/1000000)⟩⟩, ⟨.polynomial 138, [30, 111, 130, 34, 27], ⟨357, true, (93873/500000)⟩⟩, ⟨.polynomial 139, [6, 60, 112, 15, 51], ⟨167, true, (5659/40000)⟩⟩, ⟨.polynomial 120, [65, 28, 12, 34, 130, 14, 105], ⟨128, true, (1573/6250)⟩⟩]
def state80 : List Endpoint := [⟨128, true, (1573/6250)⟩, ⟨167, true, (5659/40000)⟩, ⟨357, true, (93873/500000)⟩, ⟨67, true, (148151/1000000)⟩, ⟨18, true, (7189/50000)⟩, ⟨14, true, (2568/15625)⟩, ⟨13, true, (137077/1000000)⟩, ⟨578, true, (98469/500000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨128, true, (1573/6250)⟩, ⟨167, true, (5659/40000)⟩, ⟨357, true, (93873/500000)⟩, ⟨67, true, (148151/1000000)⟩, ⟨18, true, (7189/50000)⟩, ⟨14, true, (2568/15625)⟩, ⟨13, true, (137077/1000000)⟩, ⟨578, true, (98469/500000)⟩, ⟨157, true, (417/4000)⟩, ⟨457, true, (95343/1000000)⟩, ⟨248, true, (204807/1000000)⟩, ⟨389, true, (147301/1000000)⟩, ⟨358, true, (28237/250000)⟩, ⟨138, true, (60169/500000)⟩, ⟨38, true, (5183/50000)⟩, ⟨15, true, (24253/200000)⟩, ⟨189, true, (482753/1000000)⟩, ⟨178, true, (92097/250000)⟩, ⟨589, true, (380707/1000000)⟩, ⟨489, true, (46343/125000)⟩, ⟨148, true, (450199/1000000)⟩, ⟨145, true, (72773/250000)⟩, ⟨278, true, (395613/1000000)⟩, ⟨258, true, (254793/500000)⟩, ⟨237, true, (381267/1000000)⟩, ⟨78, true, (102431/250000)⟩, ⟨58, true, (709697/1000000)⟩, ⟨48, true, (210971/500000)⟩, ⟨35, true, (142497/200000)⟩, ⟨25, true, (440403/1000000)⟩, ⟨236, true, (89667/500000)⟩, ⟨367, true, (108933/1000000)⟩, ⟨689, false, (283403/1000000)⟩, ⟨156, false, (239619/500000)⟩, ⟨56, false, (7101/15625)⟩, ⟨36, true, (180511/1000000)⟩, ⟨478, true, (23093/125000)⟩, ⟨17, true, (5483/50000)⟩, ⟨378, true, (110617/1000000)⟩, ⟨368, true, (49231/500000)⟩, ⟨368, false, (214121/1000000)⟩, ⟨168, false, (107279/500000)⟩, ⟨456, true, (5959/40000)⟩, ⟨169, true, (243421/1000000)⟩, ⟨678, false, (20501/100000)⟩, ⟨178, false, (25333/50000)⟩, ⟨137, false, (68607/125000)⟩, ⟨37, false, (292651/500000)⟩, ⟨678, true, (13871/100000)⟩, ⟨568, true, (252683/1000000)⟩, ⟨468, true, (201521/1000000)⟩, ⟨123, true, (217991/1000000)⟩, ⟨59, true, (154013/1000000)⟩, ⟨469, true, (11997/40000)⟩, ⟨289, true, (485773/1000000)⟩, ⟨259, true, (356047/1000000)⟩, ⟨56, true, (329593/1000000)⟩, ⟨49, true, (37191/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 28, 29, 31, 34, 35, 36, 37, 39, 40, 42, 43, 44, 46, 47, 48, 49, 50, 51, 55, 56, 57, 60, 61, 62, 63, 64, 66, 67, 72, 73, 74, 76, 77, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 131, [22, 52, 75, 29, 54, 99, 70], ⟨279, true, (173919/1000000)⟩⟩, ⟨.polynomial 24, [78, 29, 40, 16, 14, 57, 71], ⟨136, true, (69693/500000)⟩⟩, ⟨.polynomial 107, [41, 54, 13, 58, 88, 28, 74], ⟨689, true, (37271/250000)⟩⟩, ⟨.polynomial 108, [41, 55, 78, 31, 14, 102, 73], ⟨379, true, (114709/1000000)⟩⟩, ⟨.polynomial 109, [20, 103, 22, 41, 85, 29, 65], ⟨79, true, (6049/40000)⟩⟩, ⟨.polynomial 122, [32, 91, 24, 40, 62, 44, 74], ⟨346, true, (188421/1000000)⟩⟩, ⟨.polynomial 35, [11, 13, 90, 32, 43, 91, 67], ⟨47, true, (131609/1000000)⟩⟩, ⟨.polynomial 110, [36, 24, 30, 44, 108, 15, 77], ⟨127, true, (139139/500000)⟩⟩]
def state81 : List Endpoint := [⟨127, true, (139139/500000)⟩, ⟨47, true, (131609/1000000)⟩, ⟨346, true, (188421/1000000)⟩, ⟨79, true, (6049/40000)⟩, ⟨379, true, (114709/1000000)⟩, ⟨689, true, (37271/250000)⟩, ⟨136, true, (69693/500000)⟩, ⟨279, true, (173919/1000000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 37, [64, 24, 87, 12, 60, 85, 69], ⟨69, true, (258873/1000000)⟩⟩, ⟨.polynomial 38, [102, 25, 88, 9, 64, 86, 70], ⟨269, true, (89843/500000)⟩⟩, ⟨.polynomial 132, [90, 23, 41, 92, 12, 87, 55], ⟨356, true, (205761/1000000)⟩⟩, ⟨.polynomial 123, [32, 59, 31, 91, 96, 12, 72], ⟨467, true, (115651/1000000)⟩⟩, ⟨.polynomial 43, [40, 89, 27, 51, 18, 61, 76], ⟨68, true, (129687/1000000)⟩⟩, ⟨.polynomial 135, [64, 61, 5, 52, 37, 90, 59], ⟨268, true, (10601/62500)⟩⟩, ⟨.polynomial 95, [102, 4, 24, 100, 111, 67, 46], ⟨234, true, (112297/500000)⟩⟩, ⟨.polynomial 111, [50, 71, 4], ⟨35, true, (143173/200000)⟩⟩]
def state82 : List Endpoint := [⟨35, true, (143173/200000)⟩, ⟨234, true, (112297/500000)⟩, ⟨268, true, (10601/62500)⟩, ⟨68, true, (129687/1000000)⟩, ⟨467, true, (115651/1000000)⟩, ⟨356, true, (205761/1000000)⟩, ⟨269, true, (89843/500000)⟩, ⟨69, true, (258873/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 133, [63, 19, 47], ⟨36, false, (164109/500000)⟩⟩, ⟨.polynomial 133, [52, 20, 48], ⟨37, true, (87519/200000)⟩⟩, ⟨.polynomial 47, [11, 117, 27], ⟨45, true, (19997/62500)⟩⟩, ⟨.polynomial 48, [119, 6, 69], ⟨48, true, (26513/62500)⟩⟩, ⟨.polynomial 113, [13, 15, 103], ⟨49, true, (187917/500000)⟩⟩, ⟨.polynomial 49, [120, 24, 101], ⟨56, true, (334151/1000000)⟩⟩, ⟨.polynomial 96, [0, 92, 71], ⟨68, false, (129377/500000)⟩⟩, ⟨.polynomial 96, [1, 10, 72], ⟨58, true, (716521/1000000)⟩⟩]
def state83 : List Endpoint := [⟨58, true, (716521/1000000)⟩, ⟨68, false, (129377/500000)⟩, ⟨56, true, (334151/1000000)⟩, ⟨49, true, (187917/500000)⟩, ⟨48, true, (26513/62500)⟩, ⟨45, true, (19997/62500)⟩, ⟨37, true, (87519/200000)⟩, ⟨36, false, (164109/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 96, [2, 94, 11], ⟨568, false, (1527/4000)⟩⟩, ⟨.polynomial 50, [28, 12, 73], ⟨78, true, (104137/250000)⟩⟩, ⟨.polynomial 125, [121, 117, 14], ⟨247, true, (301651/1000000)⟩⟩, ⟨.polynomial 52, [119, 26, 105], ⟨259, true, (359919/1000000)⟩⟩, ⟨.polynomial 53, [14, 18, 25], ⟨289, true, (249193/500000)⟩⟩, ⟨.polynomial 115, [38, 113, 37], ⟨145, true, (292593/1000000)⟩⟩, ⟨.polynomial 57, [18, 113, 106], ⟨469, true, (301651/1000000)⟩⟩, ⟨.polynomial 59, [39, 111, 32], ⟨156, true, (13549/40000)⟩⟩]
def state84 : List Endpoint := [⟨156, true, (13549/40000)⟩, ⟨469, true, (301651/1000000)⟩, ⟨145, true, (292593/1000000)⟩, ⟨289, true, (249193/500000)⟩, ⟨259, true, (359919/1000000)⟩, ⟨247, true, (301651/1000000)⟩, ⟨78, true, (104137/250000)⟩, ⟨568, false, (1527/4000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 61, [39, 110, 107], ⟨589, true, (191469/500000)⟩⟩, ⟨.polynomial 62, [34, 110, 81], ⟨178, true, (74637/200000)⟩⟩, ⟨.polynomial 63, [111, 77, 31], ⟨189, true, (97101/200000)⟩⟩, ⟨.polynomial 64, [4, 98], ⟨146, true, (78287/500000)⟩⟩, ⟨.polynomial 97, [115, 70], ⟨59, true, (31011/200000)⟩⟩, ⟨.polynomial 116, [81, 77], ⟨378, false, (259279/1000000)⟩⟩, ⟨.polynomial 66, [23], ⟨123, true, (112297/500000)⟩⟩, ⟨.polynomial 68, [9], ⟨134, false, (707407/1000000)⟩⟩]
def state85 : List Endpoint := [⟨134, false, (707407/1000000)⟩, ⟨123, true, (112297/500000)⟩, ⟨378, false, (259279/1000000)⟩, ⟨59, true, (31011/200000)⟩, ⟨146, true, (78287/500000)⟩, ⟨189, true, (97101/200000)⟩, ⟨178, true, (74637/200000)⟩, ⟨589, true, (191469/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨134, false, (707407/1000000)⟩, ⟨123, true, (112297/500000)⟩, ⟨378, false, (259279/1000000)⟩, ⟨59, true, (31011/200000)⟩, ⟨146, true, (78287/500000)⟩, ⟨189, true, (97101/200000)⟩, ⟨178, true, (74637/200000)⟩, ⟨589, true, (191469/500000)⟩, ⟨156, true, (13549/40000)⟩, ⟨469, true, (301651/1000000)⟩, ⟨289, true, (249193/500000)⟩, ⟨259, true, (359919/1000000)⟩, ⟨247, true, (301651/1000000)⟩, ⟨78, true, (104137/250000)⟩, ⟨568, false, (1527/4000)⟩, ⟨58, true, (716521/1000000)⟩, ⟨68, false, (129377/500000)⟩, ⟨56, true, (334151/1000000)⟩, ⟨49, true, (187917/500000)⟩, ⟨48, true, (26513/62500)⟩, ⟨45, true, (19997/62500)⟩, ⟨37, true, (87519/200000)⟩, ⟨36, false, (164109/500000)⟩, ⟨35, true, (143173/200000)⟩, ⟨268, true, (10601/62500)⟩, ⟨68, true, (129687/1000000)⟩, ⟨356, true, (205761/1000000)⟩, ⟨269, true, (89843/500000)⟩, ⟨69, true, (258873/1000000)⟩, ⟨47, true, (131609/1000000)⟩, ⟨346, true, (188421/1000000)⟩, ⟨379, true, (114709/1000000)⟩, ⟨689, true, (37271/250000)⟩, ⟨136, true, (69693/500000)⟩, ⟨279, true, (173919/1000000)⟩, ⟨128, true, (1573/6250)⟩, ⟨167, true, (5659/40000)⟩, ⟨357, true, (93873/500000)⟩, ⟨67, true, (148151/1000000)⟩, ⟨18, true, (7189/50000)⟩, ⟨14, true, (2568/15625)⟩, ⟨13, true, (137077/1000000)⟩, ⟨389, true, (147301/1000000)⟩, ⟨358, true, (28237/250000)⟩, ⟨38, true, (5183/50000)⟩, ⟨15, true, (24253/200000)⟩, ⟨489, true, (46343/125000)⟩, ⟨148, true, (450199/1000000)⟩, ⟨237, true, (381267/1000000)⟩, ⟨25, true, (440403/1000000)⟩, ⟨236, true, (89667/500000)⟩, ⟨367, true, (108933/1000000)⟩, ⟨156, false, (239619/500000)⟩, ⟨56, false, (7101/15625)⟩, ⟨36, true, (180511/1000000)⟩, ⟨478, true, (23093/125000)⟩, ⟨378, true, (110617/1000000)⟩, ⟨168, false, (107279/500000)⟩, ⟨456, true, (5959/40000)⟩, ⟨137, false, (68607/125000)⟩, ⟨37, false, (292651/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨489, false, (331563190349/500000000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 51, 52, 54, 55, 59, 60, 64, 69, 70, 71, 73, 74, 75, 76, 78, 81, 82, 86, 87, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [75, 37, 102, 21, 77, 71], ⟨237, false, (592761/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [61, 52, 39, 55, 42, 60], ⟨136, false, (282269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [76, 91, 30, 56, 21, 93, 48], ⟨468, true, (101707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [77, 92, 31, 57, 18, 46, 10], ⟨568, true, (32001/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [78, 93, 32, 58, 17, 60, 82], ⟨678, true, (140269/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [58, 88, 43, 107, 80, 27], ⟨37, false, (116229/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [59, 89, 44, 108, 79, 22], ⟨78, false, (276231/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [60, 90, 45, 109, 48, 74, 5], ⟨137, false, (135923/250000)⟩⟩]
def state86 : List Endpoint := [⟨137, false, (135923/250000)⟩, ⟨78, false, (276231/500000)⟩, ⟨37, false, (116229/200000)⟩, ⟨678, true, (140269/1000000)⟩, ⟨568, true, (32001/125000)⟩, ⟨468, true, (101707/500000)⟩, ⟨136, false, (282269/1000000)⟩, ⟨237, false, (592761/1000000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [61, 91, 46, 110, 28, 66], ⟨457, true, (95959/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [62, 92, 47, 111, 24, 5], ⟨578, true, (39803/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [63, 93, 48, 112, 49, 74, 67], ⟨178, false, (501787/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [64, 94, 49, 113, 36, 25], ⟨678, false, (49743/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [85, 8, 37, 29, 113, 96, 17], ⟨169, true, (124053/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [86, 3, 26, 115, 58, 98], ⟨157, true, (26217/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [87, 4, 27, 116, 87], ⟨578, false, (8401/25000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [88, 5, 28, 117, 116, 99, 20], ⟨179, true, (17021/125000)⟩⟩]
def state87 : List Endpoint := [⟨179, true, (17021/125000)⟩, ⟨578, false, (8401/25000)⟩, ⟨157, true, (26217/250000)⟩, ⟨169, true, (124053/500000)⟩, ⟨678, false, (49743/250000)⟩, ⟨178, false, (501787/1000000)⟩, ⟨578, true, (39803/200000)⟩, ⟨457, true, (95959/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 11, 41, 54, 36, 7, 104], ⟨456, true, (151317/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,8, true⟩, [10, 12, 42, 55, 56, 6], ⟨168, false, (101659/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,8, true⟩, [17, 69, 112, 68, 88, 20], ⟨368, false, (2607/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [88, 28, 46, 117, 119, 110, 61], ⟨368, true, (24701/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [89, 106, 54, 32, 120, 111, 62], ⟨378, true, (4473/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [86, 99, 107, 76, 61, 60, 122], ⟨17, true, (6883/62500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [74, 58, 105, 8, 115, 114, 52], ⟨347, true, (21609/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [75, 59, 106, 9, 111, 70, 20], ⟨478, true, (93239/500000)⟩⟩]
def state88 : List Endpoint := [⟨478, true, (93239/500000)⟩, ⟨347, true, (21609/100000)⟩, ⟨17, true, (6883/62500)⟩, ⟨378, true, (4473/40000)⟩, ⟨368, true, (24701/250000)⟩, ⟨368, false, (2607/12500)⟩, ⟨168, false, (101659/500000)⟩, ⟨456, true, (151317/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨478, true, (93239/500000)⟩, ⟨347, true, (21609/100000)⟩, ⟨17, true, (6883/62500)⟩, ⟨378, true, (4473/40000)⟩, ⟨368, true, (24701/250000)⟩, ⟨368, false, (2607/12500)⟩, ⟨168, false, (101659/500000)⟩, ⟨456, true, (151317/1000000)⟩, ⟨179, true, (17021/125000)⟩, ⟨578, false, (8401/25000)⟩, ⟨157, true, (26217/250000)⟩, ⟨169, true, (124053/500000)⟩, ⟨678, false, (49743/250000)⟩, ⟨178, false, (501787/1000000)⟩, ⟨578, true, (39803/200000)⟩, ⟨457, true, (95959/1000000)⟩, ⟨137, false, (135923/250000)⟩, ⟨37, false, (116229/200000)⟩, ⟨678, true, (140269/1000000)⟩, ⟨568, true, (32001/125000)⟩, ⟨468, true, (101707/500000)⟩, ⟨134, false, (707407/1000000)⟩, ⟨123, true, (112297/500000)⟩, ⟨378, false, (259279/1000000)⟩, ⟨59, true, (31011/200000)⟩, ⟨146, true, (78287/500000)⟩, ⟨178, true, (74637/200000)⟩, ⟨589, true, (191469/500000)⟩, ⟨156, true, (13549/40000)⟩, ⟨469, true, (301651/1000000)⟩, ⟨289, true, (249193/500000)⟩, ⟨259, true, (359919/1000000)⟩, ⟨56, true, (334151/1000000)⟩, ⟨49, true, (187917/500000)⟩, ⟨35, true, (143173/200000)⟩, ⟨268, true, (10601/62500)⟩, ⟨68, true, (129687/1000000)⟩, ⟨356, true, (205761/1000000)⟩, ⟨47, true, (131609/1000000)⟩, ⟨379, true, (114709/1000000)⟩, ⟨689, true, (37271/250000)⟩, ⟨136, true, (69693/500000)⟩, ⟨128, true, (1573/6250)⟩, ⟨167, true, (5659/40000)⟩, ⟨67, true, (148151/1000000)⟩, ⟨13, true, (137077/1000000)⟩, ⟨358, true, (28237/250000)⟩, ⟨38, true, (5183/50000)⟩, ⟨15, true, (24253/200000)⟩, ⟨237, true, (381267/1000000)⟩, ⟨25, true, (440403/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 41, 42, 47, 48, 49, 50, 53, 55, 56, 57, 59, 60, 62, 65, 67, 68, 69, 72, 73, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [54, 69, 19, 28, 34, 45, 47], ⟨36, true, (183049/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [55, 70, 20, 29, 49, 63], ⟨56, false, (225101/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [56, 71, 21, 30, 53, 23, 82], ⟨346, false, (166747/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [57, 72, 22, 31, 57], ⟨156, false, (475913/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [58, 73, 23, 32, 31, 56], ⟨689, false, (34799/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [59, 31, 19, 15, 55, 99, 98], ⟨27, true, (129649/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 73, 76, 20, 43, 10, 84], ⟨367, true, (109449/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [20, 25, 76, 50, 29, 56, 96], ⟨236, true, (45803/250000)⟩⟩]
def state89 : List Endpoint := [⟨236, true, (45803/250000)⟩, ⟨367, true, (109449/1000000)⟩, ⟨27, true, (129649/500000)⟩, ⟨689, false, (34799/125000)⟩, ⟨156, false, (475913/1000000)⟩, ⟨346, false, (166747/500000)⟩, ⟨56, false, (225101/500000)⟩, ⟨36, true, (183049/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 0, [2, 99, 92], ⟨25, true, (222649/500000)⟩⟩, ⟨.polynomial 126, [8, 41, 46], ⟨35, true, (722961/1000000)⟩⟩, ⟨.polynomial 117, [9, 54, 3], ⟨37, true, (440649/1000000)⟩⟩, ⟨.polynomial 136, [49, 102, 26], ⟨45, true, (40071/125000)⟩⟩, ⟨.polynomial 118, [104, 48, 32], ⟨48, true, (426101/1000000)⟩⟩, ⟨.polynomial 70, [11, 104, 85], ⟨67, false, (132101/500000)⟩⟩, ⟨.polynomial 127, [46, 50, 33], ⟨58, true, (359923/500000)⟩⟩, ⟨.polynomial 98, [59, 51, 33], ⟨78, true, (418107/1000000)⟩⟩]
def state90 : List Endpoint := [⟨78, true, (418107/1000000)⟩, ⟨58, true, (359923/500000)⟩, ⟨67, false, (132101/500000)⟩, ⟨48, true, (426101/1000000)⟩, ⟨45, true, (40071/125000)⟩, ⟨37, true, (440649/1000000)⟩, ⟨35, true, (722961/1000000)⟩, ⟨25, true, (222649/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 72, [8, 99, 9], ⟨237, true, (385661/1000000)⟩⟩, ⟨.polynomial 99, [102, 52, 36], ⟨258, true, (16207/31250)⟩⟩, ⟨.polynomial 128, [101, 53, 36], ⟨278, true, (80577/200000)⟩⟩, ⟨.polynomial 1, [20, 58, 94], ⟨349, true, (423799/1000000)⟩⟩, ⟨.polynomial 100, [61, 98, 31], ⟨139, true, (120123/250000)⟩⟩, ⟨.polynomial 77, [36, 97, 31], ⟨145, true, (293827/1000000)⟩⟩, ⟨.polynomial 78, [47, 42, 91], ⟨148, true, (113247/250000)⟩⟩, ⟨.polynomial 2, [99, 98, 31], ⟨149, true, (40271/125000)⟩⟩]
def state91 : List Endpoint := [⟨149, true, (40271/125000)⟩, ⟨148, true, (113247/250000)⟩, ⟨145, true, (293827/1000000)⟩, ⟨139, true, (120123/250000)⟩, ⟨349, true, (423799/1000000)⟩, ⟨278, true, (80577/200000)⟩, ⟨258, true, (16207/31250)⟩, ⟨237, true, (385661/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 79, [24, 99, 91], ⟨489, true, (186239/500000)⟩⟩, ⟨.polynomial 81, [39, 95, 92], ⟨589, true, (77003/200000)⟩⟩, ⟨.polynomial 82, [69, 95, 44], ⟨178, true, (46843/125000)⟩⟩, ⟨.polynomial 83, [96, 38, 67], ⟨189, true, (49019/100000)⟩⟩, ⟨.polynomial 101, [19, 118, 122, 52, 93], ⟨15, true, (30619/250000)⟩⟩, ⟨.polynomial 7, [124, 75, 19, 118, 89], ⟨38, true, (105031/1000000)⟩⟩, ⟨.polynomial 102, [52, 76, 119, 109, 90], ⟨138, true, (121473/1000000)⟩⟩, ⟨.polynomial 87, [113, 0, 111, 110, 52], ⟨358, true, (56773/500000)⟩⟩]
def state92 : List Endpoint := [⟨358, true, (56773/500000)⟩, ⟨138, true, (121473/1000000)⟩, ⟨38, true, (105031/1000000)⟩, ⟨15, true, (30619/250000)⟩, ⟨189, true, (49019/100000)⟩, ⟨178, true, (46843/125000)⟩, ⟨589, true, (77003/200000)⟩, ⟨489, true, (186239/500000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 88, [112, 110, 12, 36, 29], ⟨389, true, (151493/1000000)⟩⟩, ⟨.polynomial 134, [21, 105, 124, 40, 31], ⟨457, true, (97479/1000000)⟩⟩, ⟨.polynomial 104, [5, 48, 125, 108, 96], ⟨157, true, (105153/1000000)⟩⟩, ⟨.polynomial 13, [126, 54, 20, 107, 33], ⟨578, true, (100793/500000)⟩⟩, ⟨.polynomial 105, [130, 15, 126, 58, 93], ⟨13, true, (139711/1000000)⟩⟩, ⟨.polynomial 14, [131, 13, 127, 125, 94], ⟨14, true, (32899/200000)⟩⟩, ⟨.polynomial 106, [132, 10, 128, 80, 95], ⟨18, true, (147/1000)⟩⟩, ⟨.polynomial 138, [28, 111, 130, 32, 25], ⟨357, true, (48409/250000)⟩⟩]
def state93 : List Endpoint := [⟨357, true, (48409/250000)⟩, ⟨18, true, (147/1000)⟩, ⟨14, true, (32899/200000)⟩, ⟨13, true, (139711/1000000)⟩, ⟨578, true, (100793/500000)⟩, ⟨157, true, (105153/1000000)⟩, ⟨457, true, (97479/1000000)⟩, ⟨389, true, (151493/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨357, true, (48409/250000)⟩, ⟨18, true, (147/1000)⟩, ⟨14, true, (32899/200000)⟩, ⟨13, true, (139711/1000000)⟩, ⟨578, true, (100793/500000)⟩, ⟨157, true, (105153/1000000)⟩, ⟨457, true, (97479/1000000)⟩, ⟨389, true, (151493/1000000)⟩, ⟨358, true, (56773/500000)⟩, ⟨138, true, (121473/1000000)⟩, ⟨38, true, (105031/1000000)⟩, ⟨15, true, (30619/250000)⟩, ⟨189, true, (49019/100000)⟩, ⟨178, true, (46843/125000)⟩, ⟨589, true, (77003/200000)⟩, ⟨489, true, (186239/500000)⟩, ⟨148, true, (113247/250000)⟩, ⟨145, true, (293827/1000000)⟩, ⟨139, true, (120123/250000)⟩, ⟨278, true, (80577/200000)⟩, ⟨258, true, (16207/31250)⟩, ⟨237, true, (385661/1000000)⟩, ⟨78, true, (418107/1000000)⟩, ⟨58, true, (359923/500000)⟩, ⟨48, true, (426101/1000000)⟩, ⟨37, true, (440649/1000000)⟩, ⟨35, true, (722961/1000000)⟩, ⟨25, true, (222649/500000)⟩, ⟨236, true, (45803/250000)⟩, ⟨367, true, (109449/1000000)⟩, ⟨689, false, (34799/125000)⟩, ⟨156, false, (475913/1000000)⟩, ⟨56, false, (225101/500000)⟩, ⟨36, true, (183049/1000000)⟩, ⟨478, true, (93239/500000)⟩, ⟨347, true, (21609/100000)⟩, ⟨17, true, (6883/62500)⟩, ⟨378, true, (4473/40000)⟩, ⟨368, true, (24701/250000)⟩, ⟨368, false, (2607/12500)⟩, ⟨168, false, (101659/500000)⟩, ⟨456, true, (151317/1000000)⟩, ⟨578, false, (8401/25000)⟩, ⟨169, true, (124053/500000)⟩, ⟨678, false, (49743/250000)⟩, ⟨178, false, (501787/1000000)⟩, ⟨137, false, (135923/250000)⟩, ⟨37, false, (116229/200000)⟩, ⟨678, true, (140269/1000000)⟩, ⟨568, true, (32001/125000)⟩, ⟨468, true, (101707/500000)⟩, ⟨134, false, (707407/1000000)⟩, ⟨123, true, (112297/500000)⟩, ⟨378, false, (259279/1000000)⟩, ⟨59, true, (31011/200000)⟩, ⟨469, true, (301651/1000000)⟩, ⟨289, true, (249193/500000)⟩, ⟨259, true, (359919/1000000)⟩, ⟨56, true, (334151/1000000)⟩, ⟨49, true, (187917/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 69, 70, 71, 72, 73, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 140, [99, 48, 22, 81, 42], ⟨67, true, (38633/250000)⟩⟩, ⟨.polynomial 139, [6, 49, 82, 14, 43], ⟨167, true, (36901/250000)⟩⟩, ⟨.polynomial 141, [99, 36, 21, 90, 55], ⟨248, true, (52849/250000)⟩⟩, ⟨.polynomial 120, [55, 26, 12, 30, 100, 14, 76], ⟨128, true, (261073/1000000)⟩⟩, ⟨.polynomial 131, [23, 58, 80, 31, 60, 103, 75], ⟨279, true, (35533/200000)⟩⟩, ⟨.polynomial 24, [83, 31, 43, 16, 14, 63, 76], ⟨136, true, (70913/500000)⟩⟩, ⟨.polynomial 107, [44, 60, 13, 64, 93, 29, 79], ⟨689, true, (152729/1000000)⟩⟩, ⟨.polynomial 108, [44, 61, 83, 33, 14, 106, 78], ⟨379, true, (2917/25000)⟩⟩]
def state94 : List Endpoint := [⟨379, true, (2917/25000)⟩, ⟨689, true, (152729/1000000)⟩, ⟨136, true, (70913/500000)⟩, ⟨279, true, (35533/200000)⟩, ⟨128, true, (261073/1000000)⟩, ⟨248, true, (52849/250000)⟩, ⟨167, true, (36901/250000)⟩, ⟨67, true, (38633/250000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 109, [20, 107, 22, 44, 90, 30, 71], ⟨79, true, (153799/1000000)⟩⟩, ⟨.polynomial 122, [33, 96, 24, 42, 68, 47, 79], ⟨346, true, (191271/1000000)⟩⟩, ⟨.polynomial 35, [12, 14, 95, 33, 46, 96, 73], ⟨47, true, (133767/1000000)⟩⟩, ⟨.polynomial 110, [38, 24, 31, 47, 112, 16, 82], ⟨127, true, (17837/62500)⟩⟩, ⟨.polynomial 37, [70, 24, 92, 13, 66, 90, 75], ⟨69, true, (265759/1000000)⟩⟩, ⟨.polynomial 38, [106, 25, 93, 9, 70, 91, 76], ⟨269, true, (92069/500000)⟩⟩, ⟨.polynomial 132, [95, 23, 43, 97, 14, 92, 59], ⟨356, true, (8391/40000)⟩⟩, ⟨.polynomial 123, [32, 63, 31, 96, 101, 13, 78], ⟨467, true, (117671/1000000)⟩⟩]
def state95 : List Endpoint := [⟨467, true, (117671/1000000)⟩, ⟨356, true, (8391/40000)⟩, ⟨269, true, (92069/500000)⟩, ⟨69, true, (265759/1000000)⟩, ⟨127, true, (17837/62500)⟩, ⟨47, true, (133767/1000000)⟩, ⟨346, true, (191271/1000000)⟩, ⟨79, true, (153799/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 43, [42, 94, 27, 54, 19, 65, 81], ⟨68, true, (13229/100000)⟩⟩, ⟨.polynomial 135, [69, 65, 5, 55, 38, 95, 63], ⟨268, true, (7031/40000)⟩⟩, ⟨.polynomial 95, [106, 4, 15, 105, 115, 73, 48], ⟨234, true, (116451/500000)⟩⟩, ⟨.polynomial 112, [44, 118, 19], ⟨35, true, (145457/200000)⟩⟩, ⟨.polynomial 133, [53, 19, 49], ⟨37, true, (44703/100000)⟩⟩, ⟨.polynomial 47, [10, 120, 27], ⟨45, true, (162123/500000)⟩⟩, ⟨.polynomial 48, [122, 5, 72], ⟨48, true, (13397/31250)⟩⟩, ⟨.polynomial 113, [12, 14, 107], ⟨49, true, (190283/500000)⟩⟩]
def state96 : List Endpoint := [⟨49, true, (190283/500000)⟩, ⟨48, true, (13397/31250)⟩, ⟨45, true, (162123/500000)⟩, ⟨37, true, (44703/100000)⟩, ⟨35, true, (145457/200000)⟩, ⟨234, true, (116451/500000)⟩, ⟨268, true, (7031/40000)⟩, ⟨68, true, (13229/100000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 49, [123, 23, 105], ⟨56, true, (85133/250000)⟩⟩, ⟨.polynomial 96, [0, 96, 74], ⟨68, false, (31131/125000)⟩⟩, ⟨.polynomial 96, [1, 9, 75], ⟨58, true, (72883/100000)⟩⟩, ⟨.polynomial 96, [2, 98, 10], ⟨568, false, (186383/500000)⟩⟩, ⟨.polynomial 50, [27, 11, 76], ⟨78, true, (427091/1000000)⟩⟩, ⟨.polynomial 125, [124, 120, 13], ⟨247, true, (303671/1000000)⟩⟩, ⟨.polynomial 52, [122, 25, 109], ⟨259, true, (72733/200000)⟩⟩, ⟨.polynomial 53, [13, 17, 24], ⟨289, true, (256321/500000)⟩⟩]
def state97 : List Endpoint := [⟨289, true, (256321/500000)⟩, ⟨259, true, (72733/200000)⟩, ⟨247, true, (303671/1000000)⟩, ⟨78, true, (427091/1000000)⟩, ⟨568, false, (186383/500000)⟩, ⟨58, true, (72883/100000)⟩, ⟨68, false, (31131/125000)⟩, ⟨56, true, (85133/250000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 142, [83, 50, 96], ⟨349, false, (718919/1000000)⟩⟩, ⟨.polynomial 55, [27, 62, 31], ⟨137, true, (398879/1000000)⟩⟩, ⟨.polynomial 115, [40, 119, 39], ⟨145, true, (18477/62500)⟩⟩, ⟨.polynomial 57, [19, 119, 112], ⟨469, true, (303671/1000000)⟩⟩, ⟨.polynomial 59, [41, 117, 34], ⟨156, true, (345757/1000000)⟩⟩, ⟨.polynomial 60, [0, 86, 115], ⟨158, true, (138953/200000)⟩⟩, ⟨.polynomial 61, [42, 117, 114], ⟨589, true, (193793/500000)⟩⟩, ⟨.polynomial 62, [37, 117, 87], ⟨178, true, (380873/1000000)⟩⟩]
def state98 : List Endpoint := [⟨178, true, (380873/1000000)⟩, ⟨589, true, (193793/500000)⟩, ⟨158, true, (138953/200000)⟩, ⟨156, true, (345757/1000000)⟩, ⟨469, true, (303671/1000000)⟩, ⟨145, true, (18477/62500)⟩, ⟨137, true, (398879/1000000)⟩, ⟨349, false, (718919/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨178, true, (380873/1000000)⟩, ⟨589, true, (193793/500000)⟩, ⟨158, true, (138953/200000)⟩, ⟨156, true, (345757/1000000)⟩, ⟨469, true, (303671/1000000)⟩, ⟨145, true, (18477/62500)⟩, ⟨137, true, (398879/1000000)⟩, ⟨349, false, (718919/1000000)⟩, ⟨289, true, (256321/500000)⟩, ⟨259, true, (72733/200000)⟩, ⟨247, true, (303671/1000000)⟩, ⟨78, true, (427091/1000000)⟩, ⟨568, false, (186383/500000)⟩, ⟨58, true, (72883/100000)⟩, ⟨68, false, (31131/125000)⟩, ⟨56, true, (85133/250000)⟩, ⟨49, true, (190283/500000)⟩, ⟨48, true, (13397/31250)⟩, ⟨45, true, (162123/500000)⟩, ⟨37, true, (44703/100000)⟩, ⟨35, true, (145457/200000)⟩, ⟨234, true, (116451/500000)⟩, ⟨268, true, (7031/40000)⟩, ⟨68, true, (13229/100000)⟩, ⟨356, true, (8391/40000)⟩, ⟨269, true, (92069/500000)⟩, ⟨69, true, (265759/1000000)⟩, ⟨47, true, (133767/1000000)⟩, ⟨346, true, (191271/1000000)⟩, ⟨379, true, (2917/25000)⟩, ⟨689, true, (152729/1000000)⟩, ⟨136, true, (70913/500000)⟩, ⟨279, true, (35533/200000)⟩, ⟨128, true, (261073/1000000)⟩, ⟨167, true, (36901/250000)⟩, ⟨67, true, (38633/250000)⟩, ⟨357, true, (48409/250000)⟩, ⟨18, true, (147/1000)⟩, ⟨14, true, (32899/200000)⟩, ⟨13, true, (139711/1000000)⟩, ⟨389, true, (151493/1000000)⟩, ⟨358, true, (56773/500000)⟩, ⟨38, true, (105031/1000000)⟩, ⟨15, true, (30619/250000)⟩, ⟨489, true, (186239/500000)⟩, ⟨148, true, (113247/250000)⟩, ⟨237, true, (385661/1000000)⟩, ⟨25, true, (222649/500000)⟩, ⟨236, true, (45803/250000)⟩, ⟨367, true, (109449/1000000)⟩, ⟨156, false, (475913/1000000)⟩, ⟨56, false, (225101/500000)⟩, ⟨36, true, (183049/1000000)⟩, ⟨347, true, (21609/100000)⟩, ⟨378, true, (4473/40000)⟩, ⟨368, false, (2607/12500)⟩, ⟨168, false, (101659/500000)⟩, ⟨456, true, (151317/1000000)⟩, ⟨169, true, (124053/500000)⟩, ⟨678, false, (49743/250000)⟩, ⟨137, false, (135923/250000)⟩, ⟨37, false, (116229/200000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨238, false, (25580230559/125000000000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨23, false, (105926601933/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 47, 48, 50, 51, 55, 56, 61, 67, 68, 69, 71, 72, 73, 75, 77, 79, 80, 81, 83, 84, 86, 87, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 63, [80, 58, 30], ⟨189, true, (98767/200000)⟩⟩, ⟨.polynomial 64, [5, 67], ⟨146, true, (78811/500000)⟩⟩, ⟨.polynomial 97, [84, 53], ⟨59, true, (156217/1000000)⟩⟩, ⟨.polynomial 116, [62, 58], ⟨378, false, (9997/40000)⟩⟩, ⟨.polynomial 66, [25], ⟨123, true, (116451/500000)⟩⟩, ⟨.polynomial 68, [10], ⟨134, false, (44023/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [81, 42, 106, 25, 83, 77], ⟨237, false, (590619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [68, 56, 42, 59, 46, 67], ⟨136, false, (67603/250000)⟩⟩]
def state99 : List Endpoint := [⟨136, false, (67603/250000)⟩, ⟨237, false, (590619/1000000)⟩, ⟨134, false, (44023/62500)⟩, ⟨123, true, (116451/500000)⟩, ⟨378, false, (9997/40000)⟩, ⟨59, true, (156217/1000000)⟩, ⟨146, true, (78811/500000)⟩, ⟨189, true, (98767/200000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [82, 96, 34, 60, 25, 97, 52], ⟨468, true, (205379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [83, 97, 35, 61, 22, 50, 10], ⟨568, true, (130019/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [84, 98, 36, 62, 21, 64, 88], ⟨678, true, (14221/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,8, true⟩, [62, 94, 46, 111, 84, 25], ⟨78, false, (273841/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [63, 95, 47, 112, 51, 79, 4], ⟨137, false, (67201/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [64, 96, 48, 113, 31, 70], ⟨457, true, (49119/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [65, 97, 49, 114, 27, 4], ⟨578, true, (102137/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [66, 98, 50, 115, 52, 80, 71], ⟨178, false, (24787/50000)⟩⟩]
def state100 : List Endpoint := [⟨178, false, (24787/50000)⟩, ⟨578, true, (102137/500000)⟩, ⟨457, true, (49119/500000)⟩, ⟨137, false, (67201/125000)⟩, ⟨78, false, (273841/500000)⟩, ⟨678, true, (14221/100000)⟩, ⟨568, true, (130019/500000)⟩, ⟨468, true, (205379/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 6,8, true⟩, [67, 99, 51, 116, 39, 28], ⟨678, false, (191431/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [90, 7, 40, 32, 116, 101, 16], ⟨169, true, (127211/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [91, 3, 29, 118, 61, 20], ⟨157, true, (105999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [92, 4, 30, 119, 92], ⟨578, false, (325497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [93, 5, 31, 120, 119, 104, 19], ⟨179, true, (34271/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [9, 10, 44, 56, 39, 7, 108], ⟨456, true, (15431/100000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,8, true⟩, [10, 11, 45, 57, 59, 6], ⟨168, false, (47243/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,8, true⟩, [16, 72, 115, 71, 93, 19], ⟨368, false, (10109/50000)⟩⟩]
def state101 : List Endpoint := [⟨368, false, (10109/50000)⟩, ⟨168, false, (47243/250000)⟩, ⟨456, true, (15431/100000)⟩, ⟨179, true, (34271/250000)⟩, ⟨578, false, (325497/1000000)⟩, ⟨157, true, (105999/1000000)⟩, ⟨169, true, (127211/500000)⟩, ⟨678, false, (191431/1000000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [93, 28, 49, 120, 122, 113, 64], ⟨368, true, (24813/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [94, 110, 57, 35, 123, 114, 65], ⟨378, true, (56707/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [33, 111, 55, 79, 65, 64, 125], ⟨17, true, (55323/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [77, 61, 110, 8, 118, 117, 55], ⟨347, true, (43493/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [78, 62, 111, 9, 115, 73, 19], ⟨478, true, (23547/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [94, 109, 19, 32, 49, 68, 71], ⟨36, true, (93057/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,5, false⟩, [95, 110, 20, 33, 73, 103], ⟨56, false, (445097/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [96, 111, 21, 34, 93, 25, 120], ⟨346, false, (5082/15625)⟩⟩]
def state102 : List Endpoint := [⟨346, false, (5082/15625)⟩, ⟨56, false, (445097/1000000)⟩, ⟨36, true, (93057/500000)⟩, ⟨478, true, (23547/125000)⟩, ⟨347, true, (43493/200000)⟩, ⟨17, true, (55323/500000)⟩, ⟨378, true, (56707/500000)⟩, ⟨368, true, (24813/250000)⟩] ++ state101
theorem checked102 : replayWithCorners facts clauses state101 steps102 = some state102 := by
  decide +kernel

def kept103 : List Endpoint := [⟨346, false, (5082/15625)⟩, ⟨56, false, (445097/1000000)⟩, ⟨36, true, (93057/500000)⟩, ⟨478, true, (23547/125000)⟩, ⟨347, true, (43493/200000)⟩, ⟨17, true, (55323/500000)⟩, ⟨378, true, (56707/500000)⟩, ⟨368, true, (24813/250000)⟩, ⟨368, false, (10109/50000)⟩, ⟨168, false, (47243/250000)⟩, ⟨456, true, (15431/100000)⟩, ⟨179, true, (34271/250000)⟩, ⟨578, false, (325497/1000000)⟩, ⟨157, true, (105999/1000000)⟩, ⟨169, true, (127211/500000)⟩, ⟨678, false, (191431/1000000)⟩, ⟨178, false, (24787/50000)⟩, ⟨578, true, (102137/500000)⟩, ⟨457, true, (49119/500000)⟩, ⟨137, false, (67201/125000)⟩, ⟨78, false, (273841/500000)⟩, ⟨678, true, (14221/100000)⟩, ⟨568, true, (130019/500000)⟩, ⟨468, true, (205379/1000000)⟩, ⟨134, false, (44023/62500)⟩, ⟨123, true, (116451/500000)⟩, ⟨378, false, (9997/40000)⟩, ⟨59, true, (156217/1000000)⟩, ⟨146, true, (78811/500000)⟩, ⟨178, true, (380873/1000000)⟩, ⟨589, true, (193793/500000)⟩, ⟨156, true, (345757/1000000)⟩, ⟨469, true, (303671/1000000)⟩, ⟨137, true, (398879/1000000)⟩, ⟨289, true, (256321/500000)⟩, ⟨259, true, (72733/200000)⟩, ⟨568, false, (186383/500000)⟩, ⟨56, true, (85133/250000)⟩, ⟨49, true, (190283/500000)⟩, ⟨268, true, (7031/40000)⟩, ⟨68, true, (13229/100000)⟩, ⟨356, true, (8391/40000)⟩, ⟨47, true, (133767/1000000)⟩, ⟨379, true, (2917/25000)⟩, ⟨689, true, (152729/1000000)⟩, ⟨136, true, (70913/500000)⟩, ⟨128, true, (261073/1000000)⟩, ⟨167, true, (36901/250000)⟩, ⟨67, true, (38633/250000)⟩, ⟨357, true, (48409/250000)⟩, ⟨358, true, (56773/500000)⟩, ⟨237, true, (385661/1000000)⟩, ⟨25, true, (222649/500000)⟩, ⟨189, false, (674636075997/1000000000000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨29, false, (227932005001/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked103 : references state102 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 32, 33, 35, 36, 38, 40, 41, 44, 47, 48, 54, 55, 56, 59, 61, 62, 63, 65, 66, 67, 68, 73, 78, 79, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept103 := by decide +kernel

def steps103 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [55, 68, 22, 31, 55], ⟨156, false, (471883/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [56, 69, 23, 32, 31, 54], ⟨689, false, (272117/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [57, 31, 19, 15, 54, 93, 92], ⟨27, true, (132447/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 69, 72, 20, 44, 10, 79], ⟨367, true, (27517/250000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,7, false⟩, [20, 25, 72, 51, 9, 24], ⟨67, false, (32011/125000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [21, 26, 73, 52, 30, 56, 91], ⟨236, true, (37607/200000)⟩⟩, ⟨.polynomial 0, [3, 94, 87], ⟨25, true, (225447/500000)⟩⟩, ⟨.polynomial 126, [9, 44, 48], ⟨35, true, (736421/1000000)⟩⟩]
def state103 : List Endpoint := [⟨35, true, (736421/1000000)⟩, ⟨25, true, (225447/500000)⟩, ⟨236, true, (37607/200000)⟩, ⟨67, false, (32011/125000)⟩, ⟨367, true, (27517/250000)⟩, ⟨27, true, (132447/500000)⟩, ⟨689, false, (272117/1000000)⟩, ⟨156, false, (471883/1000000)⟩] ++ kept103
theorem checked103 : replayWithCorners facts clauses kept103 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 117, [10, 56, 4], ⟨37, true, (225357/500000)⟩⟩, ⟨.polynomial 136, [51, 97, 27], ⟨45, true, (65001/200000)⟩⟩, ⟨.polynomial 118, [99, 50, 33], ⟨48, true, (430669/1000000)⟩⟩, ⟨.polynomial 127, [48, 51, 33], ⟨58, true, (36643/50000)⟩⟩, ⟨.polynomial 98, [60, 52, 33], ⟨78, true, (53629/125000)⟩⟩, ⟨.polynomial 72, [7, 93, 9], ⟨237, true, (391103/1000000)⟩⟩, ⟨.polynomial 128, [94, 53, 35], ⟨278, true, (82197/200000)⟩⟩, ⟨.polynomial 1, [19, 58, 88], ⟨349, true, (85429/200000)⟩⟩]
def state104 : List Endpoint := [⟨349, true, (85429/200000)⟩, ⟨278, true, (82197/200000)⟩, ⟨237, true, (391103/1000000)⟩, ⟨78, true, (53629/125000)⟩, ⟨58, true, (36643/50000)⟩, ⟨48, true, (430669/1000000)⟩, ⟨45, true, (65001/200000)⟩, ⟨37, true, (225357/500000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def steps105 : List Step := [⟨.polynomial 143, [65, 49, 29], ⟨135, true, (349257/500000)⟩⟩, ⟨.polynomial 144, [62, 13, 64], ⟨137, true, (199749/500000)⟩⟩, ⟨.polynomial 100, [63, 94, 32], ⟨139, true, (15289/31250)⟩⟩, ⟨.polynomial 77, [37, 93, 32], ⟨145, true, (297237/1000000)⟩⟩, ⟨.polynomial 78, [48, 43, 88], ⟨148, true, (456001/1000000)⟩⟩, ⟨.polynomial 2, [95, 94, 32], ⟨149, true, (80771/250000)⟩⟩, ⟨.polynomial 79, [25, 95, 88], ⟨489, true, (46797/125000)⟩⟩, ⟨.polynomial 80, [36, 94, 70], ⟨156, true, (346603/1000000)⟩⟩]
def state105 : List Endpoint := [⟨156, true, (346603/1000000)⟩, ⟨489, true, (46797/125000)⟩, ⟨149, true, (80771/250000)⟩, ⟨148, true, (456001/1000000)⟩, ⟨145, true, (297237/1000000)⟩, ⟨139, true, (15289/31250)⟩, ⟨137, true, (199749/500000)⟩, ⟨135, true, (349257/500000)⟩] ++ state104
theorem checked105 : replayWithCorners facts clauses state104 steps105 = some state105 := by
  decide +kernel

def steps106 : List Step := [⟨.polynomial 145, [0, 46, 92], ⟨158, true, (699641/1000000)⟩⟩, ⟨.polynomial 81, [42, 94, 91], ⟨589, true, (195137/500000)⟩⟩, ⟨.polynomial 82, [73, 94, 47], ⟨178, true, (191407/500000)⟩⟩, ⟨.polynomial 83, [95, 41, 71], ⟨189, true, (500151/1000000)⟩⟩, ⟨.polynomial 101, [21, 115, 119, 55, 93], ⟨15, true, (24771/200000)⟩⟩, ⟨.polynomial 7, [121, 79, 21, 115, 89], ⟨38, true, (106797/1000000)⟩⟩, ⟨.polynomial 102, [55, 80, 116, 13, 90], ⟨138, true, (15437/125000)⟩⟩, ⟨.polynomial 87, [110, 0, 108, 14, 55], ⟨358, true, (23001/200000)⟩⟩]
def state106 : List Endpoint := [⟨358, true, (23001/200000)⟩, ⟨138, true, (15437/125000)⟩, ⟨38, true, (106797/1000000)⟩, ⟨15, true, (24771/200000)⟩, ⟨189, true, (500151/1000000)⟩, ⟨178, true, (191407/500000)⟩, ⟨589, true, (195137/500000)⟩, ⟨158, true, (699641/1000000)⟩] ++ state105
theorem checked106 : replayWithCorners facts clauses state105 steps106 = some state106 := by
  decide +kernel

def steps107 : List Step := [⟨.polynomial 88, [109, 108, 16, 39, 32], ⟨389, true, (78469/500000)⟩⟩, ⟨.polynomial 134, [23, 104, 121, 43, 34], ⟨457, true, (100149/1000000)⟩⟩, ⟨.polynomial 13, [122, 56, 22, 105, 35], ⟨578, true, (207459/1000000)⟩⟩, ⟨.polynomial 105, [126, 16, 122, 60, 93], ⟨13, true, (143093/1000000)⟩⟩, ⟨.polynomial 14, [127, 14, 123, 121, 94], ⟨14, true, (164677/1000000)⟩⟩, ⟨.polynomial 106, [128, 9, 124, 83, 95], ⟨18, true, (30167/200000)⟩⟩, ⟨.polynomial 129, [40, 109, 75, 34, 33], ⟨356, true, (4279/20000)⟩⟩, ⟨.polynomial 146, [0, 107, 46, 15, 75], ⟨136, true, (145663/1000000)⟩⟩]
def state107 : List Endpoint := [⟨136, true, (145663/1000000)⟩, ⟨356, true, (4279/20000)⟩, ⟨18, true, (30167/200000)⟩, ⟨14, true, (164677/1000000)⟩, ⟨13, true, (143093/1000000)⟩, ⟨578, true, (207459/1000000)⟩, ⟨457, true, (100149/1000000)⟩, ⟨389, true, (78469/500000)⟩] ++ state106
theorem checked107 : replayWithCorners facts clauses state106 steps107 = some state107 := by
  decide +kernel

def kept108 : List Endpoint := [⟨136, true, (145663/1000000)⟩, ⟨18, true, (30167/200000)⟩, ⟨14, true, (164677/1000000)⟩, ⟨13, true, (143093/1000000)⟩, ⟨578, true, (207459/1000000)⟩, ⟨457, true, (100149/1000000)⟩, ⟨389, true, (78469/500000)⟩, ⟨358, true, (23001/200000)⟩, ⟨138, true, (15437/125000)⟩, ⟨38, true, (106797/1000000)⟩, ⟨15, true, (24771/200000)⟩, ⟨189, true, (500151/1000000)⟩, ⟨178, true, (191407/500000)⟩, ⟨589, true, (195137/500000)⟩, ⟨158, true, (699641/1000000)⟩, ⟨489, true, (46797/125000)⟩, ⟨148, true, (456001/1000000)⟩, ⟨145, true, (297237/1000000)⟩, ⟨139, true, (15289/31250)⟩, ⟨137, true, (199749/500000)⟩, ⟨278, true, (82197/200000)⟩, ⟨237, true, (391103/1000000)⟩, ⟨78, true, (53629/125000)⟩, ⟨58, true, (36643/50000)⟩, ⟨48, true, (430669/1000000)⟩, ⟨37, true, (225357/500000)⟩, ⟨35, true, (736421/1000000)⟩, ⟨25, true, (225447/500000)⟩, ⟨67, false, (32011/125000)⟩, ⟨367, true, (27517/250000)⟩, ⟨689, false, (272117/1000000)⟩, ⟨156, false, (471883/1000000)⟩, ⟨56, false, (445097/1000000)⟩, ⟨36, true, (93057/500000)⟩, ⟨478, true, (23547/125000)⟩, ⟨347, true, (43493/200000)⟩, ⟨17, true, (55323/500000)⟩, ⟨378, true, (56707/500000)⟩, ⟨368, true, (24813/250000)⟩, ⟨368, false, (10109/50000)⟩, ⟨168, false, (47243/250000)⟩, ⟨456, true, (15431/100000)⟩, ⟨578, false, (325497/1000000)⟩, ⟨169, true, (127211/500000)⟩, ⟨678, false, (191431/1000000)⟩, ⟨178, false, (24787/50000)⟩, ⟨137, false, (67201/125000)⟩, ⟨78, false, (273841/500000)⟩, ⟨678, true, (14221/100000)⟩, ⟨568, true, (130019/500000)⟩, ⟨468, true, (205379/1000000)⟩, ⟨134, false, (44023/62500)⟩, ⟨123, true, (116451/500000)⟩, ⟨378, false, (9997/40000)⟩, ⟨59, true, (156217/1000000)⟩, ⟨469, true, (303671/1000000)⟩, ⟨289, true, (256321/500000)⟩, ⟨259, true, (72733/200000)⟩, ⟨56, true, (85133/250000)⟩, ⟨49, true, (190283/500000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked108 : references state107 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 54, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 72, 74, 75, 77, 78, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept108 := by decide +kernel

def steps108 : List Step := [⟨.polynomial 138, [25, 76, 93, 29, 28], ⟨357, true, (203651/1000000)⟩⟩, ⟨.polynomial 147, [94, 13, 37, 5, 48], ⟨157, true, (26729/250000)⟩⟩, ⟨.polynomial 140, [95, 50, 24, 78, 44], ⟨67, true, (163213/1000000)⟩⟩, ⟨.polynomial 139, [1, 51, 79, 15, 45], ⟨167, true, (19511/125000)⟩⟩, ⟨.polynomial 141, [95, 38, 24, 86, 57], ⟨248, true, (223029/1000000)⟩⟩, ⟨.polynomial 120, [57, 28, 13, 32, 96, 15, 75], ⟨128, true, (273407/1000000)⟩⟩, ⟨.polynomial 148, [18, 33, 26, 16, 0, 99, 74], ⟨127, true, (73599/250000)⟩⟩, ⟨.polynomial 131, [27, 61, 78, 34, 63, 100, 75], ⟨279, true, (181899/1000000)⟩⟩]
def state108 : List Endpoint := [⟨279, true, (181899/1000000)⟩, ⟨127, true, (73599/250000)⟩, ⟨128, true, (273407/1000000)⟩, ⟨248, true, (223029/1000000)⟩, ⟨167, true, (19511/125000)⟩, ⟨67, true, (163213/1000000)⟩, ⟨157, true, (26729/250000)⟩, ⟨357, true, (203651/1000000)⟩] ++ kept108
theorem checked108 : replayWithCorners facts clauses kept108 steps108 = some state108 := by
  decide +kernel

def steps109 : List Step := [⟨.polynomial 107, [46, 62, 14, 66, 89, 31, 78], ⟨689, true, (6303/40000)⟩⟩, ⟨.polynomial 108, [46, 63, 80, 35, 15, 102, 77], ⟨379, true, (59603/500000)⟩⟩, ⟨.polynomial 109, [21, 103, 23, 46, 87, 32, 71], ⟨79, true, (157101/1000000)⟩⟩, ⟨.polynomial 122, [35, 92, 26, 44, 70, 49, 78], ⟨346, true, (194647/1000000)⟩⟩, ⟨.polynomial 35, [14, 16, 91, 35, 48, 92, 73], ⟨47, true, (136509/1000000)⟩⟩, ⟨.polynomial 37, [71, 24, 88, 14, 67, 86, 74], ⟨69, true, (275091/1000000)⟩⟩, ⟨.polynomial 38, [101, 25, 89, 8, 71, 87, 75], ⟨269, true, (37971/200000)⟩⟩, ⟨.polynomial 132, [91, 23, 44, 29, 14, 88, 60], ⟨356, true, (216711/1000000)⟩⟩]
def state109 : List Endpoint := [⟨356, true, (216711/1000000)⟩, ⟨269, true, (37971/200000)⟩, ⟨69, true, (275091/1000000)⟩, ⟨47, true, (136509/1000000)⟩, ⟨346, true, (194647/1000000)⟩, ⟨79, true, (157101/1000000)⟩, ⟨379, true, (59603/500000)⟩, ⟨689, true, (6303/40000)⟩] ++ state108
theorem checked109 : replayWithCorners facts clauses state108 steps109 = some state109 := by
  decide +kernel

def steps110 : List Step := [⟨.polynomial 123, [33, 64, 32, 92, 96, 12, 77], ⟨467, true, (120247/1000000)⟩⟩, ⟨.polynomial 149, [20, 65, 53, 55, 42, 90, 63], ⟨68, true, (136247/1000000)⟩⟩, ⟨.polynomial 135, [70, 66, 11, 56, 39, 91, 64], ⟨268, true, (36723/200000)⟩⟩, ⟨.polynomial 95, [101, 4, 14, 100, 110, 74, 49], ⟨234, true, (244893/1000000)⟩⟩, ⟨.polynomial 112, [45, 113, 19], ⟨35, true, (149473/200000)⟩⟩, ⟨.polynomial 112, [91, 114, 20], ⟨37, false, (573429/1000000)⟩⟩, ⟨.polynomial 133, [0, 19, 51], ⟨36, false, (75037/250000)⟩⟩, ⟨.polynomial 47, [10, 116, 28], ⟨45, true, (164829/500000)⟩⟩]
def state110 : List Endpoint := [⟨45, true, (164829/500000)⟩, ⟨36, false, (75037/250000)⟩, ⟨37, false, (573429/1000000)⟩, ⟨35, true, (149473/200000)⟩, ⟨234, true, (244893/1000000)⟩, ⟨268, true, (36723/200000)⟩, ⟨68, true, (136247/1000000)⟩, ⟨467, true, (120247/1000000)⟩] ++ state109
theorem checked110 : replayWithCorners facts clauses state109 steps110 = some state110 := by
  decide +kernel

def steps111 : List Step := [⟨.polynomial 48, [118, 6, 74], ⟨48, true, (217313/500000)⟩⟩, ⟨.polynomial 49, [118, 22, 101], ⟨56, true, (349213/1000000)⟩⟩, ⟨.polynomial 96, [0, 8, 75], ⟨58, true, (372749/500000)⟩⟩, ⟨.polynomial 96, [1, 95, 9], ⟨568, false, (5627/15625)⟩⟩, ⟨.polynomial 50, [25, 10, 76], ⟨78, true, (44167/100000)⟩⟩, ⟨.polynomial 114, [11, 15, 20], ⟨89, true, (568913/1000000)⟩⟩, ⟨.polynomial 125, [119, 115, 13], ⟨247, true, (306247/1000000)⟩⟩, ⟨.polynomial 52, [117, 23, 105], ⟨259, true, (367899/1000000)⟩⟩]
def state111 : List Endpoint := [⟨259, true, (367899/1000000)⟩, ⟨247, true, (306247/1000000)⟩, ⟨89, true, (568913/1000000)⟩, ⟨78, true, (44167/100000)⟩, ⟨568, false, (5627/15625)⟩, ⟨58, true, (372749/500000)⟩, ⟨56, true, (349213/1000000)⟩, ⟨48, true, (217313/500000)⟩] ++ state110
theorem checked111 : replayWithCorners facts clauses state110 steps111 = some state111 := by
  decide +kernel

def steps112 : List Step := [⟨.polynomial 142, [83, 50, 94], ⟨349, false, (176781/250000)⟩⟩, ⟨.polynomial 150, [32, 52, 31], ⟨135, true, (142013/200000)⟩⟩, ⟨.polynomial 55, [34, 63, 30], ⟨137, true, (411819/1000000)⟩⟩, ⟨.polynomial 115, [40, 114, 33], ⟨145, true, (60013/200000)⟩⟩, ⟨.polynomial 57, [19, 114, 108], ⟨469, true, (306247/1000000)⟩⟩, ⟨.polynomial 59, [35, 113, 33], ⟨156, true, (89001/250000)⟩⟩, ⟨.polynomial 60, [0, 87, 111], ⟨158, true, (354521/500000)⟩⟩, ⟨.polynomial 61, [43, 113, 110], ⟨589, true, (393459/1000000)⟩⟩]
def state112 : List Endpoint := [⟨589, true, (393459/1000000)⟩, ⟨158, true, (354521/500000)⟩, ⟨156, true, (89001/250000)⟩, ⟨469, true, (306247/1000000)⟩, ⟨145, true, (60013/200000)⟩, ⟨137, true, (411819/1000000)⟩, ⟨135, true, (142013/200000)⟩, ⟨349, false, (176781/250000)⟩] ++ state111
theorem checked112 : replayWithCorners facts clauses state111 steps112 = some state112 := by
  decide +kernel

def kept113 : List Endpoint := [⟨589, true, (393459/1000000)⟩, ⟨158, true, (354521/500000)⟩, ⟨156, true, (89001/250000)⟩, ⟨469, true, (306247/1000000)⟩, ⟨145, true, (60013/200000)⟩, ⟨137, true, (411819/1000000)⟩, ⟨135, true, (142013/200000)⟩, ⟨349, false, (176781/250000)⟩, ⟨259, true, (367899/1000000)⟩, ⟨247, true, (306247/1000000)⟩, ⟨89, true, (568913/1000000)⟩, ⟨78, true, (44167/100000)⟩, ⟨568, false, (5627/15625)⟩, ⟨58, true, (372749/500000)⟩, ⟨56, true, (349213/1000000)⟩, ⟨48, true, (217313/500000)⟩, ⟨45, true, (164829/500000)⟩, ⟨36, false, (75037/250000)⟩, ⟨37, false, (573429/1000000)⟩, ⟨35, true, (149473/200000)⟩, ⟨234, true, (244893/1000000)⟩, ⟨268, true, (36723/200000)⟩, ⟨68, true, (136247/1000000)⟩, ⟨356, true, (216711/1000000)⟩, ⟨269, true, (37971/200000)⟩, ⟨69, true, (275091/1000000)⟩, ⟨47, true, (136509/1000000)⟩, ⟨346, true, (194647/1000000)⟩, ⟨79, true, (157101/1000000)⟩, ⟨379, true, (59603/500000)⟩, ⟨689, true, (6303/40000)⟩, ⟨279, true, (181899/1000000)⟩, ⟨128, true, (273407/1000000)⟩, ⟨167, true, (19511/125000)⟩, ⟨67, true, (163213/1000000)⟩, ⟨357, true, (203651/1000000)⟩, ⟨136, true, (145663/1000000)⟩, ⟨18, true, (30167/200000)⟩, ⟨14, true, (164677/1000000)⟩, ⟨13, true, (143093/1000000)⟩, ⟨578, true, (207459/1000000)⟩, ⟨389, true, (78469/500000)⟩, ⟨358, true, (23001/200000)⟩, ⟨38, true, (106797/1000000)⟩, ⟨15, true, (24771/200000)⟩, ⟨489, true, (46797/125000)⟩, ⟨148, true, (456001/1000000)⟩, ⟨237, true, (391103/1000000)⟩, ⟨25, true, (225447/500000)⟩, ⟨367, true, (27517/250000)⟩, ⟨156, false, (471883/1000000)⟩, ⟨56, false, (445097/1000000)⟩, ⟨36, true, (93057/500000)⟩, ⟨347, true, (43493/200000)⟩, ⟨378, true, (56707/500000)⟩, ⟨368, false, (10109/50000)⟩, ⟨168, false, (47243/250000)⟩, ⟨456, true, (15431/100000)⟩, ⟨169, true, (127211/500000)⟩, ⟨678, false, (191431/1000000)⟩, ⟨137, false, (67201/125000)⟩, ⟨678, true, (14221/100000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨149, false, (123001/250000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨235, false, (370079/500000)⟩, ⟨89, false, (1515571406923/2000000000000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (126999/250000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked113 : references state112 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 39, 40, 41, 42, 43, 44, 46, 47, 49, 50, 55, 56, 61, 67, 69, 71, 72, 73, 75, 77, 79, 80, 81, 83, 84, 86, 88, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept113 := by decide +kernel

def steps113 : List Step := [⟨.polynomial 62, [33, 75, 61], ⟨178, true, (195649/500000)⟩⟩, ⟨.polynomial 63, [76, 59, 31], ⟨189, true, (504997/1000000)⟩⟩, ⟨.polynomial 64, [5, 66], ⟨146, true, (158959/1000000)⟩⟩, ⟨.polynomial 97, [80, 54], ⟨59, true, (157609/1000000)⟩⟩, ⟨.polynomial 116, [63, 59], ⟨378, false, (29823/125000)⟩⟩, ⟨.polynomial 66, [25], ⟨123, true, (244893/1000000)⟩⟩, ⟨.polynomial 68, [10], ⟨134, false, (139987/200000)⟩⟩, ⟨.polynomial 69, [13], ⟨345, false, (57987/200000)⟩⟩]
def state113 : List Endpoint := [⟨345, false, (57987/200000)⟩, ⟨134, false, (139987/200000)⟩, ⟨123, true, (244893/1000000)⟩, ⟨378, false, (29823/125000)⟩, ⟨59, true, (157609/1000000)⟩, ⟨146, true, (158959/1000000)⟩, ⟨189, true, (504997/1000000)⟩, ⟨178, true, (195649/500000)⟩] ++ kept113
theorem checked113 : replayWithCorners facts clauses kept113 steps113 = some state113 := by
  decide +kernel

def steps114 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,1, false⟩, [26, 57, 42, 60, 47, 68], ⟨136, false, (253933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [27, 58, 43, 61, 22, 51, 49], ⟨568, true, (266033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [81, 93, 35, 62, 25, 94, 55], ⟨468, true, (207781/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [82, 94, 36, 63, 22, 65, 84], ⟨678, true, (2264/15625)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 0,3, true⟩, [63, 90, 46, 107, 84, 29], ⟨37, false, (1423/2500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,1, false⟩, [64, 91, 47, 108, 52, 78, 4], ⟨137, false, (105929/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,5, false⟩, [65, 92, 48, 109, 30, 71], ⟨457, true, (101121/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [66, 93, 49, 110, 28, 5], ⟨578, true, (26419/125000)⟩⟩]
def state114 : List Endpoint := [⟨578, true, (26419/125000)⟩, ⟨457, true, (101121/1000000)⟩, ⟨137, false, (105929/200000)⟩, ⟨37, false, (1423/2500)⟩, ⟨678, true, (2264/15625)⟩, ⟨468, true, (207781/1000000)⟩, ⟨568, true, (266033/1000000)⟩, ⟨136, false, (253933/1000000)⟩] ++ state113
theorem checked114 : replayWithCorners facts clauses state113 steps114 = some state114 := by
  decide +kernel

def steps115 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,8, true⟩, [67, 94, 50, 111, 53, 79, 72], ⟨178, false, (244083/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [87, 7, 39, 31, 87], ⟨56, false, (110827/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [88, 8, 40, 32, 112, 97, 16], ⟨169, true, (263147/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [89, 9, 41, 33, 88, 19], ⟨689, false, (259337/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [90, 4, 31, 115, 90], ⟨78, false, (135309/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [91, 5, 32, 116, 65, 22], ⟨157, true, (108939/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,8, false⟩, [92, 6, 33, 117, 92], ⟨578, false, (155459/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [93, 7, 34, 118, 117, 102, 21], ⟨179, true, (17289/125000)⟩⟩]
def state115 : List Endpoint := [⟨179, true, (17289/125000)⟩, ⟨578, false, (155459/500000)⟩, ⟨157, true, (108939/1000000)⟩, ⟨78, false, (135309/250000)⟩, ⟨689, false, (259337/1000000)⟩, ⟨169, true, (263147/1000000)⟩, ⟨56, false, (110827/250000)⟩, ⟨178, false, (244083/500000)⟩] ++ state114
theorem checked115 : replayWithCorners facts clauses state114 steps115 = some state115 := by
  decide +kernel

def steps116 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [3, 12, 46, 58, 40, 9, 106], ⟨456, true, (99/625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [92, 28, 49, 116, 123, 63, 119], ⟨16, true, (679/6250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [93, 29, 50, 117, 119, 110, 67], ⟨368, true, (49917/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [94, 107, 58, 36, 120, 111, 68], ⟨378, true, (7219/62500)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [35, 108, 57, 81, 67, 66, 122], ⟨17, true, (111671/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,5, false⟩, [79, 62, 107, 7, 73, 11], ⟨57, false, (92447/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [80, 63, 108, 8, 116, 115, 57], ⟨347, true, (351/1600)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [81, 64, 109, 9, 113, 77, 20], ⟨478, true, (191039/1000000)⟩⟩]
def state116 : List Endpoint := [⟨478, true, (191039/1000000)⟩, ⟨347, true, (351/1600)⟩, ⟨57, false, (92447/500000)⟩, ⟨17, true, (111671/1000000)⟩, ⟨378, true, (7219/62500)⟩, ⟨368, true, (49917/500000)⟩, ⟨16, true, (679/6250)⟩, ⟨456, true, (99/625)⟩] ++ state115
theorem checked116 : replayWithCorners facts clauses state115 steps116 = some state116 := by
  decide +kernel

def kept117 : List Endpoint := [⟨478, true, (191039/1000000)⟩, ⟨347, true, (351/1600)⟩, ⟨57, false, (92447/500000)⟩, ⟨17, true, (111671/1000000)⟩, ⟨378, true, (7219/62500)⟩, ⟨368, true, (49917/500000)⟩, ⟨16, true, (679/6250)⟩, ⟨456, true, (99/625)⟩, ⟨179, true, (17289/125000)⟩, ⟨578, false, (155459/500000)⟩, ⟨157, true, (108939/1000000)⟩, ⟨78, false, (135309/250000)⟩, ⟨689, false, (259337/1000000)⟩, ⟨169, true, (263147/1000000)⟩, ⟨178, false, (244083/500000)⟩, ⟨578, true, (26419/125000)⟩, ⟨457, true, (101121/1000000)⟩, ⟨137, false, (105929/200000)⟩, ⟨37, false, (1423/2500)⟩, ⟨678, true, (2264/15625)⟩, ⟨468, true, (207781/1000000)⟩, ⟨568, true, (266033/1000000)⟩, ⟨345, false, (57987/200000)⟩, ⟨134, false, (139987/200000)⟩, ⟨123, true, (244893/1000000)⟩, ⟨378, false, (29823/125000)⟩, ⟨59, true, (157609/1000000)⟩, ⟨146, true, (158959/1000000)⟩, ⟨178, true, (195649/500000)⟩, ⟨156, true, (89001/250000)⟩, ⟨469, true, (306247/1000000)⟩, ⟨137, true, (411819/1000000)⟩, ⟨259, true, (367899/1000000)⟩, ⟨89, true, (568913/1000000)⟩, ⟨568, false, (5627/15625)⟩, ⟨56, true, (349213/1000000)⟩, ⟨35, true, (149473/200000)⟩, ⟨268, true, (36723/200000)⟩, ⟨68, true, (136247/1000000)⟩, ⟨356, true, (216711/1000000)⟩, ⟨47, true, (136509/1000000)⟩, ⟨79, true, (157101/1000000)⟩, ⟨379, true, (59603/500000)⟩, ⟨689, true, (6303/40000)⟩, ⟨128, true, (273407/1000000)⟩, ⟨167, true, (19511/125000)⟩, ⟨67, true, (163213/1000000)⟩, ⟨357, true, (203651/1000000)⟩, ⟨136, true, (145663/1000000)⟩, ⟨13, true, (143093/1000000)⟩, ⟨358, true, (23001/200000)⟩, ⟨38, true, (106797/1000000)⟩, ⟨15, true, (24771/200000)⟩, ⟨237, true, (391103/1000000)⟩, ⟨25, true, (225447/500000)⟩, ⟨589, false, (335155736089/500000000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨235, false, (370079/500000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (406/3125)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked117 : references state116 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 34, 35, 37, 40, 42, 44, 46, 51, 53, 54, 55, 58, 60, 61, 62, 64, 65, 66, 67, 68, 71, 74, 75, 76, 79, 80, 94, 95, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept117 := by decide +kernel

def steps117 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [56, 66, 21, 29, 36, 49, 51], ⟨36, true, (95359/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [57, 67, 22, 30, 23, 24, 75], ⟨346, false, (38939/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [58, 30, 17, 12, 56, 89, 88], ⟨27, true, (272257/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [58, 67, 70, 18, 42, 8, 76], ⟨367, true, (13889/125000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,5, false⟩, [18, 23, 70, 49, 56, 6, 65], ⟨56, false, (431973/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,7, false⟩, [19, 24, 71, 50, 8, 16], ⟨67, false, (61083/250000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [20, 25, 72, 51, 30, 59, 88], ⟨236, true, (1559/8000)⟩⟩, ⟨.polynomial 0, [4, 91, 84], ⟨25, true, (458257/1000000)⟩⟩]
def state117 : List Endpoint := [⟨25, true, (458257/1000000)⟩, ⟨236, true, (1559/8000)⟩, ⟨67, false, (61083/250000)⟩, ⟨56, false, (431973/1000000)⟩, ⟨367, true, (13889/125000)⟩, ⟨27, true, (272257/1000000)⟩, ⟨346, false, (38939/125000)⟩, ⟨36, true, (95359/500000)⟩] ++ kept117
theorem checked117 : replayWithCorners facts clauses kept117 steps117 = some state117 := by
  decide +kernel

def steps118 : List Step := [⟨.polynomial 126, [7, 43, 47], ⟨35, true, (378321/500000)⟩⟩, ⟨.polynomial 117, [8, 55, 5], ⟨37, true, (465043/1000000)⟩⟩, ⟨.polynomial 136, [50, 94, 26], ⟨45, true, (33063/100000)⟩⟩, ⟨.polynomial 127, [46, 49, 32], ⟨58, true, (751493/1000000)⟩⟩, ⟨.polynomial 98, [58, 50, 31], ⟨78, true, (111089/250000)⟩⟩, ⟨.polynomial 72, [6, 89, 9], ⟨237, true, (398987/1000000)⟩⟩, ⟨.polynomial 128, [90, 51, 33], ⟨278, true, (421511/1000000)⟩⟩, ⟨.polynomial 1, [16, 57, 85], ⟨349, true, (431581/1000000)⟩⟩]
def state118 : List Endpoint := [⟨349, true, (431581/1000000)⟩, ⟨278, true, (421511/1000000)⟩, ⟨237, true, (398987/1000000)⟩, ⟨78, true, (111089/250000)⟩, ⟨58, true, (751493/1000000)⟩, ⟨45, true, (33063/100000)⟩, ⟨37, true, (465043/1000000)⟩, ⟨35, true, (378321/500000)⟩] ++ state117
theorem checked118 : replayWithCorners facts clauses state117 steps118 = some state118 := by
  decide +kernel

def steps119 : List Step := [⟨.polynomial 143, [63, 47, 26], ⟨135, true, (724409/1000000)⟩⟩, ⟨.polynomial 100, [65, 90, 30], ⟨139, true, (50181/100000)⟩⟩, ⟨.polynomial 77, [34, 89, 28], ⟨145, true, (15153/50000)⟩⟩, ⟨.polynomial 78, [46, 39, 85], ⟨148, true, (22987/50000)⟩⟩, ⟨.polynomial 2, [91, 90, 28], ⟨149, true, (40539/125000)⟩⟩, ⟨.polynomial 79, [21, 91, 85], ⟨489, true, (377039/1000000)⟩⟩, ⟨.polynomial 80, [32, 91, 67], ⟨156, true, (358027/1000000)⟩⟩, ⟨.polynomial 82, [68, 89, 42], ⟨178, true, (6156/15625)⟩⟩]
def state119 : List Endpoint := [⟨178, true, (6156/15625)⟩, ⟨156, true, (358027/1000000)⟩, ⟨489, true, (377039/1000000)⟩, ⟨149, true, (40539/125000)⟩, ⟨148, true, (22987/50000)⟩, ⟨145, true, (15153/50000)⟩, ⟨139, true, (50181/100000)⟩, ⟨135, true, (724409/1000000)⟩] ++ state118
theorem checked119 : replayWithCorners facts clauses state118 steps119 = some state119 := by
  decide +kernel

def steps120 : List Step := [⟨.polynomial 83, [90, 37, 67], ⟨189, true, (256861/500000)⟩⟩, ⟨.polynomial 6, [16, 108, 74, 51, 87], ⟨15, true, (3169/25000)⟩⟩, ⟨.polynomial 102, [50, 76, 108, 9, 86], ⟨138, true, (8067/62500)⟩⟩, ⟨.polynomial 87, [102, 0, 101, 10, 50], ⟨358, true, (120209/1000000)⟩⟩, ⟨.polynomial 88, [102, 101, 12, 33, 26], ⟨389, true, (83039/500000)⟩⟩, ⟨.polynomial 134, [18, 98, 113, 36, 24], ⟨457, true, (105283/1000000)⟩⟩, ⟨.polynomial 13, [114, 51, 18, 99, 25], ⟨578, true, (27383/125000)⟩⟩, ⟨.polynomial 105, [118, 13, 114, 55, 89], ⟨13, true, (73979/500000)⟩⟩]
def state120 : List Endpoint := [⟨13, true, (73979/500000)⟩, ⟨578, true, (27383/125000)⟩, ⟨457, true, (105283/1000000)⟩, ⟨389, true, (83039/500000)⟩, ⟨358, true, (120209/1000000)⟩, ⟨138, true, (8067/62500)⟩, ⟨15, true, (3169/25000)⟩, ⟨189, true, (256861/500000)⟩] ++ state119
theorem checked120 : replayWithCorners facts clauses state119 steps120 = some state120 := by
  decide +kernel

def kept121 : List Endpoint := [⟨13, true, (73979/500000)⟩, ⟨578, true, (27383/125000)⟩, ⟨457, true, (105283/1000000)⟩, ⟨389, true, (83039/500000)⟩, ⟨358, true, (120209/1000000)⟩, ⟨15, true, (3169/25000)⟩, ⟨189, true, (256861/500000)⟩, ⟨178, true, (6156/15625)⟩, ⟨156, true, (358027/1000000)⟩, ⟨489, true, (377039/1000000)⟩, ⟨149, true, (40539/125000)⟩, ⟨148, true, (22987/50000)⟩, ⟨145, true, (15153/50000)⟩, ⟨139, true, (50181/100000)⟩, ⟨278, true, (421511/1000000)⟩, ⟨237, true, (398987/1000000)⟩, ⟨78, true, (111089/250000)⟩, ⟨58, true, (751493/1000000)⟩, ⟨37, true, (465043/1000000)⟩, ⟨35, true, (378321/500000)⟩, ⟨25, true, (458257/1000000)⟩, ⟨236, true, (1559/8000)⟩, ⟨67, false, (61083/250000)⟩, ⟨367, true, (13889/125000)⟩, ⟨36, true, (95359/500000)⟩, ⟨478, true, (191039/1000000)⟩, ⟨17, true, (111671/1000000)⟩, ⟨378, true, (7219/62500)⟩, ⟨368, true, (49917/500000)⟩, ⟨16, true, (679/6250)⟩, ⟨578, false, (155459/500000)⟩, ⟨78, false, (135309/250000)⟩, ⟨689, false, (259337/1000000)⟩, ⟨169, true, (263147/1000000)⟩, ⟨137, false, (105929/200000)⟩, ⟨37, false, (1423/2500)⟩, ⟨678, true, (2264/15625)⟩, ⟨468, true, (207781/1000000)⟩, ⟨123, true, (244893/1000000)⟩, ⟨378, false, (29823/125000)⟩, ⟨59, true, (157609/1000000)⟩, ⟨469, true, (306247/1000000)⟩, ⟨259, true, (367899/1000000)⟩, ⟨89, true, (568913/1000000)⟩, ⟨568, false, (5627/15625)⟩, ⟨56, true, (349213/1000000)⟩, ⟨79, true, (157101/1000000)⟩, ⟨128, true, (273407/1000000)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨135, false, (2719/3125)⟩, ⟨129, false, (469344664133/1000000000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (126999/250000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked121 : references state120 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 31, 32, 35, 36, 37, 38, 41, 43, 44, 45, 49, 50, 51, 52, 56, 57, 58, 62, 64, 65, 66, 67, 73, 76, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept121 := by decide +kernel

def steps121 : List Step := [⟨.polynomial 14, [74, 10, 70, 68, 50], ⟨14, true, (4123/25000)⟩⟩, ⟨.polynomial 106, [75, 7, 71, 48, 51], ⟨18, true, (2437/15625)⟩⟩, ⟨.polynomial 129, [26, 61, 47, 25, 24], ⟨356, true, (1157/5000)⟩⟩, ⟨.polynomial 146, [0, 60, 31, 11, 47], ⟨136, true, (4969/31250)⟩⟩, ⟨.polynomial 138, [22, 63, 75, 27, 26], ⟨357, true, (219301/1000000)⟩⟩, ⟨.polynomial 147, [76, 12, 31, 6, 36], ⟨157, true, (1764/15625)⟩⟩, ⟨.polynomial 140, [77, 42, 22, 65, 36], ⟨67, true, (176253/1000000)⟩⟩, ⟨.polynomial 140, [78, 43, 23, 66, 29], ⟨578, true, (112143/500000)⟩⟩]
def state121 : List Endpoint := [⟨578, true, (112143/500000)⟩, ⟨67, true, (176253/1000000)⟩, ⟨157, true, (1764/15625)⟩, ⟨357, true, (219301/1000000)⟩, ⟨136, true, (4969/31250)⟩, ⟨356, true, (1157/5000)⟩, ⟨18, true, (2437/15625)⟩, ⟨14, true, (4123/25000)⟩] ++ kept121
theorem checked121 : replayWithCorners facts clauses kept121 steps121 = some state121 := by
  decide +kernel

def steps122 : List Step := [⟨.polynomial 151, [79, 64, 54, 67, 30], ⟨579, true, (19039/200000)⟩⟩, ⟨.polynomial 139, [3, 45, 68, 16, 39], ⟨167, true, (85229/500000)⟩⟩, ⟨.polynomial 141, [79, 35, 24, 74, 49], ⟨248, true, (238771/1000000)⟩⟩, ⟨.polynomial 107, [39, 51, 14, 56, 74, 28, 65], ⟨689, true, (33013/200000)⟩⟩, ⟨.polynomial 92, [41, 16, 69, 31, 10, 9, 61], ⟨68, true, (34341/250000)⟩⟩, ⟨.polynomial 152, [78, 26, 71, 51, 55, 9, 62], ⟨269, true, (99699/500000)⟩⟩, ⟨.polynomial 153, [59, 41, 1, 9, 31, 37, 49], ⟨568, true, (270483/1000000)⟩⟩, ⟨.polynomial 37, [60, 21, 73, 13, 55, 72, 63], ⟨69, true, (35999/125000)⟩⟩]
def state122 : List Endpoint := [⟨69, true, (35999/125000)⟩, ⟨568, true, (270483/1000000)⟩, ⟨269, true, (99699/500000)⟩, ⟨68, true, (34341/250000)⟩, ⟨689, true, (33013/200000)⟩, ⟨248, true, (238771/1000000)⟩, ⟨167, true, (85229/500000)⟩, ⟨579, true, (19039/200000)⟩] ++ state121
theorem checked122 : replayWithCorners facts clauses state121 steps122 = some state122 := by
  decide +kernel

def steps123 : List Step := [⟨.polynomial 123, [28, 52, 27, 75, 78, 6, 64], ⟨467, true, (124279/1000000)⟩⟩, ⟨.polynomial 149, [17, 53, 43, 45, 35, 74, 51], ⟨68, true, (71591/500000)⟩⟩, ⟨.polynomial 95, [82, 4, 7, 81, 87, 59, 50], ⟨234, true, (33369/125000)⟩⟩, ⟨.polynomial 154, [64, 74, 78, 62, 90, 7, 41], ⟨589, true, (206147/500000)⟩⟩, ⟨.polynomial 112, [38, 91, 15], ⟨35, true, (12146/15625)⟩⟩, ⟨.polynomial 112, [75, 92, 16], ⟨37, false, (557779/1000000)⟩⟩, ⟨.polynomial 48, [94, 4, 59], ⟨48, true, (443963/1000000)⟩⟩, ⟨.polynomial 49, [94, 16, 82], ⟨56, true, (362253/1000000)⟩⟩]
def state123 : List Endpoint := [⟨56, true, (362253/1000000)⟩, ⟨48, true, (443963/1000000)⟩, ⟨37, false, (557779/1000000)⟩, ⟨35, true, (12146/15625)⟩, ⟨589, true, (206147/500000)⟩, ⟨234, true, (33369/125000)⟩, ⟨68, true, (71591/500000)⟩, ⟨467, true, (124279/1000000)⟩] ++ state122
theorem checked123 : replayWithCorners facts clauses state122 steps123 = some state123 := by
  decide +kernel

def kept124 : List Endpoint := [⟨56, true, (362253/1000000)⟩, ⟨48, true, (443963/1000000)⟩, ⟨37, false, (557779/1000000)⟩, ⟨35, true, (12146/15625)⟩, ⟨589, true, (206147/500000)⟩, ⟨234, true, (33369/125000)⟩, ⟨68, true, (71591/500000)⟩, ⟨467, true, (124279/1000000)⟩, ⟨69, true, (35999/125000)⟩, ⟨568, true, (270483/1000000)⟩, ⟨269, true, (99699/500000)⟩, ⟨689, true, (33013/200000)⟩, ⟨167, true, (85229/500000)⟩, ⟨579, true, (19039/200000)⟩, ⟨578, true, (112143/500000)⟩, ⟨67, true, (176253/1000000)⟩, ⟨157, true, (1764/15625)⟩, ⟨357, true, (219301/1000000)⟩, ⟨136, true, (4969/31250)⟩, ⟨356, true, (1157/5000)⟩, ⟨18, true, (2437/15625)⟩, ⟨14, true, (4123/25000)⟩, ⟨457, true, (105283/1000000)⟩, ⟨358, true, (120209/1000000)⟩, ⟨15, true, (3169/25000)⟩, ⟨189, true, (256861/500000)⟩, ⟨156, true, (358027/1000000)⟩, ⟨489, true, (377039/1000000)⟩, ⟨148, true, (22987/50000)⟩, ⟨237, true, (398987/1000000)⟩, ⟨25, true, (458257/1000000)⟩, ⟨236, true, (1559/8000)⟩, ⟨367, true, (13889/125000)⟩, ⟨36, true, (95359/500000)⟩, ⟨378, true, (7219/62500)⟩, ⟨169, true, (263147/1000000)⟩, ⟨678, true, (2264/15625)⟩, ⟨158, false, (2577875313/3125000000)⟩, ⟨249, false, (435039/500000)⟩, ⟨58, false, (660615499/781250000)⟩, ⟨39, false, (1466073615961/2000000000000)⟩, ⟨35, false, (2719/3125)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨28, true, (164874003549/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked124 : references state123 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 32, 33, 35, 39, 44, 45, 47, 48, 51, 57, 60, 72, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97, 98] = some kept124 := by decide +kernel

def steps124 : List Step := [⟨.polynomial 96, [39, 6, 9], ⟨56, false, (431923/1000000)⟩⟩, ⟨.polynomial 96, [1, 7, 10], ⟨58, true, (387959/500000)⟩⟩, ⟨.polynomial 50, [17, 8, 38], ⟨78, true, (464331/1000000)⟩⟩, ⟨.polynomial 114, [9, 11, 14], ⟨89, true, (596239/1000000)⟩⟩, ⟨.polynomial 51, [35, 55, 23], ⟨235, true, (20771/40000)⟩⟩, ⟨.polynomial 155, [24, 23, 31], ⟨135, true, (149687/200000)⟩⟩, ⟨.polynomial 55, [24, 38, 18], ⟨137, true, (220289/500000)⟩⟩, ⟨.polynomial 156, [25, 56, 42], ⟨139, true, (103031/200000)⟩⟩]
def state124 : List Endpoint := [⟨139, true, (103031/200000)⟩, ⟨137, true, (220289/500000)⟩, ⟨135, true, (149687/200000)⟩, ⟨235, true, (20771/40000)⟩, ⟨89, true, (596239/1000000)⟩, ⟨78, true, (464331/1000000)⟩, ⟨58, true, (387959/500000)⟩, ⟨56, false, (431923/1000000)⟩] ++ kept124
theorem checked124 : replayWithCorners facts clauses kept124 steps124 = some state124 := by
  decide +kernel

def steps125 : List Step := [⟨.polynomial 115, [30, 55, 24], ⟨145, true, (311179/1000000)⟩⟩, ⟨.polynomial 57, [16, 55, 52], ⟨469, true, (310279/1000000)⟩⟩, ⟨.polynomial 59, [26, 55, 22], ⟨156, true, (188177/500000)⟩⟩, ⟨.polynomial 60, [48, 20, 55], ⟨156, false, (230719/500000)⟩⟩, ⟨.polynomial 60, [1, 21, 56], ⟨158, true, (739837/1000000)⟩⟩, ⟨.polynomial 157, [50, 17, 38], ⟨159, true, (20219/200000)⟩⟩, ⟨.polynomial 158, [59, 27, 57], ⟨569, true, (56239/200000)⟩⟩, ⟨.polynomial 61, [29, 28, 57], ⟨589, true, (412481/1000000)⟩⟩]
def state125 : List Endpoint := [⟨589, true, (412481/1000000)⟩, ⟨569, true, (56239/200000)⟩, ⟨159, true, (20219/200000)⟩, ⟨158, true, (739837/1000000)⟩, ⟨156, false, (230719/500000)⟩, ⟨156, true, (188177/500000)⟩, ⟨469, true, (310279/1000000)⟩, ⟨145, true, (311179/1000000)⟩] ++ state124
theorem checked125 : replayWithCorners facts clauses state124 steps125 = some state125 := by
  decide +kernel

def steps126 : List Step := [⟨.polynomial 62, [28, 60, 52], ⟨178, true, (204177/500000)⟩⟩, ⟨.polynomial 63, [61, 52, 28], ⟨189, true, (130303/250000)⟩⟩, ⟨.polynomial 97, [3, 17], ⟨59, true, (162471/1000000)⟩⟩, ⟨.polynomial 66, [24], ⟨123, true, (33369/125000)⟩⟩, ⟨.polynomial 68, [11], ⟨134, false, (688821/1000000)⟩⟩, ⟨.polynomial 69, [15], ⟨345, false, (50313/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [24, 54, 37, 55, 20, 45, 36], ⟨568, true, (57283/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [63, 72, 31, 56, 24, 73, 50], ⟨468, true, (105713/500000)⟩⟩]
def state126 : List Endpoint := [⟨468, true, (105713/500000)⟩, ⟨568, true, (57283/200000)⟩, ⟨345, false, (50313/200000)⟩, ⟨134, false, (688821/1000000)⟩, ⟨123, true, (33369/125000)⟩, ⟨59, true, (162471/1000000)⟩, ⟨189, true, (130303/250000)⟩, ⟨178, true, (204177/500000)⟩] ++ state125
theorem checked126 : replayWithCorners facts clauses state125 steps126 = some state126 := by
  decide +kernel

def steps127 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [64, 73, 32, 57, 21, 58, 66], ⟨678, true, (148951/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [24, 70, 40, 81, 23, 2], ⟨578, true, (228737/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,9, false⟩, [25, 71, 41, 82, 7, 11], ⟨579, true, (11941/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [66, 4, 33, 27, 68, 50], ⟨356, false, (74627/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,9, true⟩, [67, 5, 34, 28, 83, 14, 10], ⟨169, true, (138909/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,5, true⟩, [68, 3, 26, 85, 70, 52], ⟨357, false, (141693/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 5,1, false⟩, [69, 4, 27, 86, 54, 17], ⟨157, true, (57829/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,8, true⟩, [70, 5, 28, 87, 51, 68], ⟨178, false, (468857/1000000)⟩⟩]
def state127 : List Endpoint := [⟨178, false, (468857/1000000)⟩, ⟨157, true, (57829/500000)⟩, ⟨357, false, (141693/500000)⟩, ⟨169, true, (138909/500000)⟩, ⟨356, false, (74627/250000)⟩, ⟨579, true, (11941/125000)⟩, ⟨578, true, (228737/1000000)⟩, ⟨678, true, (148951/1000000)⟩] ++ state126
theorem checked127 : replayWithCorners facts clauses state126 steps127 = some state127 := by
  decide +kernel

def steps128 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 6, 29, 88, 87, 18, 14], ⟨179, true, (144541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [71, 23, 43, 86, 91, 54, 88], ⟨16, true, (54741/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [22, 46, 79, 3, 82, 62, 10], ⟨478, true, (196597/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,2, false⟩, [72, 18, 9, 4, 65, 93, 92], ⟨27, true, (283887/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [73, 19, 10, 5, 14, 15, 86], ⟨347, false, (72551/200000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [5, 12, 81, 49, 17, 66, 91], ⟨236, true, (52239/250000)⟩⟩]
def state128 : List Endpoint := [⟨236, true, (52239/250000)⟩, ⟨347, false, (72551/200000)⟩, ⟨27, true, (283887/1000000)⟩, ⟨478, true, (196597/1000000)⟩, ⟨16, true, (54741/500000)⟩, ⟨179, true, (144541/1000000)⟩] ++ state127
theorem checked128 : replayWithCorners facts clauses state127 steps128 = some state128 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-12146/15625),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-443963/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-387959/500000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-596239/1000000),[])]
def factor5 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-20771/40000),[])]
def factor8 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [((-149687/200000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((688821/1000000),[])]
def factor12 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-103031/200000),[])]
def factor13 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-377039/1000000),[])]
def factor14 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-22987/50000),[])]
def factor15 : Polynomial := [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12]), ((-412481/1000000),[])]
def factor16 : Polynomial := [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10]), ((-739837/1000000),[])]
def factor17 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-130303/250000),[])]
def factor18 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((688821/1000000),[])]
def factor19 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-52239/250000),[])]
def factor20 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-105713/500000),[])]
def factor21 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-56239/200000),[])]
def factor22 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-138909/500000),[])]
def factor23 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-54741/500000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-188177/500000),[])]
def factor25 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-283887/1000000),[])]
def factor26 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-196597/1000000),[])]
def factor27 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-11941/125000),[])]
def factor28 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-144541/1000000),[])]
def factor29 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-220289/500000),[])]
def factor30 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((72551/200000),[])]
def factor31 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-57829/500000),[])]
def factor32 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-1157/5000),[])]
def factor35 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((74627/250000),[])]
def factor36 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-219301/1000000),[])]
def factor37 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((141693/500000),[])]
def factor38 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-362253/1000000),[])]
def factor40 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor41 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-71591/500000),[])]
def factor42 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor43 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor44 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-93/1000),[])]
def factor45 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-464331/1000000),[])]
def factor46 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-204177/500000),[])]
def factor47 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor48 : Polynomial := [(1,[5]),(-1,[3])]
def factor49 : Polynomial := [(1,[2]),(-1,[4])]
def factor50 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor51 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor52 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor53 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor54 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state128, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (12146/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((12146/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (443963/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((443963/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (387959/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((387959/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (596239/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((596239/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (20771/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((20771/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (50313/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((50313/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (688821/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((688821/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (103031/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((103031/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (377039/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((377039/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (22987/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((22987/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨589, true, (412481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,8,9) false hs (by decide) (by decide +kernel)
    change (((412481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,8,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨158, true, (739837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,8) true hs (by decide) (by decide +kernel)
    change (((739837/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (130303/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((130303/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (311179/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((311179/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (52239/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((52239/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (105713/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((105713/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (56239/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((56239/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (138909/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((138909/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (54741/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((54741/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (188177/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((188177/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (283887/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((283887/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (196597/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((196597/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (11941/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((11941/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (144541/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((144541/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (220289/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((220289/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, false, (72551/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((72551/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (57829/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((57829/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (1157/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((1157/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (74627/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((74627/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (219301/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((219301/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (141693/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((141693/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (362253/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((362253/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (71591/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((71591/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (464331/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((464331/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (204177/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((204177/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor54
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((697831/2000000),(54637/125000)), ((263243/1000000),(158099/500000)), ((99851/125000),(206919/250000)), ((140137/200000),(3511/5000)), ((405299/500000),(835473/1000000)), ((30701/50000),(636721/1000000)), ((93737/200000),(606291/1000000)), ((94691/250000),(458999/1000000)), ((219103/500000),(10163/15625)), ((173809/250000),(207201/250000)), ((482647/500000),(484291/500000)), ((81261/500000),(4099/25000)), ((3187/10000),(64103/200000)), ((986537/1000000),1)]

def box0 : Box := [((697831/2000000),(286227/500000)), ((94459/500000),(106787/250000)), ((653177/1000000),(2719/3125)), ((56827/100000),(841191/1000000)), ((75537/125000),(2719/3125)), ((283319/500000),(841191/1000000)), ((84023/250000),(664403/1000000)), ((145817/500000),(598669/1000000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((446497/500000),1), ((125369/1000000),(102721/500000)), ((64961/500000),(477311/1000000)), ((838453/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(94459/500000)⟩, ⟨0,5,true,(283319/500000)⟩, ⟨1,2,true,(653177/1000000)⟩, ⟨1,4,true,(75537/125000)⟩, ⟨2,3,true,(56827/100000)⟩, ⟨3,10,true,(446497/500000)⟩, ⟨3,11,false,(102721/500000)⟩, ⟨4,13,true,(838453/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((697831/2000000),(286227/500000)), ((94459/500000),(70161/200000)), ((708193/1000000),(434011/500000)), ((56827/100000),(841191/1000000)), ((75537/125000),(2719/3125)), ((283319/500000),(841191/1000000)), ((84023/250000),(664403/1000000)), ((145817/500000),(598669/1000000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((446497/500000),1), ((136531/1000000),(102721/500000)), ((94459/500000),(394951/1000000)), ((855647/1000000),1)]
def cutGroup1 : List Cut := [⟨5,12,true,(94459/500000)⟩, ⟨6,1,false,(208699/500000)⟩, ⟨6,11,true,(136531/1000000)⟩, ⟨7,1,false,(70161/200000)⟩, ⟨7,2,true,(708193/1000000)⟩, ⟨8,12,false,(394951/1000000)⟩, ⟨8,13,true,(855647/1000000)⟩, ⟨9,2,false,(434011/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((697831/2000000),(286227/500000)), ((94459/500000),(70161/200000)), ((708193/1000000),(434011/500000)), ((28917/50000),(369583/500000)), ((343821/500000),(2719/3125)), ((283319/500000),(186477/250000)), ((84023/250000),(664403/1000000)), ((145817/500000),(598669/1000000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((446497/500000),1), ((136531/1000000),(102721/500000)), ((61321/250000),(394951/1000000)), ((451149/500000),1)]
def cutGroup2 : List Cut := [⟨10,4,true,(657581/1000000)⟩, ⟨11,3,false,(369583/500000)⟩, ⟨12,5,false,(186477/250000)⟩, ⟨12,12,true,(61321/250000)⟩, ⟨12,13,true,(451149/500000)⟩, ⟨13,3,true,(57599/100000)⟩, ⟨14,3,true,(28917/50000)⟩, ⟨15,4,true,(343821/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((697831/2000000),(286227/500000)), ((94459/500000),(70161/200000)), ((708193/1000000),(434011/500000)), ((28917/50000),(73811/100000)), ((142511/200000),(2719/3125)), ((283319/500000),(3511/5000)), ((202541/500000),(648549/1000000)), ((307693/1000000),(274971/500000)), ((142211/500000),(704673/1000000)), ((598973/1000000),(874631/1000000)), ((446497/500000),1), ((136531/1000000),(102721/500000)), ((61321/250000),(394951/1000000)), ((458989/500000),1)]
def cutGroup3 : List Cut := [⟨16,4,true,(142511/200000)⟩, ⟨17,5,false,(3511/5000)⟩, ⟨17,13,true,(458989/500000)⟩, ⟨18,3,false,(73811/100000)⟩, ⟨19,7,true,(307693/1000000)⟩, ⟨20,6,false,(648549/1000000)⟩, ⟨21,7,false,(274971/500000)⟩, ⟨22,6,true,(202541/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((697831/2000000),(53339/100000)), ((94459/500000),(70161/200000)), ((708193/1000000),(434011/500000)), ((28917/50000),(73811/100000)), ((142511/200000),(2719/3125)), ((283319/500000),(3511/5000)), ((202541/500000),(648549/1000000)), ((307693/1000000),(491627/1000000)), ((382019/1000000),(697483/1000000)), ((154723/250000),(423553/500000)), ((446497/500000),1), ((136531/1000000),(102721/500000)), ((61321/250000),(394951/1000000)), ((458989/500000),1)]
def cutGroup4 : List Cut := [⟨23,0,false,(53339/100000)⟩, ⟨24,7,false,(491627/1000000)⟩, ⟨25,8,true,(35633/125000)⟩, ⟨26,8,false,(697483/1000000)⟩, ⟨27,9,false,(423553/500000)⟩, ⟨28,8,true,(17423/50000)⟩, ⟨29,9,true,(154723/250000)⟩, ⟨30,8,true,(382019/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((697831/2000000),(53339/100000)), ((94459/500000),(70161/200000)), ((708193/1000000),(434011/500000)), ((28917/50000),(73811/100000)), ((142511/200000),(2719/3125)), ((283319/500000),(3511/5000)), ((411027/1000000),(318817/500000)), ((307693/1000000),(491627/1000000)), ((213753/500000),(10163/15625)), ((2077/3125),(831387/1000000)), ((446497/500000),1), ((136531/1000000),(102721/500000)), ((61321/250000),(394951/1000000)), ((458989/500000),1)]
def cutGroup5 : List Cut := [⟨31,9,false,(831387/1000000)⟩, ⟨32,8,false,(681793/1000000)⟩, ⟨33,8,true,(52317/125000)⟩, ⟨34,6,false,(318817/500000)⟩, ⟨35,6,true,(411027/1000000)⟩, ⟨36,8,false,(10163/15625)⟩, ⟨37,8,true,(213753/500000)⟩, ⟨38,9,true,(2077/3125)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((697831/2000000),(53339/100000)), ((94459/500000),(70161/200000)), ((708193/1000000),(434011/500000)), ((28917/50000),(73811/100000)), ((142511/200000),(2719/3125)), ((283319/500000),(3511/5000)), ((93737/200000),(606291/1000000)), ((94691/250000),(458999/1000000)), ((213753/500000),(10163/15625)), ((173809/250000),(207201/250000)), ((446497/500000),1), ((136531/1000000),(102721/500000)), ((61321/250000),(394951/1000000)), ((458989/500000),1)]
def cutGroup6 : List Cut := [⟨39,7,false,(458999/1000000)⟩, ⟨40,9,false,(207201/250000)⟩, ⟨41,7,true,(356673/1000000)⟩, ⟨42,6,true,(93737/200000)⟩, ⟨43,6,false,(606291/1000000)⟩, ⟨44,7,true,(94691/250000)⟩, ⟨45,9,true,(21097/31250)⟩, ⟨46,9,true,(173809/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((697831/2000000),(53339/100000)), ((94459/500000),(70161/200000)), ((142511/200000),(835473/1000000)), ((28917/50000),(3511/5000)), ((142511/200000),(835473/1000000)), ((28917/50000),(3511/5000)), ((93737/200000),(606291/1000000)), ((94691/250000),(458999/1000000)), ((219103/500000),(10163/15625)), ((173809/250000),(207201/250000)), ((446497/500000),1), ((27389/200000),(102721/500000)), ((61321/250000),(394951/1000000)), ((458989/500000),1)]
def cutGroup7 : List Cut := [⟨47,8,true,(219103/500000)⟩, ⟨48,3,false,(3511/5000)⟩, ⟨48,5,true,(28917/50000)⟩, ⟨49,2,true,(142511/200000)⟩, ⟨49,4,false,(434011/500000)⟩, ⟨50,11,true,(27389/200000)⟩, ⟨51,2,false,(835473/1000000)⟩, ⟨52,4,false,(835473/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((697831/2000000),(54637/125000)), ((263243/1000000),(70161/200000)), ((366103/500000),(835473/1000000)), ((145227/250000),(3511/5000)), ((142511/200000),(835473/1000000)), ((30701/50000),(3511/5000)), ((93737/200000),(606291/1000000)), ((94691/250000),(458999/1000000)), ((219103/500000),(10163/15625)), ((173809/250000),(207201/250000)), ((446497/500000),1), ((27389/200000),(102721/500000)), ((263243/1000000),(394951/1000000)), ((458989/500000),1)]
def cutGroup8 : List Cut := [⟨53,0,false,(58341/125000)⟩, ⟨53,5,true,(584387/1000000)⟩, ⟨53,12,true,(263243/1000000)⟩, ⟨54,0,false,(54637/125000)⟩, ⟨54,1,true,(263243/1000000)⟩, ⟨54,5,true,(30701/50000)⟩, ⟨1,2,true,(366103/500000)⟩, ⟨2,3,true,(145227/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((697831/2000000),(54637/125000)), ((263243/1000000),(158099/500000)), ((391259/500000),(206919/250000)), ((145227/250000),(3511/5000)), ((142511/200000),(835473/1000000)), ((30701/50000),(3511/5000)), ((93737/200000),(606291/1000000)), ((94691/250000),(458999/1000000)), ((219103/500000),(10163/15625)), ((173809/250000),(207201/250000)), ((91973/100000),1), ((81261/500000),(199499/1000000)), ((263243/1000000),(336847/1000000)), ((188393/200000),1)]
def cutGroup9 : List Cut := [⟨3,10,true,(91973/100000)⟩, ⟨3,11,false,(199499/1000000)⟩, ⟨6,11,true,(81261/500000)⟩, ⟨7,1,false,(158099/500000)⟩, ⟨7,2,true,(391259/500000)⟩, ⟨8,12,false,(336847/1000000)⟩, ⟨8,13,true,(188393/200000)⟩, ⟨9,2,false,(206919/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((697831/2000000),(54637/125000)), ((263243/1000000),(158099/500000)), ((99851/125000),(206919/250000)), ((140137/200000),(3511/5000)), ((142511/200000),(835473/1000000)), ((30701/50000),(636721/1000000)), ((93737/200000),(606291/1000000)), ((94691/250000),(458999/1000000)), ((219103/500000),(10163/15625)), ((173809/250000),(207201/250000)), ((482647/500000),(484291/500000)), ((81261/500000),(199499/1000000)), ((3187/10000),(336847/1000000)), ((986537/1000000),1)]
def cutGroup10 : List Cut := [⟨9,3,true,(590143/1000000)⟩, ⟨9,10,true,(482647/500000)⟩, ⟨12,2,true,(99851/125000)⟩, ⟨12,5,false,(636721/1000000)⟩, ⟨12,12,true,(3187/10000)⟩, ⟨12,13,true,(986537/1000000)⟩, ⟨13,3,true,(140137/200000)⟩, ⟨13,10,false,(484291/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨13,11,false,(4099/25000)⟩, ⟨13,12,false,(64103/200000)⟩, ⟨15,4,true,(50541/62500)⟩, ⟨16,4,true,(405299/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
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
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state128, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor17.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor17 (by simp [coordinateFactors])) (by decide +kernel)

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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hkept86 := retain_endpoints hstate85 retainChecked86
  have hstate86 := replayWithCorners_sound hs hx hr hkept86 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hstate102 := replayWithCorners_sound hs hx hr hstate101 checked102
  have hkept103 := retain_endpoints hstate102 retainChecked103
  have hstate103 := replayWithCorners_sound hs hx hr hkept103 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hstate105 := replayWithCorners_sound hs hx hr hstate104 checked105
  have hstate106 := replayWithCorners_sound hs hx hr hstate105 checked106
  have hstate107 := replayWithCorners_sound hs hx hr hstate106 checked107
  have hkept108 := retain_endpoints hstate107 retainChecked108
  have hstate108 := replayWithCorners_sound hs hx hr hkept108 checked108
  have hstate109 := replayWithCorners_sound hs hx hr hstate108 checked109
  have hstate110 := replayWithCorners_sound hs hx hr hstate109 checked110
  have hstate111 := replayWithCorners_sound hs hx hr hstate110 checked111
  have hstate112 := replayWithCorners_sound hs hx hr hstate111 checked112
  have hkept113 := retain_endpoints hstate112 retainChecked113
  have hstate113 := replayWithCorners_sound hs hx hr hkept113 checked113
  have hstate114 := replayWithCorners_sound hs hx hr hstate113 checked114
  have hstate115 := replayWithCorners_sound hs hx hr hstate114 checked115
  have hstate116 := replayWithCorners_sound hs hx hr hstate115 checked116
  have hkept117 := retain_endpoints hstate116 retainChecked117
  have hstate117 := replayWithCorners_sound hs hx hr hkept117 checked117
  have hstate118 := replayWithCorners_sound hs hx hr hstate117 checked118
  have hstate119 := replayWithCorners_sound hs hx hr hstate118 checked119
  have hstate120 := replayWithCorners_sound hs hx hr hstate119 checked120
  have hkept121 := retain_endpoints hstate120 retainChecked121
  have hstate121 := replayWithCorners_sound hs hx hr hkept121 checked121
  have hstate122 := replayWithCorners_sound hs hx hr hstate121 checked122
  have hstate123 := replayWithCorners_sound hs hx hr hstate122 checked123
  have hkept124 := retain_endpoints hstate123 retainChecked124
  have hstate124 := replayWithCorners_sound hs hx hr hkept124 checked124
  have hstate125 := replayWithCorners_sound hs hx hr hstate124 checked125
  have hstate126 := replayWithCorners_sound hs hx hr hstate125 checked126
  have hstate127 := replayWithCorners_sound hs hx hr hstate126 checked127
  have hstate128 := replayWithCorners_sound hs hx hr hstate127 checked128
  exact coordinate_false p hbox hs hstate128


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨0,(697831/2000000),false⟩)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmmpmmmmh
