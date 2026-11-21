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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmppmmmpl

/-! The scalar contradiction of the BC/FS route Rpmmmppmmmpll. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmpll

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

def splitBox : Box := [((15529/125000),(574467/1000000)), ((125803/1000000),(136053/250000)), ((455787/1000000),(874197/1000000)), ((425533/1000000),(863479/1000000)), ((450547/1000000),(874197/1000000)), ((425483/1000000),(863479/1000000)), ((269787/1000000),(88721/125000)), ((15529/125000),(482273/1000000)), ((263729/1000000),(198269/400000)), ((286049/500000),(851131/1000000)), ((8197/10000),1), ((15529/125000),(240561/687500)), ((125803/1000000),(411921/1000000)), ((793777/1000000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-597730539/4000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-16574965077/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-625394090369/11000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-361503618631/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-69151416419/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-40909073247/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-14318563707/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((35896981497/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-15435969073/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb18 := (Bracket.fact (7,8,1) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht17 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((169376605173/250000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨138, false, (6923394691409/11000000000000)⟩, ⟨358, false, (18770348857/34375000000)⟩, ⟨135, false, (874197/1000000)⟩, ⟨345, false, (13718440749/25000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨279, false, (739739/2000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨128, false, (8787570992721/11000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (374197/500000)⟩, ⟨58, false, (109471/125000)⟩, ⟨49, false, (837863430297/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨29, false, (65972153061/125000000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨134, true, (8510115787/20000000000)⟩, ⟨345, true, (125803/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (837869720447/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((837869720447/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (11490214197/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((11490214197/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (11489889453/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((11489889453/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (113381929631/171875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((113381929631/171875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (169376605173/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((169376605173/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (6923394691409/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((6923394691409/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (18770348857/34375000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((18770348857/34375000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (874197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((874197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (13718440749/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((13718440749/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (874197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((874197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (739739/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((739739/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (487924428447/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((487924428447/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (8787570992721/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((8787570992721/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (885085943387/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((885085943387/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (874197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((874197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (374197/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((374197/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109471/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109471/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (837863430297/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((837863430297/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (5193269728293/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((5193269728293/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (874197/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((874197/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (65972153061/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((65972153061/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (6008383335717/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((6008383335717/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (93218524301/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-93218524301/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (8510115787/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-8510115787/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (125803/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-125803/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (8509785803/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-8509785803/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (4949827029167/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-4949827029167/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,2,6,8,9⟩
def clause : Clause := [[(-1,[267, 789]), (-1,[278, 679]), (1,[279, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 4 8 9
def clause : Clause := [[(-1,[248, 79]), (-1,[489, 27]), (-1,[289, 47]), (1,[249, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 1 6 7
def clause : Clause := [[(-1,[136, 78]), (1,[167, 38]), (-1,[367, 18]), (-1,[137, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (1,[169, 38]), (-1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (1,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C91

namespace C92
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C92

namespace C93
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (1,[47, 127]), (-1,[17, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.1
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.2
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [55, 45, 36], ⟨349, true, (209523/500000)⟩⟩, ⟨.polynomial 1, [97, 88, 95, 92, 26], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [96, 60, 94, 64, 15], ⟨29, true, (113271/1000000)⟩⟩, ⟨.polynomial 3, [73, 67, 70, 69, 19], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 4, [57, 50, 56, 55, 9], ⟨356, true, (133561/1000000)⟩⟩, ⟨.polynomial 5, [73, 46, 72, 47, 21], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 6, [62, 48, 60, 50, 15], ⟨148, true, (119399/1000000)⟩⟩, ⟨.polynomial 7, [98, 72, 92, 84, 32], ⟨357, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (131143/1000000)⟩, ⟨148, true, (119399/1000000)⟩, ⟨489, true, (106073/1000000)⟩, ⟨356, true, (133561/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (113271/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨349, true, (209523/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [102, 47, 90, 79, 20], ⟨14, true, (134277/1000000)⟩⟩, ⟨.polynomial 9, [103, 38, 91, 72, 21], ⟨18, true, (26589/250000)⟩⟩, ⟨.polynomial 10, [8, 44, 92, 63, 15], ⟨15, true, (1716/15625)⟩⟩, ⟨.polynomial 11, [86, 38, 70, 56, 22], ⟨378, true, (140303/1000000)⟩⟩, ⟨.polynomial 12, [73, 39, 71, 40, 23], ⟨678, true, (18707/200000)⟩⟩, ⟨.polynomial 13, [102, 55, 97, 67, 20], ⟨48, true, (124157/1000000)⟩⟩, ⟨.polynomial 14, [88, 8, 72, 68, 18], ⟨248, true, (14099/125000)⟩⟩, ⟨.polynomial 15, [12, 54, 97, 82, 34], ⟨129, true, (114749/1000000)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (114749/1000000)⟩, ⟨248, true, (14099/125000)⟩, ⟨48, true, (124157/1000000)⟩, ⟨678, true, (18707/200000)⟩, ⟨378, true, (140303/1000000)⟩, ⟨15, true, (1716/15625)⟩, ⟨18, true, (26589/250000)⟩, ⟨14, true, (134277/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [89, 43, 74, 61, 20], ⟨279, true, (137171/1000000)⟩⟩, ⟨.polynomial 17, [52, 113, 67, 112, 9, 111, 25], ⟨27, true, (112887/1000000)⟩⟩, ⟨.polynomial 18, [3, 97, 12, 0, 76, 106, 33], ⟨78, true, (49763/500000)⟩⟩, ⟨.polynomial 19, [91, 99, 85, 5, 89, 103, 43], ⟨456, true, (145257/1000000)⟩⟩, ⟨.polynomial 20, [71, 1, 68, 10, 70, 100, 41], ⟨167, true, (47757/500000)⟩⟩, ⟨.polynomial 21, [72, 99, 67, 11, 70, 101, 42], ⟨169, true, (32717/250000)⟩⟩, ⟨.polynomial 22, [108, 7, 102, 94, 106, 92, 48], ⟨568, true, (143861/1000000)⟩⟩, ⟨.polynomial 23, [61, 20, 103, 90, 9, 19, 33], ⟨46, true, (20901/200000)⟩⟩]
def state2 : List Endpoint := [⟨46, true, (20901/200000)⟩, ⟨568, true, (143861/1000000)⟩, ⟨169, true, (32717/250000)⟩, ⟨167, true, (47757/500000)⟩, ⟨456, true, (145257/1000000)⟩, ⟨78, true, (49763/500000)⟩, ⟨27, true, (112887/1000000)⟩, ⟨279, true, (137171/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [64, 82, 61, 8, 17, 7, 39], ⟨178, true, (26193/250000)⟩⟩, ⟨.polynomial 25, [95, 70, 86, 24, 94, 71, 42], ⟨467, true, (983/10000)⟩⟩, ⟨.polynomial 26, [121, 66, 91, 17, 111, 97, 29], ⟨27, true, (6789/50000)⟩⟩, ⟨.polynomial 27, [118, 67, 16, 82, 25, 70, 35], ⟨47, true, (114391/1000000)⟩⟩, ⟨.polynomial 28, [81, 108, 17, 75, 26, 5, 50], ⟨168, true, (102969/1000000)⟩⟩, ⟨.polynomial 29, [2, 114, 94], ⟨25, true, (16089/50000)⟩⟩, ⟨.polynomial 30, [2, 115, 73], ⟨45, true, (300391/1000000)⟩⟩, ⟨.polynomial 31, [107, 97, 26], ⟨235, true, (319561/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (319561/1000000)⟩, ⟨45, true, (300391/1000000)⟩, ⟨25, true, (16089/50000)⟩, ⟨168, true, (102969/1000000)⟩, ⟨47, true, (114391/1000000)⟩, ⟨27, true, (6789/50000)⟩, ⟨467, true, (983/10000)⟩, ⟨178, true, (26193/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨235, true, (319561/1000000)⟩, ⟨45, true, (300391/1000000)⟩, ⟨25, true, (16089/50000)⟩, ⟨168, true, (102969/1000000)⟩, ⟨47, true, (114391/1000000)⟩, ⟨27, true, (6789/50000)⟩, ⟨467, true, (983/10000)⟩, ⟨178, true, (26193/250000)⟩, ⟨46, true, (20901/200000)⟩, ⟨169, true, (32717/250000)⟩, ⟨167, true, (47757/500000)⟩, ⟨456, true, (145257/1000000)⟩, ⟨279, true, (137171/1000000)⟩, ⟨129, true, (114749/1000000)⟩, ⟨248, true, (14099/125000)⟩, ⟨48, true, (124157/1000000)⟩, ⟨678, true, (18707/200000)⟩, ⟨378, true, (140303/1000000)⟩, ⟨15, true, (1716/15625)⟩, ⟨14, true, (134277/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨349, true, (209523/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨138, false, (6923394691409/11000000000000)⟩, ⟨135, false, (874197/1000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨128, false, (8787570992721/11000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (109471/125000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨29, false, (65972153061/125000000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨134, true, (8510115787/20000000000)⟩, ⟨345, true, (125803/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 23, 24, 28, 31, 32, 33, 34, 35, 36, 37, 38, 40, 42, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 80, 83, 85, 86, 87, 88, 89, 90, 92, 93, 97, 98, 99, 102, 103, 106, 107, 108, 112, 113, 114, 115, 116, 117, 118, 121, 122, 123, 124, 125, 126, 128] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [79, 21, 61], ⟨239, true, (317143/1000000)⟩⟩, ⟨.polynomial 33, [76, 74, 12], ⟨245, true, (331257/1000000)⟩⟩, ⟨.polynomial 34, [77, 73, 8], ⟨247, true, (2843/10000)⟩⟩, ⟨.polynomial 35, [75, 15, 51], ⟨259, true, (323171/1000000)⟩⟩, ⟨.polynomial 36, [75, 74, 20], ⟨278, true, (55907/200000)⟩⟩, ⟨.polynomial 37, [25, 65, 53], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 38, [69, 68, 16], ⟨137, true, (140757/500000)⟩⟩, ⟨.polynomial 39, [70, 68, 16], ⟨139, true, (79217/250000)⟩⟩]
def state4 : List Endpoint := [⟨139, true, (79217/250000)⟩, ⟨137, true, (140757/500000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨278, true, (55907/200000)⟩, ⟨259, true, (323171/1000000)⟩, ⟨247, true, (2843/10000)⟩, ⟨245, true, (331257/1000000)⟩, ⟨239, true, (317143/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [25, 68, 53], ⟨389, true, (326303/1000000)⟩⟩, ⟨.polynomial 41, [16, 56, 54], ⟨189, true, (72693/250000)⟩⟩, ⟨.polynomial 42, [26, 56, 55], ⟨689, true, (55907/200000)⟩⟩, ⟨.polynomial 43, [4, 40], ⟨178, true, (13539/125000)⟩⟩, ⟨.polynomial 44, [30], ⟨13, true, (1716/15625)⟩⟩, ⟨.polynomial 45, [72], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 46, [78], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [59, 90, 23, 106, 58, 53], ⟨56, false, (597/1000)⟩⟩]
def state5 : List Endpoint := [⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (1716/15625)⟩, ⟨178, true, (13539/125000)⟩, ⟨689, true, (55907/200000)⟩, ⟨189, true, (72693/250000)⟩, ⟨389, true, (326303/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [60, 91, 24, 107, 103, 93, 81], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [60, 89, 102, 22, 110, 57], ⟨37, false, (62601/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [61, 90, 103, 23, 62, 54], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [62, 91, 104, 24, 108, 19], ⟨357, true, (13661/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [63, 92, 105, 25, 35, 34, 77], ⟨478, true, (99867/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [63, 91, 101, 112, 22, 19, 78], ⟨456, true, (42219/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 92, 102, 113, 26, 19, 1], ⟨467, true, (133741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [5, 85, 104, 111, 38, 88, 2], ⟨468, true, (12331/125000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (12331/125000)⟩, ⟨467, true, (133741/1000000)⟩, ⟨456, true, (42219/250000)⟩, ⟨478, true, (99867/1000000)⟩, ⟨357, true, (13661/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨37, false, (62601/100000)⟩, ⟨368, true, (118069/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [63, 7, 104, 112, 107, 17, 12], ⟨167, true, (2663/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [64, 8, 105, 113, 107, 17, 15], ⟨169, true, (176057/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [64, 84, 111, 30, 108, 80, 77], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [63, 5, 100, 102, 119, 46, 45], ⟨16, true, (100831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [64, 6, 101, 103, 102, 24], ⟨269, true, (17137/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [65, 7, 102, 104, 64, 85], ⟨469, false, (62601/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 83, 42, 27, 107, 95, 21], ⟨378, true, (168873/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [62, 20, 2, 101, 29, 88, 87], ⟨456, true, (33837/200000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (33837/200000)⟩, ⟨378, true, (168873/1000000)⟩, ⟨469, false, (62601/100000)⟩, ⟨269, true, (17137/125000)⟩, ⟨16, true, (100831/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨169, true, (176057/1000000)⟩, ⟨167, true, (2663/20000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [63, 77, 44, 27, 30, 89, 88], ⟨457, true, (59173/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [63, 85, 26, 13, 126, 35, 125], ⟨27, true, (166673/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [63, 37, 17, 97, 127, 126, 124], ⟨26, true, (120483/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [63, 9, 96, 98, 99, 29], ⟨356, true, (138797/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [63, 81, 96, 5, 35, 105], ⟨279, true, (142549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 89, 92, 4, 45, 123, 9], ⟨67, true, (32567/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [63, 11, 91, 93, 14, 41, 27], ⟨678, true, (32157/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 85, 92, 16, 58, 11, 121], ⟨17, true, (20059/200000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (20059/200000)⟩, ⟨678, true, (32157/250000)⟩, ⟨67, true, (32567/250000)⟩, ⟨279, true, (142549/1000000)⟩, ⟨356, true, (138797/1000000)⟩, ⟨26, true, (120483/1000000)⟩, ⟨27, true, (166673/1000000)⟩, ⟨457, true, (59173/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨17, true, (20059/200000)⟩, ⟨678, true, (32157/250000)⟩, ⟨67, true, (32567/250000)⟩, ⟨279, true, (142549/1000000)⟩, ⟨356, true, (138797/1000000)⟩, ⟨26, true, (120483/1000000)⟩, ⟨27, true, (166673/1000000)⟩, ⟨457, true, (59173/500000)⟩, ⟨456, true, (33837/200000)⟩, ⟨378, true, (168873/1000000)⟩, ⟨469, false, (62601/100000)⟩, ⟨269, true, (17137/125000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨169, true, (176057/1000000)⟩, ⟨167, true, (2663/20000)⟩, ⟨468, true, (12331/125000)⟩, ⟨467, true, (133741/1000000)⟩, ⟨357, true, (13661/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (1716/15625)⟩, ⟨168, true, (102969/1000000)⟩, ⟨47, true, (114391/1000000)⟩, ⟨129, true, (114749/1000000)⟩, ⟨248, true, (14099/125000)⟩, ⟨15, true, (1716/15625)⟩, ⟨349, true, (209523/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨138, false, (6923394691409/11000000000000)⟩, ⟨135, false, (874197/1000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨128, false, (8787570992721/11000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (109471/125000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨29, false, (65972153061/125000000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨134, true, (8510115787/20000000000)⟩, ⟨345, true, (125803/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 21, 23, 24, 25, 26, 27, 43, 44, 53, 54, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 95, 96, 97, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 128, 129, 132, 133] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [72, 49], ⟨89, true, (6254/15625)⟩⟩, ⟨.polynomial 48, [89, 46], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 49, [8, 88, 77], ⟨25, true, (352673/1000000)⟩⟩, ⟨.polynomial 50, [8, 86, 76], ⟨28, true, (306483/1000000)⟩⟩, ⟨.polynomial 51, [91, 6, 69], ⟨37, true, (79067/250000)⟩⟩, ⟨.polynomial 52, [92, 88, 24], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 53, [31, 92, 13], ⟨45, true, (325737/1000000)⟩⟩, ⟨.polynomial 54, [93, 9, 63], ⟨56, true, (79067/250000)⟩⟩]
def state9 : List Endpoint := [⟨56, true, (79067/250000)⟩, ⟨45, true, (325737/1000000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨37, true, (79067/250000)⟩, ⟨28, true, (306483/1000000)⟩, ⟨25, true, (352673/1000000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨89, true, (6254/15625)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [90, 84, 12], ⟨235, true, (324797/1000000)⟩⟩, ⟨.polynomial 56, [91, 20, 73], ⟨239, true, (40387/125000)⟩⟩, ⟨.polynomial 57, [88, 86, 18], ⟨245, true, (71037/200000)⟩⟩, ⟨.polynomial 58, [89, 85, 27], ⟨247, true, (319741/1000000)⟩⟩, ⟨.polynomial 59, [87, 15, 66], ⟨259, true, (328549/1000000)⟩⟩, ⟨.polynomial 60, [30, 76, 67], ⟨359, true, (32261/100000)⟩⟩, ⟨.polynomial 61, [80, 79, 28], ⟨137, true, (6383/20000)⟩⟩, ⟨.polynomial 62, [81, 34, 39], ⟨138, true, (157019/500000)⟩⟩]
def state10 : List Endpoint := [⟨138, true, (157019/500000)⟩, ⟨137, true, (6383/20000)⟩, ⟨359, true, (32261/100000)⟩, ⟨259, true, (328549/1000000)⟩, ⟨247, true, (319741/1000000)⟩, ⟨245, true, (71037/200000)⟩, ⟨239, true, (40387/125000)⟩, ⟨235, true, (324797/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [82, 80, 29], ⟨139, true, (362057/1000000)⟩⟩, ⟨.polynomial 64, [26, 80, 69], ⟨389, true, (354873/1000000)⟩⟩, ⟨.polynomial 65, [25, 78, 76], ⟨145, true, (152173/500000)⟩⟩, ⟨.polynomial 66, [79, 78, 31], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 67, [78, 76, 34], ⟨156, true, (6383/20000)⟩⟩, ⟨.polynomial 68, [22, 74, 73], ⟨689, true, (78657/250000)⟩⟩, ⟨.polynomial 69, [111, 21, 18, 106, 70], ⟨18, true, (62267/500000)⟩⟩, ⟨.polynomial 2, [112, 95, 19, 49, 63], ⟨29, true, (62407/500000)⟩⟩]
def state11 : List Endpoint := [⟨29, true, (62407/500000)⟩, ⟨18, true, (62267/500000)⟩, ⟨689, true, (78657/250000)⟩, ⟨156, true, (6383/20000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (152173/500000)⟩, ⟨389, true, (354873/1000000)⟩, ⟨139, true, (362057/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 70, [104, 101, 14, 51, 62], ⟨234, true, (115517/1000000)⟩⟩, ⟨.polynomial 3, [103, 12, 102, 101, 68], ⟨269, true, (137821/1000000)⟩⟩, ⟨.polynomial 71, [97, 10, 94, 93, 48], ⟨358, true, (144311/1000000)⟩⟩, ⟨.polynomial 4, [94, 91, 13, 93, 62], ⟨356, true, (34887/250000)⟩⟩, ⟨.polynomial 72, [26, 90, 21, 96, 49], ⟨48, true, (24643/125000)⟩⟩, ⟨.polynomial 73, [4, 91, 18, 97, 50], ⟨248, true, (8941/62500)⟩⟩, ⟨.polynomial 6, [100, 92, 98, 11, 51], ⟨148, true, (221817/1000000)⟩⟩, ⟨.polynomial 74, [99, 92, 60, 93, 52], ⟨489, true, (155621/1000000)⟩⟩]
def state12 : List Endpoint := [⟨489, true, (155621/1000000)⟩, ⟨148, true, (221817/1000000)⟩, ⟨248, true, (8941/62500)⟩, ⟨48, true, (24643/125000)⟩, ⟨356, true, (34887/250000)⟩, ⟨358, true, (144311/1000000)⟩, ⟨269, true, (137821/1000000)⟩, ⟨234, true, (115517/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 7, [120, 107, 118, 23, 82], ⟨357, true, (34329/250000)⟩⟩, ⟨.polynomial 75, [121, 90, 61, 19, 70], ⟨59, true, (114359/1000000)⟩⟩, ⟨.polynomial 76, [101, 96, 7, 15, 65], ⟨345, true, (2589/20000)⟩⟩, ⟨.polynomial 77, [8, 96, 21, 97, 56], ⟨589, true, (141907/1000000)⟩⟩, ⟨.polynomial 8, [125, 16, 120, 115, 75], ⟨14, true, (8691/62500)⟩⟩, ⟨.polynomial 10, [60, 94, 121, 104, 72], ⟨15, true, (110339/1000000)⟩⟩, ⟨.polynomial 16, [28, 90, 110, 101, 72], ⟨279, true, (35847/250000)⟩⟩, ⟨.polynomial 78, [116, 91, 0, 7, 77], ⟨479, true, (19871/200000)⟩⟩]
def state13 : List Endpoint := [⟨479, true, (19871/200000)⟩, ⟨279, true, (35847/250000)⟩, ⟨15, true, (110339/1000000)⟩, ⟨14, true, (8691/62500)⟩, ⟨589, true, (141907/1000000)⟩, ⟨345, true, (2589/20000)⟩, ⟨59, true, (114359/1000000)⟩, ⟨357, true, (34329/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨479, true, (19871/200000)⟩, ⟨279, true, (35847/250000)⟩, ⟨15, true, (110339/1000000)⟩, ⟨14, true, (8691/62500)⟩, ⟨589, true, (141907/1000000)⟩, ⟨345, true, (2589/20000)⟩, ⟨59, true, (114359/1000000)⟩, ⟨357, true, (34329/250000)⟩, ⟨489, true, (155621/1000000)⟩, ⟨148, true, (221817/1000000)⟩, ⟨248, true, (8941/62500)⟩, ⟨48, true, (24643/125000)⟩, ⟨356, true, (34887/250000)⟩, ⟨358, true, (144311/1000000)⟩, ⟨269, true, (137821/1000000)⟩, ⟨29, true, (62407/500000)⟩, ⟨18, true, (62267/500000)⟩, ⟨689, true, (78657/250000)⟩, ⟨156, true, (6383/20000)⟩, ⟨145, true, (152173/500000)⟩, ⟨389, true, (354873/1000000)⟩, ⟨139, true, (362057/1000000)⟩, ⟨137, true, (6383/20000)⟩, ⟨247, true, (319741/1000000)⟩, ⟨245, true, (71037/200000)⟩, ⟨56, true, (79067/250000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨37, true, (79067/250000)⟩, ⟨25, true, (352673/1000000)⟩, ⟨17, true, (20059/200000)⟩, ⟨678, true, (32157/250000)⟩, ⟨26, true, (120483/1000000)⟩, ⟨27, true, (166673/1000000)⟩, ⟨457, true, (59173/500000)⟩, ⟨469, false, (62601/100000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨468, true, (12331/125000)⟩, ⟨247, false, (597/1000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨13, true, (1716/15625)⟩, ⟨47, true, (114391/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨138, false, (6923394691409/11000000000000)⟩, ⟨135, false, (874197/1000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨134, true, (8510115787/20000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 25, 28, 29, 32, 34, 35, 37, 40, 41, 45, 46, 47, 50, 52, 55, 58, 59, 60, 61, 63, 65, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 79, [71, 27, 13, 42, 77, 93, 40], ⟨78, true, (44583/250000)⟩⟩, ⟨.polynomial 19, [25, 91, 84, 12, 86, 93, 60], ⟨456, true, (34131/200000)⟩⟩, ⟨.polynomial 80, [19, 26, 6, 87, 67, 12, 56], ⟨568, true, (37717/200000)⟩⟩, ⟨.polynomial 81, [79, 34, 5, 92, 44, 86, 61], ⟨126, true, (119069/1000000)⟩⟩, ⟨.polynomial 82, [75, 93, 17, 89, 81, 87, 44], ⟨268, true, (25097/250000)⟩⟩, ⟨.polynomial 23, [41, 20, 95, 89, 16, 19, 56], ⟨46, true, (23799/200000)⟩⟩, ⟨.polynomial 83, [31, 27, 71, 47, 12, 81, 56], ⟨69, true, (178201/1000000)⟩⟩, ⟨.polynomial 84, [17, 80, 15, 96, 91, 45, 58], ⟨346, true, (25101/200000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (25101/200000)⟩, ⟨69, true, (178201/1000000)⟩, ⟨46, true, (23799/200000)⟩, ⟨268, true, (25097/250000)⟩, ⟨126, true, (119069/1000000)⟩, ⟨568, true, (37717/200000)⟩, ⟨456, true, (34131/200000)⟩, ⟨78, true, (44583/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 27, [103, 77, 10, 86, 49, 41, 58], ⟨47, true, (3691/31250)⟩⟩, ⟨.polynomial 85, [19, 73, 17, 91, 89, 42, 63], ⟨578, true, (5029/40000)⟩⟩, ⟨.polynomial 86, [81, 32, 23, 79, 87, 78, 50], ⟨178, true, (1057/6250)⟩⟩, ⟨.polynomial 28, [87, 101, 13, 49, 52, 8, 69], ⟨168, true, (14053/125000)⟩⟩, ⟨.polynomial 87, [43, 102, 7], ⟨28, true, (313871/1000000)⟩⟩, ⟨.polynomial 88, [107, 7, 5], ⟨34, true, (27/80)⟩⟩, ⟨.polynomial 30, [5, 107, 47], ⟨45, true, (164729/500000)⟩⟩, ⟨.polynomial 31, [104, 98, 27], ⟨235, true, (81387/250000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (81387/250000)⟩, ⟨45, true, (164729/500000)⟩, ⟨34, true, (27/80)⟩, ⟨28, true, (313871/1000000)⟩, ⟨168, true, (14053/125000)⟩, ⟨178, true, (1057/6250)⟩, ⟨578, true, (5029/40000)⟩, ⟨47, true, (3691/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [101, 99, 14], ⟨245, true, (71331/200000)⟩⟩, ⟨.polynomial 35, [99, 18, 81], ⟨259, true, (82347/250000)⟩⟩, ⟨.polynomial 89, [14, 13, 6], ⟨128, true, (331881/1000000)⟩⟩, ⟨.polynomial 36, [100, 14, 49], ⟨278, true, (10063/31250)⟩⟩, ⟨.polynomial 90, [98, 92, 20], ⟨349, true, (425401/1000000)⟩⟩, ⟨.polynomial 37, [28, 93, 85], ⟨359, true, (80829/250000)⟩⟩, ⟨.polynomial 41, [11, 57, 84], ⟨189, true, (380189/1000000)⟩⟩, ⟨.polynomial 91, [88, 62], ⟨59, true, (116181/1000000)⟩⟩]
def state16 : List Endpoint := [⟨59, true, (116181/1000000)⟩, ⟨189, true, (380189/1000000)⟩, ⟨359, true, (80829/250000)⟩, ⟨349, true, (425401/1000000)⟩, ⟨278, true, (10063/31250)⟩, ⟨128, true, (331881/1000000)⟩, ⟨259, true, (82347/250000)⟩, ⟨245, true, (71331/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 92, [112, 61], ⟨234, true, (116181/1000000)⟩⟩, ⟨.polynomial 44, [27], ⟨13, true, (110339/1000000)⟩⟩, ⟨.polynomial 45, [45], ⟨134, false, (347827/500000)⟩⟩, ⟨.polynomial 46, [32], ⟨135, false, (17411/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [89, 113, 22, 59, 54, 115, 105], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [89, 111, 122, 61, 124, 13], ⟨357, true, (137417/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [90, 112, 123, 62, 41, 40, 101], ⟨478, true, (113783/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [90, 26, 121, 62, 16, 14, 102], ⟨456, true, (45337/250000)⟩⟩]
def state17 : List Endpoint := [⟨456, true, (45337/250000)⟩, ⟨478, true, (113783/1000000)⟩, ⟨357, true, (137417/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (17411/20000)⟩, ⟨134, false, (347827/500000)⟩, ⟨13, true, (110339/1000000)⟩, ⟨234, true, (116181/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [91, 27, 122, 63, 23, 55, 1], ⟨467, true, (29929/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [90, 4, 123, 127, 36, 112, 42], ⟨146, true, (42357/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [91, 5, 124, 128, 63, 56, 23], ⟨167, true, (156963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [92, 6, 125, 129, 126, 56, 12], ⟨169, true, (50643/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [92, 26, 35, 129, 127, 103, 13], ⟨179, true, (123497/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [92, 5, 120, 122, 133, 40, 39], ⟨16, true, (12693/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [93, 6, 121, 123, 122, 20], ⟨269, true, (68967/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [93, 39, 40, 62, 126, 116, 59], ⟨378, true, (188781/1000000)⟩⟩]
def state18 : List Endpoint := [⟨378, true, (188781/1000000)⟩, ⟨269, true, (68967/500000)⟩, ⟨16, true, (12693/125000)⟩, ⟨179, true, (123497/1000000)⟩, ⟨169, true, (50643/250000)⟩, ⟨167, true, (156963/1000000)⟩, ⟨146, true, (42357/200000)⟩, ⟨467, true, (29929/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨378, true, (188781/1000000)⟩, ⟨269, true, (68967/500000)⟩, ⟨16, true, (12693/125000)⟩, ⟨179, true, (123497/1000000)⟩, ⟨169, true, (50643/250000)⟩, ⟨167, true, (156963/1000000)⟩, ⟨146, true, (42357/200000)⟩, ⟨467, true, (29929/200000)⟩, ⟨357, true, (137417/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (17411/20000)⟩, ⟨134, false, (347827/500000)⟩, ⟨13, true, (110339/1000000)⟩, ⟨234, true, (116181/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨359, true, (80829/250000)⟩, ⟨349, true, (425401/1000000)⟩, ⟨278, true, (10063/31250)⟩, ⟨128, true, (331881/1000000)⟩, ⟨245, true, (71331/200000)⟩, ⟨34, true, (27/80)⟩, ⟨28, true, (313871/1000000)⟩, ⟨168, true, (14053/125000)⟩, ⟨178, true, (1057/6250)⟩, ⟨578, true, (5029/40000)⟩, ⟨47, true, (3691/31250)⟩, ⟨346, true, (25101/200000)⟩, ⟨69, true, (178201/1000000)⟩, ⟨268, true, (25097/250000)⟩, ⟨479, true, (19871/200000)⟩, ⟨279, true, (35847/250000)⟩, ⟨14, true, (8691/62500)⟩, ⟨345, true, (2589/20000)⟩, ⟨489, true, (155621/1000000)⟩, ⟨148, true, (221817/1000000)⟩, ⟨248, true, (8941/62500)⟩, ⟨48, true, (24643/125000)⟩, ⟨356, true, (34887/250000)⟩, ⟨18, true, (62267/500000)⟩, ⟨689, true, (78657/250000)⟩, ⟨156, true, (6383/20000)⟩, ⟨145, true, (152173/500000)⟩, ⟨137, true, (6383/20000)⟩, ⟨56, true, (79067/250000)⟩, ⟨25, true, (352673/1000000)⟩, ⟨469, false, (62601/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨145, false, (11489889453/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨138, false, (6923394691409/11000000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 26, 27, 28, 29, 30, 31, 32, 33, 35, 40, 41, 43, 45, 48, 49, 50, 51, 52, 56, 57, 58, 59, 62, 65, 68, 74, 80, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [54, 39, 1, 28, 19, 73, 72], ⟨456, true, (18789/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [55, 65, 31, 18, 20, 74, 73], ⟨457, true, (15131/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 42, 79, 39, 48, 52], ⟨456, false, (41469/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 73, 45, 11, 100, 47, 99], ⟨27, true, (94099/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [57, 26, 13, 81, 101, 100, 25], ⟨26, true, (25127/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [57, 9, 80, 82, 83, 20], ⟨356, true, (27929/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [58, 10, 81, 83, 85, 40, 39], ⟨468, true, (59639/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [59, 11, 82, 84, 17, 76], ⟨156, false, (618787/1000000)⟩⟩]
def state19 : List Endpoint := [⟨156, false, (618787/1000000)⟩, ⟨468, true, (59639/500000)⟩, ⟨356, true, (27929/200000)⟩, ⟨26, true, (25127/200000)⟩, ⟨27, true, (94099/500000)⟩, ⟨456, false, (41469/100000)⟩, ⟨457, true, (15131/125000)⟩, ⟨456, true, (18789/100000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [59, 72, 82, 8, 21, 43, 65], ⟨247, false, (118233/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [59, 79, 80, 7, 45, 101, 47], ⟨78, true, (47243/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 13, 39, 81, 3, 32, 49], ⟨678, true, (146629/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [56, 76, 40, 18, 42, 13, 102], ⟨17, true, (50599/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 17, 80, 82, 85, 46, 5], ⟨478, true, (116309/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [61, 36, 37, 83, 56, 15, 103], ⟨67, true, (139347/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [61, 78, 17, 37, 55, 87, 86], ⟨457, true, (24297/200000)⟩⟩, ⟨.polynomial 49, [11, 108, 98], ⟨25, true, (187099/500000)⟩⟩]
def state20 : List Endpoint := [⟨25, true, (187099/500000)⟩, ⟨457, true, (24297/200000)⟩, ⟨67, true, (139347/1000000)⟩, ⟨478, true, (116309/1000000)⟩, ⟨17, true, (50599/500000)⟩, ⟨678, true, (146629/1000000)⟩, ⟨78, true, (47243/250000)⟩, ⟨247, false, (118233/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 52, [110, 106, 25], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 53, [42, 110, 2], ⟨45, true, (332597/1000000)⟩⟩, ⟨.polynomial 54, [111, 4, 86], ⟨56, true, (325347/1000000)⟩⟩, ⟨.polynomial 55, [108, 103, 13], ⟨235, true, (65129/200000)⟩⟩, ⟨.polynomial 56, [109, 21, 95], ⟨239, true, (161967/500000)⟩⟩, ⟨.polynomial 57, [107, 105, 20], ⟨245, true, (37389/100000)⟩⟩, ⟨.polynomial 58, [108, 104, 29], ⟨247, true, (67129/200000)⟩⟩, ⟨.polynomial 93, [49, 100, 29], ⟨134, true, (43029/100000)⟩⟩]
def state21 : List Endpoint := [⟨134, true, (43029/100000)⟩, ⟨247, true, (67129/200000)⟩, ⟨245, true, (37389/100000)⟩, ⟨239, true, (161967/500000)⟩, ⟨235, true, (65129/200000)⟩, ⟨56, true, (325347/1000000)⟩, ⟨45, true, (332597/1000000)⟩, ⟨38, true, (38431/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨134, true, (43029/100000)⟩, ⟨247, true, (67129/200000)⟩, ⟨245, true, (37389/100000)⟩, ⟨239, true, (161967/500000)⟩, ⟨235, true, (65129/200000)⟩, ⟨56, true, (325347/1000000)⟩, ⟨45, true, (332597/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨25, true, (187099/500000)⟩, ⟨457, true, (24297/200000)⟩, ⟨478, true, (116309/1000000)⟩, ⟨17, true, (50599/500000)⟩, ⟨678, true, (146629/1000000)⟩, ⟨78, true, (47243/250000)⟩, ⟨247, false, (118233/200000)⟩, ⟨26, true, (25127/200000)⟩, ⟨27, true, (94099/500000)⟩, ⟨456, false, (41469/100000)⟩, ⟨378, true, (188781/1000000)⟩, ⟨179, true, (123497/1000000)⟩, ⟨169, true, (50643/250000)⟩, ⟨167, true, (156963/1000000)⟩, ⟨146, true, (42357/200000)⟩, ⟨467, true, (29929/200000)⟩, ⟨357, true, (137417/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (17411/20000)⟩, ⟨134, false, (347827/500000)⟩, ⟨13, true, (110339/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨349, true, (425401/1000000)⟩, ⟨128, true, (331881/1000000)⟩, ⟨34, true, (27/80)⟩, ⟨168, true, (14053/125000)⟩, ⟨178, true, (1057/6250)⟩, ⟨69, true, (178201/1000000)⟩, ⟨479, true, (19871/200000)⟩, ⟨345, true, (2589/20000)⟩, ⟨248, true, (8941/62500)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (8509785803/20000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 19, 20, 21, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 40, 42, 44, 46, 47, 51, 53, 56, 59, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 60, [24, 65, 57], ⟨359, true, (323417/1000000)⟩⟩, ⟨.polynomial 61, [69, 68, 22], ⟨137, true, (342963/1000000)⟩⟩, ⟨.polynomial 62, [70, 27, 35], ⟨138, true, (40859/125000)⟩⟩, ⟨.polynomial 63, [71, 69, 23], ⟨139, true, (97143/250000)⟩⟩, ⟨.polynomial 64, [22, 69, 59], ⟨389, true, (374781/1000000)⟩⟩, ⟨.polynomial 65, [14, 67, 66], ⟨145, true, (61497/200000)⟩⟩, ⟨.polynomial 66, [68, 42, 25], ⟨149, true, (78963/250000)⟩⟩, ⟨.polynomial 94, [30, 43, 63], ⟨469, true, (171/500)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (171/500)⟩, ⟨149, true, (78963/250000)⟩, ⟨145, true, (61497/200000)⟩, ⟨389, true, (374781/1000000)⟩, ⟨139, true, (97143/250000)⟩, ⟨138, true, (40859/125000)⟩, ⟨137, true, (342963/1000000)⟩, ⟨359, true, (323417/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 67, [69, 67, 29], ⟨156, true, (342963/1000000)⟩⟩, ⟨.polynomial 95, [43, 28, 64], ⟨189, true, (385617/1000000)⟩⟩, ⟨.polynomial 68, [22, 66, 65], ⟨689, true, (332629/1000000)⟩⟩, ⟨.polynomial 70, [90, 87, 14, 49, 56], ⟨234, true, (126839/1000000)⟩⟩, ⟨.polynomial 71, [49, 9, 82, 81, 39], ⟨358, true, (38401/250000)⟩⟩, ⟨.polynomial 4, [82, 79, 12, 81, 57], ⟨356, true, (69829/500000)⟩⟩, ⟨.polynomial 72, [46, 78, 20, 84, 53], ⟨48, true, (25457/125000)⟩⟩, ⟨.polynomial 73, [3, 79, 17, 85, 54], ⟨248, true, (76091/500000)⟩⟩]
def state23 : List Endpoint := [⟨248, true, (76091/500000)⟩, ⟨48, true, (25457/125000)⟩, ⟨356, true, (69829/500000)⟩, ⟨358, true, (38401/250000)⟩, ⟨234, true, (126839/1000000)⟩, ⟨689, true, (332629/1000000)⟩, ⟨189, true, (385617/1000000)⟩, ⟨156, true, (342963/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 6, [16, 80, 86, 10, 55], ⟨148, true, (8969/40000)⟩⟩, ⟨.polynomial 74, [87, 80, 47, 81, 56], ⟨489, true, (157553/1000000)⟩⟩, ⟨.polynomial 7, [104, 92, 102, 22, 71], ⟨357, true, (13743/100000)⟩⟩, ⟨.polynomial 76, [88, 83, 6, 13, 60], ⟨345, true, (133401/1000000)⟩⟩, ⟨.polynomial 77, [7, 83, 19, 84, 59], ⟨589, true, (9061/62500)⟩⟩, ⟨.polynomial 8, [108, 14, 103, 99, 67], ⟨14, true, (70651/500000)⟩⟩, ⟨.polynomial 9, [109, 12, 104, 53, 68], ⟨18, true, (136757/1000000)⟩⟩, ⟨.polynomial 10, [51, 83, 105, 92, 67], ⟨15, true, (11041/100000)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (11041/100000)⟩, ⟨18, true, (136757/1000000)⟩, ⟨14, true, (70651/500000)⟩, ⟨589, true, (9061/62500)⟩, ⟨345, true, (133401/1000000)⟩, ⟨357, true, (13743/100000)⟩, ⟨489, true, (157553/1000000)⟩, ⟨148, true, (8969/40000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 96, [101, 15, 99, 46, 41], ⟨126, true, (124409/1000000)⟩⟩, ⟨.polynomial 97, [102, 83, 100, 17, 42], ⟨269, true, (139267/1000000)⟩⟩, ⟨.polynomial 16, [29, 81, 98, 91, 69], ⟨279, true, (71753/500000)⟩⟩, ⟨.polynomial 78, [103, 82, 0, 9, 72], ⟨479, true, (99693/1000000)⟩⟩, ⟨.polynomial 98, [12, 63, 10, 43, 104, 109, 73], ⟨46, true, (63747/500000)⟩⟩, ⟨.polynomial 80, [18, 31, 8, 106, 87, 13, 77], ⟨568, true, (41251/200000)⟩⟩, ⟨.polynomial 82, [94, 110, 17, 107, 100, 105, 69], ⟨268, true, (25803/250000)⟩⟩, ⟨.polynomial 83, [36, 27, 89, 59, 60, 99, 57], ⟨69, true, (192993/1000000)⟩⟩]
def state25 : List Endpoint := [⟨69, true, (192993/1000000)⟩, ⟨268, true, (25803/250000)⟩, ⟨568, true, (41251/200000)⟩, ⟨46, true, (63747/500000)⟩, ⟨479, true, (99693/1000000)⟩, ⟨279, true, (71753/500000)⟩, ⟨269, true, (139267/1000000)⟩, ⟨126, true, (124409/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 84, [16, 98, 14, 112, 108, 57, 77], ⟨346, true, (32341/250000)⟩⟩, ⟨.polynomial 27, [119, 95, 9, 104, 61, 42, 59], ⟨47, true, (119093/1000000)⟩⟩, ⟨.polynomial 85, [18, 91, 16, 108, 106, 43, 82], ⟨578, true, (64697/500000)⟩⟩, ⟨.polynomial 86, [99, 33, 22, 97, 105, 96, 74], ⟨178, true, (89591/500000)⟩⟩, ⟨.polynomial 28, [105, 117, 12, 61, 64, 6, 87], ⟨168, true, (115201/1000000)⟩⟩, ⟨.polynomial 99, [52, 8, 114], ⟨24, true, (346129/1000000)⟩⟩, ⟨.polynomial 88, [123, 9, 5], ⟨34, true, (174929/500000)⟩⟩, ⟨.polynomial 31, [119, 114, 25], ⟨235, true, (162829/500000)⟩⟩]
def state26 : List Endpoint := [⟨235, true, (162829/500000)⟩, ⟨34, true, (174929/500000)⟩, ⟨24, true, (346129/1000000)⟩, ⟨168, true, (115201/1000000)⟩, ⟨178, true, (89591/500000)⟩, ⟨578, true, (64697/500000)⟩, ⟨47, true, (119093/1000000)⟩, ⟨346, true, (32341/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨235, true, (162829/500000)⟩, ⟨34, true, (174929/500000)⟩, ⟨24, true, (346129/1000000)⟩, ⟨168, true, (115201/1000000)⟩, ⟨178, true, (89591/500000)⟩, ⟨578, true, (64697/500000)⟩, ⟨47, true, (119093/1000000)⟩, ⟨346, true, (32341/250000)⟩, ⟨69, true, (192993/1000000)⟩, ⟨268, true, (25803/250000)⟩, ⟨46, true, (63747/500000)⟩, ⟨479, true, (99693/1000000)⟩, ⟨279, true, (71753/500000)⟩, ⟨269, true, (139267/1000000)⟩, ⟨126, true, (124409/1000000)⟩, ⟨15, true, (11041/100000)⟩, ⟨18, true, (136757/1000000)⟩, ⟨14, true, (70651/500000)⟩, ⟨345, true, (133401/1000000)⟩, ⟨357, true, (13743/100000)⟩, ⟨489, true, (157553/1000000)⟩, ⟨148, true, (8969/40000)⟩, ⟨248, true, (76091/500000)⟩, ⟨48, true, (25457/125000)⟩, ⟨356, true, (69829/500000)⟩, ⟨234, true, (126839/1000000)⟩, ⟨689, true, (332629/1000000)⟩, ⟨156, true, (342963/1000000)⟩, ⟨145, true, (61497/200000)⟩, ⟨389, true, (374781/1000000)⟩, ⟨139, true, (97143/250000)⟩, ⟨137, true, (342963/1000000)⟩, ⟨247, true, (67129/200000)⟩, ⟨245, true, (37389/100000)⟩, ⟨56, true, (325347/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨25, true, (187099/500000)⟩, ⟨478, true, (116309/1000000)⟩, ⟨17, true, (50599/500000)⟩, ⟨678, true, (146629/1000000)⟩, ⟨78, true, (47243/250000)⟩, ⟨247, false, (118233/200000)⟩, ⟨26, true, (25127/200000)⟩, ⟨27, true, (94099/500000)⟩, ⟨179, true, (123497/1000000)⟩, ⟨146, true, (42357/200000)⟩, ⟨467, true, (29929/200000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 34, 35, 36, 38, 41, 42, 45, 47, 48, 50, 51, 52, 53, 54, 55, 56, 59, 62, 63, 69, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 32, [88, 13, 75], ⟨239, true, (325267/1000000)⟩⟩, ⟨.polynomial 89, [15, 10, 4], ⟨128, true, (171411/500000)⟩⟩, ⟨.polynomial 36, [84, 11, 41], ⟨278, true, (342841/1000000)⟩⟩, ⟨.polynomial 100, [10, 80, 48], ⟨134, true, (434149/1000000)⟩⟩, ⟨.polynomial 90, [84, 78, 15], ⟨349, true, (425739/1000000)⟩⟩, ⟨.polynomial 37, [24, 79, 71], ⟨359, true, (32343/100000)⟩⟩, ⟨.polynomial 101, [52, 17, 71], ⟨469, true, (171169/500000)⟩⟩, ⟨.polynomial 41, [11, 51, 71], ⟨189, true, (395679/1000000)⟩⟩]
def state27 : List Endpoint := [⟨189, true, (395679/1000000)⟩, ⟨469, true, (171169/500000)⟩, ⟨359, true, (32343/100000)⟩, ⟨349, true, (425739/1000000)⟩, ⟨134, true, (434149/1000000)⟩, ⟨278, true, (342841/1000000)⟩, ⟨128, true, (171411/500000)⟩, ⟨239, true, (325267/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 44, [23], ⟨13, true, (11041/100000)⟩⟩, ⟨.polynomial 45, [37], ⟨134, false, (138503/200000)⟩⟩, ⟨.polynomial 45, [6], ⟨145, false, (565851/1000000)⟩⟩, ⟨.polynomial 46, [29], ⟨135, false, (866599/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 98, 22, 54, 47, 99, 91], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [75, 96, 105, 56, 107, 13], ⟨357, true, (17179/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 23, 103, 56, 20, 46, 51], ⟨467, true, (154179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [74, 2, 104, 108, 32, 11, 36], ⟨146, true, (215323/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (215323/1000000)⟩, ⟨467, true, (154179/1000000)⟩, ⟨357, true, (17179/125000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (866599/1000000)⟩, ⟨145, false, (565851/1000000)⟩, ⟨134, false, (138503/200000)⟩, ⟨13, true, (11041/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [75, 3, 105, 109, 54, 47, 20], ⟨167, true, (164183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [76, 4, 106, 110, 107, 47, 9], ⟨169, true, (105423/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [76, 23, 58, 110, 108, 87, 10], ⟨179, true, (62571/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [60, 4, 101, 105, 114, 36, 57], ⟨16, true, (1592/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [77, 13, 33, 106, 107, 99, 49], ⟨368, true, (3843/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [78, 32, 33, 53, 108, 100, 50], ⟨378, true, (50297/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [76, 48, 35, 31, 55, 95, 94], ⟨456, true, (199877/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [77, 87, 35, 20, 56, 96, 95], ⟨457, true, (61441/500000)⟩⟩]
def state29 : List Endpoint := [⟨457, true, (61441/500000)⟩, ⟨456, true, (199877/1000000)⟩, ⟨378, true, (50297/250000)⟩, ⟨368, true, (3843/31250)⟩, ⟨16, true, (1592/15625)⟩, ⟨179, true, (62571/500000)⟩, ⟨169, true, (105423/500000)⟩, ⟨167, true, (164183/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [14, 8, 101, 31, 120, 26, 119], ⟨26, true, (126993/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [15, 9, 102, 32, 77, 45, 74], ⟨689, false, (17711/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 53, 103, 50, 74, 15], ⟨456, false, (402289/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 97, 58, 13, 123, 63, 122], ⟨27, true, (102143/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [81, 10, 103, 105, 106, 22], ⟨356, true, (6983/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [82, 11, 104, 106, 108, 50, 49], ⟨468, true, (59937/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [82, 94, 104, 8, 55, 52, 87], ⟨247, false, (73547/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [83, 95, 105, 9, 30, 112], ⟨279, true, (71847/500000)⟩⟩]
def state30 : List Endpoint := [⟨279, true, (71847/500000)⟩, ⟨247, false, (73547/125000)⟩, ⟨468, true, (59937/500000)⟩, ⟨356, true, (6983/50000)⟩, ⟨27, true, (102143/500000)⟩, ⟨456, false, (402289/1000000)⟩, ⟨689, false, (17711/31250)⟩, ⟨26, true, (126993/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨279, true, (71847/500000)⟩, ⟨247, false, (73547/125000)⟩, ⟨468, true, (59937/500000)⟩, ⟨356, true, (6983/50000)⟩, ⟨27, true, (102143/500000)⟩, ⟨456, false, (402289/1000000)⟩, ⟨689, false, (17711/31250)⟩, ⟨26, true, (126993/1000000)⟩, ⟨457, true, (61441/500000)⟩, ⟨456, true, (199877/1000000)⟩, ⟨378, true, (50297/250000)⟩, ⟨368, true, (3843/31250)⟩, ⟨16, true, (1592/15625)⟩, ⟨179, true, (62571/500000)⟩, ⟨169, true, (105423/500000)⟩, ⟨167, true, (164183/1000000)⟩, ⟨146, true, (215323/1000000)⟩, ⟨467, true, (154179/1000000)⟩, ⟨357, true, (17179/125000)⟩, ⟨135, false, (866599/1000000)⟩, ⟨145, false, (565851/1000000)⟩, ⟨134, false, (138503/200000)⟩, ⟨13, true, (11041/100000)⟩, ⟨349, true, (425739/1000000)⟩, ⟨128, true, (171411/500000)⟩, ⟨239, true, (325267/1000000)⟩, ⟨34, true, (174929/500000)⟩, ⟨168, true, (115201/1000000)⟩, ⟨178, true, (89591/500000)⟩, ⟨578, true, (64697/500000)⟩, ⟨47, true, (119093/1000000)⟩, ⟨346, true, (32341/250000)⟩, ⟨69, true, (192993/1000000)⟩, ⟨479, true, (99693/1000000)⟩, ⟨126, true, (124409/1000000)⟩, ⟨18, true, (136757/1000000)⟩, ⟨345, true, (133401/1000000)⟩, ⟨248, true, (76091/500000)⟩, ⟨48, true, (25457/125000)⟩, ⟨689, true, (332629/1000000)⟩, ⟨56, true, (325347/1000000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 27, 30, 31, 33, 35, 36, 37, 38, 39, 40, 43, 46, 48, 50, 54, 55, 58, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [20, 63, 64, 8, 38, 84, 35], ⟨78, true, (3113/15625)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [46, 14, 34, 65, 3, 28, 40], ⟨678, true, (30283/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [46, 30, 31, 65, 42, 14, 84], ⟨67, true, (7203/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [9, 60, 61, 1, 15, 38, 86], ⟨17, true, (50819/500000)⟩⟩, ⟨.polynomial 49, [8, 89, 80], ⟨25, true, (195143/500000)⟩⟩, ⟨.polynomial 53, [35, 90, 13], ⟨45, true, (13399/40000)⟩⟩, ⟨.polynomial 54, [91, 3, 67], ⟨56, true, (16503/50000)⟩⟩, ⟨.polynomial 55, [88, 84, 10], ⟨235, true, (16283/50000)⟩⟩]
def state31 : List Endpoint := [⟨235, true, (16283/50000)⟩, ⟨56, true, (16503/50000)⟩, ⟨45, true, (13399/40000)⟩, ⟨25, true, (195143/500000)⟩, ⟨17, true, (50819/500000)⟩, ⟨67, true, (7203/50000)⟩, ⟨678, true, (30283/200000)⟩, ⟨78, true, (3113/15625)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 57, [87, 85, 17], ⟨245, true, (385877/1000000)⟩⟩, ⟨.polynomial 102, [88, 43, 25], ⟨124, true, (108183/250000)⟩⟩, ⟨.polynomial 58, [89, 85, 27], ⟨247, true, (340179/1000000)⟩⟩, ⟨.polynomial 93, [42, 81, 27], ⟨134, true, (437687/1000000)⟩⟩, ⟨.polynomial 60, [30, 79, 71], ⟨359, true, (40429/125000)⟩⟩, ⟨.polynomial 61, [83, 82, 28], ⟨137, true, (350183/1000000)⟩⟩, ⟨.polynomial 62, [84, 25, 41], ⟨138, true, (331177/1000000)⟩⟩, ⟨.polynomial 63, [85, 83, 29], ⟨139, true, (198423/500000)⟩⟩]
def state32 : List Endpoint := [⟨139, true, (198423/500000)⟩, ⟨138, true, (331177/1000000)⟩, ⟨137, true, (350183/1000000)⟩, ⟨359, true, (40429/125000)⟩, ⟨134, true, (437687/1000000)⟩, ⟨247, true, (340179/1000000)⟩, ⟨124, true, (108183/250000)⟩, ⟨245, true, (385877/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 64, [26, 83, 73], ⟨389, true, (96797/250000)⟩⟩, ⟨.polynomial 65, [25, 81, 80], ⟨145, true, (154441/500000)⟩⟩, ⟨.polynomial 66, [82, 51, 31], ⟨149, true, (63567/200000)⟩⟩, ⟨.polynomial 94, [36, 52, 77], ⟨469, true, (43359/125000)⟩⟩, ⟨.polynomial 67, [83, 81, 35], ⟨156, true, (350183/1000000)⟩⟩, ⟨.polynomial 95, [49, 34, 78], ⟨189, true, (99331/250000)⟩⟩, ⟨.polynomial 68, [20, 80, 79], ⟨689, true, (67483/200000)⟩⟩, ⟨.polynomial 70, [103, 101, 48, 60, 71], ⟨234, true, (130453/1000000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (130453/1000000)⟩, ⟨689, true, (67483/200000)⟩, ⟨189, true, (99331/250000)⟩, ⟨156, true, (350183/1000000)⟩, ⟨469, true, (43359/125000)⟩, ⟨149, true, (63567/200000)⟩, ⟨145, true, (154441/500000)⟩, ⟨389, true, (96797/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 71, [60, 9, 96, 95, 45], ⟨358, true, (78497/500000)⟩⟩, ⟨.polynomial 72, [51, 91, 19, 97, 67], ⟨48, true, (41627/200000)⟩⟩, ⟨.polynomial 73, [2, 92, 17, 98, 68], ⟨248, true, (156923/1000000)⟩⟩, ⟨.polynomial 6, [15, 93, 99, 9, 69], ⟨148, true, (113449/500000)⟩⟩, ⟨.polynomial 74, [100, 93, 51, 94, 70], ⟨489, true, (31531/200000)⟩⟩, ⟨.polynomial 76, [100, 95, 4, 11, 73], ⟨345, true, (134907/1000000)⟩⟩, ⟨.polynomial 77, [5, 95, 17, 96, 72], ⟨589, true, (146011/1000000)⟩⟩, ⟨.polynomial 8, [119, 12, 114, 21, 80], ⟨14, true, (7153/50000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (7153/50000)⟩, ⟨589, true, (146011/1000000)⟩, ⟨345, true, (134907/1000000)⟩, ⟨489, true, (31531/200000)⟩, ⟨148, true, (113449/500000)⟩, ⟨248, true, (156923/1000000)⟩, ⟨48, true, (41627/200000)⟩, ⟨358, true, (78497/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 9, [120, 10, 115, 56, 81], ⟨18, true, (70537/500000)⟩⟩, ⟨.polynomial 10, [55, 95, 116, 104, 80], ⟨15, true, (110419/1000000)⟩⟩, ⟨.polynomial 96, [113, 13, 111, 50, 39], ⟨126, true, (32683/250000)⟩⟩, ⟨.polynomial 97, [114, 95, 112, 15, 40], ⟨269, true, (144687/1000000)⟩⟩, ⟨.polynomial 103, [40, 100, 32, 25, 86], ⟨47, true, (60529/500000)⟩⟩, ⟨.polynomial 78, [115, 94, 37, 8, 85], ⟨479, true, (3117/31250)⟩⟩, ⟨.polynomial 98, [11, 70, 9, 45, 116, 120, 86], ⟨46, true, (1051/8000)⟩⟩, ⟨.polynomial 80, [16, 30, 8, 118, 99, 12, 90], ⟨568, true, (26819/125000)⟩⟩]
def state35 : List Endpoint := [⟨568, true, (26819/125000)⟩, ⟨46, true, (1051/8000)⟩, ⟨479, true, (3117/31250)⟩, ⟨47, true, (60529/500000)⟩, ⟨269, true, (144687/1000000)⟩, ⟨126, true, (32683/250000)⟩, ⟨15, true, (110419/1000000)⟩, ⟨18, true, (70537/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨568, true, (26819/125000)⟩, ⟨46, true, (1051/8000)⟩, ⟨479, true, (3117/31250)⟩, ⟨47, true, (60529/500000)⟩, ⟨269, true, (144687/1000000)⟩, ⟨126, true, (32683/250000)⟩, ⟨15, true, (110419/1000000)⟩, ⟨18, true, (70537/500000)⟩, ⟨14, true, (7153/50000)⟩, ⟨345, true, (134907/1000000)⟩, ⟨489, true, (31531/200000)⟩, ⟨148, true, (113449/500000)⟩, ⟨248, true, (156923/1000000)⟩, ⟨48, true, (41627/200000)⟩, ⟨358, true, (78497/500000)⟩, ⟨234, true, (130453/1000000)⟩, ⟨689, true, (67483/200000)⟩, ⟨156, true, (350183/1000000)⟩, ⟨145, true, (154441/500000)⟩, ⟨389, true, (96797/250000)⟩, ⟨139, true, (198423/500000)⟩, ⟨137, true, (350183/1000000)⟩, ⟨359, true, (40429/125000)⟩, ⟨247, true, (340179/1000000)⟩, ⟨245, true, (385877/1000000)⟩, ⟨235, true, (16283/50000)⟩, ⟨56, true, (16503/50000)⟩, ⟨25, true, (195143/500000)⟩, ⟨17, true, (50819/500000)⟩, ⟨678, true, (30283/200000)⟩, ⟨78, true, (3113/15625)⟩, ⟨279, true, (71847/500000)⟩, ⟨247, false, (73547/125000)⟩, ⟨356, true, (6983/50000)⟩, ⟨27, true, (102143/500000)⟩, ⟨26, true, (126993/1000000)⟩, ⟨457, true, (61441/500000)⟩, ⟨368, true, (3843/31250)⟩, ⟨179, true, (62571/500000)⟩, ⟨146, true, (215323/1000000)⟩, ⟨467, true, (154179/1000000)⟩, ⟨357, true, (17179/125000)⟩, ⟨135, false, (866599/1000000)⟩, ⟨13, true, (11041/100000)⟩, ⟨59, true, (116181/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 23, 24, 26, 27, 29, 31, 32, 33, 35, 36, 38, 39, 40, 41, 43, 44, 47, 48, 51, 53, 56, 57, 58, 59, 62, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 82, [69, 84, 14, 82, 75, 80, 45], ⟨268, true, (104243/1000000)⟩⟩, ⟨.polynomial 83, [27, 21, 64, 44, 45, 74, 43], ⟨69, true, (4979/25000)⟩⟩, ⟨.polynomial 84, [14, 73, 12, 86, 83, 39, 53], ⟨346, true, (32773/250000)⟩⟩, ⟨.polynomial 85, [15, 65, 13, 82, 80, 39, 57], ⟨578, true, (65509/500000)⟩⟩, ⟨.polynomial 86, [73, 25, 18, 71, 79, 70, 49], ⟨178, true, (91203/500000)⟩⟩, ⟨.polynomial 28, [79, 90, 11, 42, 48, 5, 62], ⟨168, true, (5823/50000)⟩⟩, ⟨.polynomial 99, [41, 7, 88], ⟨24, true, (43921/125000)⟩⟩, ⟨.polynomial 88, [96, 8, 4], ⟨34, true, (355467/1000000)⟩⟩]
def state36 : List Endpoint := [⟨34, true, (355467/1000000)⟩, ⟨24, true, (43921/125000)⟩, ⟨168, true, (5823/50000)⟩, ⟨178, true, (91203/500000)⟩, ⟨578, true, (65509/500000)⟩, ⟨346, true, (32773/250000)⟩, ⟨69, true, (4979/25000)⟩, ⟨268, true, (104243/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [92, 12, 79], ⟨239, true, (330687/1000000)⟩⟩, ⟨.polynomial 89, [14, 8, 3], ⟨128, true, (70287/200000)⟩⟩, ⟨.polynomial 36, [88, 9, 39], ⟨278, true, (174329/500000)⟩⟩, ⟨.polynomial 100, [8, 84, 50], ⟨134, true, (87883/200000)⟩⟩, ⟨.polynomial 90, [88, 82, 14], ⟨349, true, (42579/100000)⟩⟩, ⟨.polynomial 101, [53, 15, 74], ⟨469, true, (346923/1000000)⟩⟩, ⟨.polynomial 41, [9, 52, 74], ⟨189, true, (100137/250000)⟩⟩, ⟨.polynomial 44, [21], ⟨13, true, (110419/1000000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (110419/1000000)⟩, ⟨189, true, (100137/250000)⟩, ⟨469, true, (346923/1000000)⟩, ⟨349, true, (42579/100000)⟩, ⟨134, true, (87883/200000)⟩, ⟨278, true, (174329/500000)⟩, ⟨128, true, (70287/200000)⟩, ⟨239, true, (330687/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 45, [34], ⟨134, false, (345559/500000)⟩⟩, ⟨.polynomial 45, [5], ⟨145, false, (112117/200000)⟩⟩, ⟨.polynomial 46, [27], ⟨135, false, (865093/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [78, 98, 107, 53, 32, 31, 88], ⟨478, true, (117133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 19, 105, 55, 23, 43, 0], ⟨467, true, (77929/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [77, 58, 106, 110, 29, 9, 32], ⟨146, true, (6811/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [78, 59, 107, 111, 50, 43, 17], ⟨167, true, (166507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [79, 60, 108, 112, 109, 43, 8], ⟨169, true, (42687/200000)⟩⟩]
def state38 : List Endpoint := [⟨169, true, (42687/200000)⟩, ⟨167, true, (166507/1000000)⟩, ⟨146, true, (6811/31250)⟩, ⟨467, true, (77929/500000)⟩, ⟨478, true, (117133/1000000)⟩, ⟨135, false, (865093/1000000)⟩, ⟨145, false, (112117/200000)⟩, ⟨134, false, (345559/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [79, 20, 54, 112, 110, 89, 9], ⟨179, true, (125659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [57, 4, 103, 107, 116, 33, 53], ⟨16, true, (102277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [80, 12, 30, 108, 109, 101, 45], ⟨368, true, (15537/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [81, 29, 58, 50, 110, 102, 46], ⟨378, true, (103739/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [79, 44, 32, 27, 52, 97, 96], ⟨456, true, (103021/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [80, 89, 60, 18, 53, 98, 97], ⟨457, true, (124157/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 8, 103, 27, 122, 23, 121], ⟨26, true, (127767/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [14, 9, 104, 28, 80, 41, 77], ⟨689, false, (566373/1000000)⟩⟩]
def state39 : List Endpoint := [⟨689, false, (566373/1000000)⟩, ⟨26, true, (127767/1000000)⟩, ⟨457, true, (124157/1000000)⟩, ⟨456, true, (103021/500000)⟩, ⟨378, true, (103739/500000)⟩, ⟨368, true, (15537/125000)⟩, ⟨16, true, (102277/1000000)⟩, ⟨179, true, (125659/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨689, false, (566373/1000000)⟩, ⟨26, true, (127767/1000000)⟩, ⟨457, true, (124157/1000000)⟩, ⟨456, true, (103021/500000)⟩, ⟨378, true, (103739/500000)⟩, ⟨368, true, (15537/125000)⟩, ⟨16, true, (102277/1000000)⟩, ⟨179, true, (125659/1000000)⟩, ⟨169, true, (42687/200000)⟩, ⟨167, true, (166507/1000000)⟩, ⟨146, true, (6811/31250)⟩, ⟨467, true, (77929/500000)⟩, ⟨135, false, (865093/1000000)⟩, ⟨145, false, (112117/200000)⟩, ⟨134, false, (345559/500000)⟩, ⟨13, true, (110419/1000000)⟩, ⟨349, true, (42579/100000)⟩, ⟨128, true, (70287/200000)⟩, ⟨239, true, (330687/1000000)⟩, ⟨34, true, (355467/1000000)⟩, ⟨168, true, (5823/50000)⟩, ⟨178, true, (91203/500000)⟩, ⟨578, true, (65509/500000)⟩, ⟨346, true, (32773/250000)⟩, ⟨69, true, (4979/25000)⟩, ⟨479, true, (3117/31250)⟩, ⟨47, true, (60529/500000)⟩, ⟨126, true, (32683/250000)⟩, ⟨18, true, (70537/500000)⟩, ⟨345, true, (134907/1000000)⟩, ⟨489, true, (31531/200000)⟩, ⟨148, true, (113449/500000)⟩, ⟨248, true, (156923/1000000)⟩, ⟨48, true, (41627/200000)⟩, ⟨234, true, (130453/1000000)⟩, ⟨689, true, (67483/200000)⟩, ⟨156, true, (350183/1000000)⟩, ⟨137, true, (350183/1000000)⟩, ⟨359, true, (40429/125000)⟩, ⟨235, true, (16283/50000)⟩, ⟨56, true, (16503/50000)⟩, ⟨25, true, (195143/500000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 19, 22, 23, 24, 26, 27, 28, 29, 30, 34, 35, 37, 39, 41, 42, 43, 44, 45, 47, 48, 49, 53, 54, 57, 58, 59, 65, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 36, 72, 42, 44, 13], ⟨456, false, (397267/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 66, 38, 44, 92, 42, 91], ⟨27, true, (213339/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [51, 10, 72, 74, 76, 33, 32], ⟨468, true, (60127/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [51, 62, 72, 7, 37, 35, 56], ⟨247, false, (293599/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [52, 63, 73, 8, 22, 80], ⟨279, true, (72229/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 70, 71, 7, 38, 91, 33], ⟨78, true, (101723/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 13, 31, 72, 3, 26, 41], ⟨678, true, (153057/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [53, 28, 29, 72, 47, 13, 91], ⟨67, true, (146059/1000000)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (146059/1000000)⟩, ⟨678, true, (153057/1000000)⟩, ⟨78, true, (101723/500000)⟩, ⟨279, true, (72229/500000)⟩, ⟨247, false, (293599/500000)⟩, ⟨468, true, (60127/500000)⟩, ⟨27, true, (213339/1000000)⟩, ⟨456, false, (397267/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [8, 67, 68, 1, 14, 36, 93], ⟨17, true, (102417/1000000)⟩⟩, ⟨.polynomial 49, [7, 96, 87], ⟨25, true, (399339/1000000)⟩⟩, ⟨.polynomial 53, [36, 97, 12], ⟨45, true, (67643/200000)⟩⟩, ⟨.polynomial 54, [98, 3, 74], ⟨56, true, (332059/1000000)⟩⟩, ⟨.polynomial 57, [93, 91, 15], ⟨245, true, (196021/500000)⟩⟩, ⟨.polynomial 102, [94, 40, 23], ⟨124, true, (110421/250000)⟩⟩, ⟨.polynomial 58, [95, 91, 25], ⟨247, true, (170929/500000)⟩⟩, ⟨.polynomial 93, [38, 87, 25], ⟨134, true, (110511/250000)⟩⟩]
def state41 : List Endpoint := [⟨134, true, (110511/250000)⟩, ⟨247, true, (170929/500000)⟩, ⟨124, true, (110421/250000)⟩, ⟨245, true, (196021/500000)⟩, ⟨56, true, (332059/1000000)⟩, ⟨45, true, (67643/200000)⟩, ⟨25, true, (399339/1000000)⟩, ⟨17, true, (102417/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 61, [88, 87, 25], ⟨137, true, (352507/1000000)⟩⟩, ⟨.polynomial 62, [89, 22, 37], ⟨138, true, (83439/250000)⟩⟩, ⟨.polynomial 63, [90, 88, 26], ⟨139, true, (79887/200000)⟩⟩, ⟨.polynomial 64, [23, 88, 78], ⟨389, true, (196739/500000)⟩⟩, ⟨.polynomial 65, [22, 86, 85], ⟨145, true, (310157/1000000)⟩⟩, ⟨.polynomial 66, [87, 46, 28], ⟨149, true, (318403/1000000)⟩⟩, ⟨.polynomial 94, [33, 47, 82], ⟨469, true, (174301/500000)⟩⟩, ⟨.polynomial 67, [88, 86, 32], ⟨156, true, (352507/1000000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (352507/1000000)⟩, ⟨469, true, (174301/500000)⟩, ⟨149, true, (318403/1000000)⟩, ⟨145, true, (310157/1000000)⟩, ⟨389, true, (196739/500000)⟩, ⟨139, true, (79887/200000)⟩, ⟨138, true, (83439/250000)⟩, ⟨137, true, (352507/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 95, [45, 31, 83], ⟨189, true, (80213/200000)⟩⟩, ⟨.polynomial 68, [18, 85, 84], ⟨689, true, (339057/1000000)⟩⟩, ⟨.polynomial 70, [108, 106, 44, 58, 76], ⟨234, true, (13319/100000)⟩⟩, ⟨.polynomial 71, [56, 9, 101, 100, 41], ⟨358, true, (158537/1000000)⟩⟩, ⟨.polynomial 72, [47, 96, 17, 102, 72], ⟨48, true, (26353/125000)⟩⟩, ⟨.polynomial 73, [2, 97, 16, 103, 73], ⟨248, true, (159629/1000000)⟩⟩, ⟨.polynomial 6, [14, 98, 104, 9, 74], ⟨148, true, (22861/100000)⟩⟩, ⟨.polynomial 74, [105, 98, 47, 99, 75], ⟨489, true, (157671/1000000)⟩⟩]
def state43 : List Endpoint := [⟨489, true, (157671/1000000)⟩, ⟨148, true, (22861/100000)⟩, ⟨248, true, (159629/1000000)⟩, ⟨48, true, (26353/125000)⟩, ⟨358, true, (158537/1000000)⟩, ⟨234, true, (13319/100000)⟩, ⟨689, true, (339057/1000000)⟩, ⟨189, true, (80213/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨489, true, (157671/1000000)⟩, ⟨148, true, (22861/100000)⟩, ⟨248, true, (159629/1000000)⟩, ⟨48, true, (26353/125000)⟩, ⟨358, true, (158537/1000000)⟩, ⟨234, true, (13319/100000)⟩, ⟨689, true, (339057/1000000)⟩, ⟨189, true, (80213/200000)⟩, ⟨156, true, (352507/1000000)⟩, ⟨469, true, (174301/500000)⟩, ⟨149, true, (318403/1000000)⟩, ⟨145, true, (310157/1000000)⟩, ⟨389, true, (196739/500000)⟩, ⟨139, true, (79887/200000)⟩, ⟨137, true, (352507/1000000)⟩, ⟨247, true, (170929/500000)⟩, ⟨124, true, (110421/250000)⟩, ⟨245, true, (196021/500000)⟩, ⟨56, true, (332059/1000000)⟩, ⟨25, true, (399339/1000000)⟩, ⟨17, true, (102417/1000000)⟩, ⟨678, true, (153057/1000000)⟩, ⟨78, true, (101723/500000)⟩, ⟨279, true, (72229/500000)⟩, ⟨247, false, (293599/500000)⟩, ⟨27, true, (213339/1000000)⟩, ⟨456, false, (397267/1000000)⟩, ⟨26, true, (127767/1000000)⟩, ⟨457, true, (124157/1000000)⟩, ⟨368, true, (15537/125000)⟩, ⟨16, true, (102277/1000000)⟩, ⟨179, true, (125659/1000000)⟩, ⟨146, true, (6811/31250)⟩, ⟨467, true, (77929/500000)⟩, ⟨135, false, (865093/1000000)⟩, ⟨13, true, (110419/1000000)⟩, ⟨128, true, (70287/200000)⟩, ⟨69, true, (4979/25000)⟩, ⟨359, true, (40429/125000)⟩, ⟨235, true, (16283/50000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 22, 23, 25, 26, 27, 28, 30, 31, 33, 34, 37, 38, 39, 42, 43, 44, 47, 49, 56, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 76, [71, 66, 4, 11, 44], ⟨345, true, (135717/1000000)⟩⟩, ⟨.polynomial 77, [5, 66, 39, 67, 43], ⟨589, true, (1831/12500)⟩⟩, ⟨.polynomial 8, [90, 12, 85, 18, 51], ⟨14, true, (1159/8000)⟩⟩, ⟨.polynomial 9, [91, 10, 86, 39, 52], ⟨18, true, (35857/250000)⟩⟩, ⟨.polynomial 10, [39, 66, 87, 75, 51], ⟨15, true, (110421/1000000)⟩⟩, ⟨.polynomial 96, [84, 13, 82, 37, 31], ⟨126, true, (16693/125000)⟩⟩, ⟨.polynomial 97, [85, 66, 83, 15, 32], ⟨269, true, (146921/1000000)⟩⟩, ⟨.polynomial 103, [32, 71, 27, 22, 57], ⟨47, true, (30987/250000)⟩⟩]
def state44 : List Endpoint := [⟨47, true, (30987/250000)⟩, ⟨269, true, (146921/1000000)⟩, ⟨126, true, (16693/125000)⟩, ⟨15, true, (110421/1000000)⟩, ⟨18, true, (35857/250000)⟩, ⟨14, true, (1159/8000)⟩, ⟨589, true, (1831/12500)⟩, ⟨345, true, (135717/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 78, [86, 65, 31, 8, 56], ⟨479, true, (24971/250000)⟩⟩, ⟨.polynomial 98, [11, 46, 9, 36, 87, 91, 57], ⟨46, true, (3331/25000)⟩⟩, ⟨.polynomial 104, [72, 96, 23, 28, 48, 40, 44], ⟨69, true, (40311/200000)⟩⟩, ⟨.polynomial 80, [17, 28, 9, 90, 71, 13, 62], ⟨568, true, (218581/1000000)⟩⟩, ⟨.polynomial 82, [78, 93, 16, 91, 84, 89, 54], ⟨268, true, (13089/125000)⟩⟩, ⟨.polynomial 84, [15, 81, 13, 94, 91, 42, 61], ⟨346, true, (13243/100000)⟩⟩, ⟨.polynomial 85, [16, 73, 14, 90, 88, 42, 65], ⟨578, true, (827/6250)⟩⟩, ⟨.polynomial 86, [81, 29, 19, 79, 87, 78, 57], ⟨178, true, (91791/500000)⟩⟩]
def state45 : List Endpoint := [⟨178, true, (91791/500000)⟩, ⟨578, true, (827/6250)⟩, ⟨346, true, (13243/100000)⟩, ⟨268, true, (13089/125000)⟩, ⟨568, true, (218581/1000000)⟩, ⟨69, true, (40311/200000)⟩, ⟨46, true, (3331/25000)⟩, ⟨479, true, (24971/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 28, [87, 98, 11, 45, 51, 4, 70], ⟨168, true, (58569/500000)⟩⟩, ⟨.polynomial 99, [44, 7, 96], ⟨24, true, (354007/1000000)⟩⟩, ⟨.polynomial 88, [104, 8, 4], ⟨34, true, (35867/100000)⟩⟩, ⟨.polynomial 32, [100, 12, 87], ⟨239, true, (332921/1000000)⟩⟩, ⟨.polynomial 89, [14, 7, 3], ⟨128, true, (177697/500000)⟩⟩, ⟨.polynomial 36, [96, 8, 42], ⟨278, true, (350769/1000000)⟩⟩, ⟨.polynomial 100, [8, 92, 54], ⟨134, true, (221691/500000)⟩⟩, ⟨.polynomial 90, [96, 90, 14], ⟨349, true, (42593/100000)⟩⟩]
def state46 : List Endpoint := [⟨349, true, (42593/100000)⟩, ⟨134, true, (221691/500000)⟩, ⟨278, true, (350769/1000000)⟩, ⟨128, true, (177697/500000)⟩, ⟨239, true, (332921/1000000)⟩, ⟨34, true, (35867/100000)⟩, ⟨24, true, (354007/1000000)⟩, ⟨168, true, (58569/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 101, [57, 15, 82], ⟨469, true, (174371/500000)⟩⟩, ⟨.polynomial 41, [9, 56, 82], ⟨189, true, (402241/1000000)⟩⟩, ⟨.polynomial 44, [21], ⟨13, true, (110421/1000000)⟩⟩, ⟨.polynomial 45, [38], ⟨134, false, (689843/1000000)⟩⟩, ⟨.polynomial 45, [5], ⟨145, false, (278309/500000)⟩⟩, ⟨.polynomial 46, [28], ⟨135, false, (864283/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [86, 106, 115, 55, 33, 32, 96], ⟨478, true, (117861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 18, 113, 58, 23, 46, 0], ⟨467, true, (78583/500000)⟩⟩]
def state47 : List Endpoint := [⟨467, true, (78583/500000)⟩, ⟨478, true, (117861/1000000)⟩, ⟨135, false, (864283/1000000)⟩, ⟨145, false, (278309/500000)⟩, ⟨134, false, (689843/1000000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨189, true, (402241/1000000)⟩, ⟨469, true, (174371/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [85, 61, 114, 118, 29, 9, 33], ⟨146, true, (220171/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [86, 62, 115, 119, 53, 47, 17], ⟨167, true, (167669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [87, 63, 116, 120, 117, 47, 8], ⟨169, true, (214279/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [87, 20, 57, 120, 118, 97, 9], ⟨179, true, (125839/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [60, 4, 111, 115, 124, 33, 56], ⟨16, true, (102707/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [88, 12, 30, 116, 117, 109, 49], ⟨368, true, (24993/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [89, 29, 61, 53, 118, 110, 50], ⟨378, true, (210503/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [87, 45, 32, 26, 56, 105, 104], ⟨456, true, (208983/1000000)⟩⟩]
def state48 : List Endpoint := [⟨456, true, (208983/1000000)⟩, ⟨378, true, (210503/1000000)⟩, ⟨368, true, (24993/200000)⟩, ⟨16, true, (102707/1000000)⟩, ⟨179, true, (125839/1000000)⟩, ⟨169, true, (214279/1000000)⟩, ⟨167, true, (167669/1000000)⟩, ⟨146, true, (220171/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨456, true, (208983/1000000)⟩, ⟨378, true, (210503/1000000)⟩, ⟨368, true, (24993/200000)⟩, ⟨16, true, (102707/1000000)⟩, ⟨179, true, (125839/1000000)⟩, ⟨169, true, (214279/1000000)⟩, ⟨167, true, (167669/1000000)⟩, ⟨146, true, (220171/1000000)⟩, ⟨467, true, (78583/500000)⟩, ⟨135, false, (864283/1000000)⟩, ⟨145, false, (278309/500000)⟩, ⟨134, false, (689843/1000000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨349, true, (42593/100000)⟩, ⟨278, true, (350769/1000000)⟩, ⟨128, true, (177697/500000)⟩, ⟨239, true, (332921/1000000)⟩, ⟨34, true, (35867/100000)⟩, ⟨24, true, (354007/1000000)⟩, ⟨168, true, (58569/500000)⟩, ⟨178, true, (91791/500000)⟩, ⟨578, true, (827/6250)⟩, ⟨346, true, (13243/100000)⟩, ⟨69, true, (40311/200000)⟩, ⟨479, true, (24971/250000)⟩, ⟨47, true, (30987/250000)⟩, ⟨126, true, (16693/125000)⟩, ⟨15, true, (110421/1000000)⟩, ⟨18, true, (35857/250000)⟩, ⟨345, true, (135717/1000000)⟩, ⟨489, true, (157671/1000000)⟩, ⟨148, true, (22861/100000)⟩, ⟨248, true, (159629/1000000)⟩, ⟨48, true, (26353/125000)⟩, ⟨234, true, (13319/100000)⟩, ⟨689, true, (339057/1000000)⟩, ⟨156, true, (352507/1000000)⟩, ⟨137, true, (352507/1000000)⟩, ⟨245, true, (196021/500000)⟩, ⟨56, true, (332059/1000000)⟩, ⟨25, true, (399339/1000000)⟩, ⟨279, true, (72229/500000)⟩, ⟨359, true, (40429/125000)⟩, ⟨235, true, (16283/50000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 31, 32, 34, 35, 36, 39, 40, 41, 42, 43, 45, 46, 48, 54, 57, 58, 59, 63, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [52, 61, 41, 14, 38, 70, 69], ⟨457, true, (124813/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 8, 75, 23, 94, 19, 93], ⟨26, true, (128187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [13, 9, 76, 24, 52, 32, 49], ⟨689, false, (113209/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 39, 77, 47, 49, 13], ⟨456, false, (394507/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 71, 41, 49, 97, 44, 96], ⟨27, true, (217943/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [56, 10, 77, 79, 81, 36, 35], ⟨468, true, (30123/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [56, 67, 77, 7, 40, 38, 61], ⟨247, false, (586431/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [57, 68, 78, 8, 23, 85], ⟨279, true, (144773/1000000)⟩⟩]
def state49 : List Endpoint := [⟨279, true, (144773/1000000)⟩, ⟨247, false, (586431/1000000)⟩, ⟨468, true, (30123/250000)⟩, ⟨27, true, (217943/1000000)⟩, ⟨456, false, (394507/1000000)⟩, ⟨689, false, (113209/200000)⟩, ⟨26, true, (128187/1000000)⟩, ⟨457, true, (124813/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 75, 76, 7, 41, 96, 36], ⟨78, true, (51477/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 13, 33, 77, 3, 28, 44], ⟨678, true, (38449/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [58, 30, 31, 77, 49, 13, 96], ⟨67, true, (4591/31250)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [8, 72, 73, 1, 14, 39, 98], ⟨17, true, (643/6250)⟩⟩, ⟨.polynomial 49, [7, 101, 92], ⟨25, true, (403943/1000000)⟩⟩, ⟨.polynomial 53, [38, 102, 12], ⟨45, true, (341761/1000000)⟩⟩, ⟨.polynomial 54, [103, 3, 79], ⟨56, true, (20807/62500)⟩⟩, ⟨.polynomial 57, [98, 96, 15], ⟨245, true, (394983/1000000)⟩⟩]
def state50 : List Endpoint := [⟨245, true, (394983/1000000)⟩, ⟨56, true, (20807/62500)⟩, ⟨45, true, (341761/1000000)⟩, ⟨25, true, (403943/1000000)⟩, ⟨17, true, (643/6250)⟩, ⟨67, true, (4591/31250)⟩, ⟨678, true, (38449/250000)⟩, ⟨78, true, (51477/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 102, [99, 42, 23], ⟨124, true, (89343/200000)⟩⟩, ⟨.polynomial 58, [100, 96, 25], ⟨247, true, (171583/500000)⟩⟩, ⟨.polynomial 93, [40, 92, 25], ⟨134, true, (445601/1000000)⟩⟩, ⟨.polynomial 61, [93, 92, 25], ⟨137, true, (353669/1000000)⟩⟩, ⟨.polynomial 62, [94, 22, 39], ⟨138, true, (335103/1000000)⟩⟩, ⟨.polynomial 63, [95, 93, 26], ⟨139, true, (400279/1000000)⟩⟩, ⟨.polynomial 64, [23, 93, 83], ⟨389, true, (396503/1000000)⟩⟩, ⟨.polynomial 65, [22, 91, 90], ⟨145, true, (310813/1000000)⟩⟩]
def state51 : List Endpoint := [⟨145, true, (310813/1000000)⟩, ⟨389, true, (396503/1000000)⟩, ⟨139, true, (400279/1000000)⟩, ⟨138, true, (335103/1000000)⟩, ⟨137, true, (353669/1000000)⟩, ⟨134, true, (445601/1000000)⟩, ⟨247, true, (171583/500000)⟩, ⟨124, true, (89343/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 66, [92, 48, 28], ⟨149, true, (318723/1000000)⟩⟩, ⟨.polynomial 94, [33, 49, 87], ⟨469, true, (7001/20000)⟩⟩, ⟨.polynomial 67, [93, 91, 32], ⟨156, true, (353669/1000000)⟩⟩, ⟨.polynomial 95, [47, 31, 88], ⟨189, true, (402421/1000000)⟩⟩, ⟨.polynomial 68, [18, 90, 89], ⟨689, true, (84949/250000)⟩⟩, ⟨.polynomial 70, [113, 111, 45, 61, 81], ⟨234, true, (134621/1000000)⟩⟩, ⟨.polynomial 71, [59, 9, 106, 105, 41], ⟨358, true, (159487/1000000)⟩⟩, ⟨.polynomial 72, [48, 101, 17, 107, 77], ⟨48, true, (53219/250000)⟩⟩]
def state52 : List Endpoint := [⟨48, true, (53219/250000)⟩, ⟨358, true, (159487/1000000)⟩, ⟨234, true, (134621/1000000)⟩, ⟨689, true, (84949/250000)⟩, ⟨189, true, (402421/1000000)⟩, ⟨156, true, (353669/1000000)⟩, ⟨469, true, (7001/20000)⟩, ⟨149, true, (318723/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨48, true, (53219/250000)⟩, ⟨358, true, (159487/1000000)⟩, ⟨234, true, (134621/1000000)⟩, ⟨689, true, (84949/250000)⟩, ⟨189, true, (402421/1000000)⟩, ⟨156, true, (353669/1000000)⟩, ⟨469, true, (7001/20000)⟩, ⟨149, true, (318723/1000000)⟩, ⟨145, true, (310813/1000000)⟩, ⟨389, true, (396503/1000000)⟩, ⟨139, true, (400279/1000000)⟩, ⟨137, true, (353669/1000000)⟩, ⟨134, true, (445601/1000000)⟩, ⟨247, true, (171583/500000)⟩, ⟨124, true, (89343/200000)⟩, ⟨245, true, (394983/1000000)⟩, ⟨56, true, (20807/62500)⟩, ⟨25, true, (403943/1000000)⟩, ⟨17, true, (643/6250)⟩, ⟨678, true, (38449/250000)⟩, ⟨78, true, (51477/250000)⟩, ⟨279, true, (144773/1000000)⟩, ⟨247, false, (586431/1000000)⟩, ⟨27, true, (217943/1000000)⟩, ⟨456, false, (394507/1000000)⟩, ⟨26, true, (128187/1000000)⟩, ⟨457, true, (124813/1000000)⟩, ⟨368, true, (24993/200000)⟩, ⟨16, true, (102707/1000000)⟩, ⟨179, true, (125839/1000000)⟩, ⟨146, true, (220171/1000000)⟩, ⟨467, true, (78583/500000)⟩, ⟨135, false, (864283/1000000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨349, true, (42593/100000)⟩, ⟨128, true, (177697/500000)⟩, ⟨69, true, (40311/200000)⟩, ⟨15, true, (110421/1000000)⟩, ⟨359, true, (40429/125000)⟩, ⟨235, true, (16283/50000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 27, 28, 30, 31, 34, 35, 36, 39, 40, 41, 44, 45, 47, 55, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 73, [2, 66, 15, 72, 42], ⟨248, true, (80479/500000)⟩⟩, ⟨.polynomial 6, [13, 67, 73, 9, 43], ⟨148, true, (22989/100000)⟩⟩, ⟨.polynomial 74, [74, 67, 36, 68, 44], ⟨489, true, (78857/500000)⟩⟩, ⟨.polynomial 76, [74, 69, 4, 11, 47], ⟨345, true, (136193/1000000)⟩⟩, ⟨.polynomial 77, [5, 69, 42, 70, 46], ⟨589, true, (146769/1000000)⟩⟩, ⟨.polynomial 8, [93, 12, 88, 19, 54], ⟨14, true, (72947/500000)⟩⟩, ⟨.polynomial 9, [94, 10, 89, 41, 55], ⟨18, true, (72221/500000)⟩⟩, ⟨.polynomial 96, [86, 12, 84, 37, 31], ⟨126, true, (5411/40000)⟩⟩]
def state53 : List Endpoint := [⟨126, true, (5411/40000)⟩, ⟨18, true, (72221/500000)⟩, ⟨14, true, (72947/500000)⟩, ⟨589, true, (146769/1000000)⟩, ⟨345, true, (136193/1000000)⟩, ⟨489, true, (78857/500000)⟩, ⟨148, true, (22989/100000)⟩, ⟨248, true, (80479/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 97, [87, 68, 85, 14, 32], ⟨269, true, (14829/100000)⟩⟩, ⟨.polynomial 103, [32, 73, 27, 22, 59], ⟨47, true, (125577/1000000)⟩⟩, ⟨.polynomial 78, [88, 67, 31, 7, 58], ⟨479, true, (24987/250000)⟩⟩, ⟨.polynomial 98, [10, 47, 8, 36, 89, 93, 59], ⟨46, true, (67033/500000)⟩⟩, ⟨.polynomial 104, [74, 98, 22, 28, 50, 40, 44], ⟨69, true, (1621/8000)⟩⟩, ⟨.polynomial 80, [16, 28, 8, 92, 73, 12, 64], ⟨568, true, (220511/1000000)⟩⟩, ⟨.polynomial 82, [80, 95, 15, 93, 86, 91, 56], ⟨268, true, (21/200)⟩⟩, ⟨.polynomial 84, [14, 83, 12, 96, 93, 42, 63], ⟨346, true, (133107/1000000)⟩⟩]
def state54 : List Endpoint := [⟨346, true, (133107/1000000)⟩, ⟨268, true, (21/200)⟩, ⟨568, true, (220511/1000000)⟩, ⟨69, true, (1621/8000)⟩, ⟨46, true, (67033/500000)⟩, ⟨479, true, (24987/250000)⟩, ⟨47, true, (125577/1000000)⟩, ⟨269, true, (14829/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 85, [15, 75, 13, 92, 90, 42, 67], ⟨578, true, (66493/500000)⟩⟩, ⟨.polynomial 86, [83, 28, 18, 81, 89, 80, 59], ⟨178, true, (184223/1000000)⟩⟩, ⟨.polynomial 28, [89, 100, 55, 45, 51, 4, 72], ⟨168, true, (117467/1000000)⟩⟩, ⟨.polynomial 99, [44, 7, 98], ⟨24, true, (355253/1000000)⟩⟩, ⟨.polynomial 88, [106, 8, 4], ⟨34, true, (360173/1000000)⟩⟩, ⟨.polynomial 32, [102, 12, 89], ⟨239, true, (33429/100000)⟩⟩, ⟨.polynomial 89, [14, 7, 3], ⟨128, true, (178871/500000)⟩⟩, ⟨.polynomial 36, [98, 8, 42], ⟨278, true, (87949/250000)⟩⟩]
def state55 : List Endpoint := [⟨278, true, (87949/250000)⟩, ⟨128, true, (178871/500000)⟩, ⟨239, true, (33429/100000)⟩, ⟨34, true, (360173/1000000)⟩, ⟨24, true, (355253/1000000)⟩, ⟨168, true, (117467/1000000)⟩, ⟨178, true, (184223/1000000)⟩, ⟨578, true, (66493/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 100, [8, 94, 54], ⟨134, true, (223139/500000)⟩⟩, ⟨.polynomial 90, [98, 92, 14], ⟨349, true, (212997/500000)⟩⟩, ⟨.polynomial 101, [57, 15, 84], ⟨469, true, (175057/500000)⟩⟩, ⟨.polynomial 41, [9, 56, 84], ⟨189, true, (201531/500000)⟩⟩, ⟨.polynomial 45, [36], ⟨134, false, (689187/1000000)⟩⟩, ⟨.polynomial 45, [4], ⟨145, false, (276861/500000)⟩⟩, ⟨.polynomial 46, [26], ⟨135, false, (863807/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [87, 107, 116, 54, 31, 30, 97], ⟨478, true, (29579/250000)⟩⟩]
def state56 : List Endpoint := [⟨478, true, (29579/250000)⟩, ⟨135, false, (863807/1000000)⟩, ⟨145, false, (276861/500000)⟩, ⟨134, false, (689187/1000000)⟩, ⟨189, true, (201531/500000)⟩, ⟨469, true, (175057/500000)⟩, ⟨349, true, (212997/500000)⟩, ⟨134, true, (223139/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 17, 114, 57, 22, 45, 0], ⟨467, true, (31599/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [86, 60, 115, 119, 27, 8, 31], ⟨146, true, (221611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [87, 61, 116, 120, 52, 45, 16], ⟨167, true, (33661/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [88, 62, 117, 121, 118, 45, 7], ⟨169, true, (214607/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [88, 19, 56, 121, 119, 98, 8], ⟨179, true, (62963/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [59, 4, 112, 116, 125, 31, 55], ⟨16, true, (20591/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [89, 11, 29, 117, 118, 110, 47], ⟨368, true, (125287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [90, 28, 60, 52, 119, 111, 48], ⟨378, true, (10607/50000)⟩⟩]
def state57 : List Endpoint := [⟨378, true, (10607/50000)⟩, ⟨368, true, (125287/1000000)⟩, ⟨16, true, (20591/200000)⟩, ⟨179, true, (62963/500000)⟩, ⟨169, true, (214607/1000000)⟩, ⟨167, true, (33661/200000)⟩, ⟨146, true, (221611/1000000)⟩, ⟨467, true, (31599/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨378, true, (10607/50000)⟩, ⟨368, true, (125287/1000000)⟩, ⟨16, true, (20591/200000)⟩, ⟨179, true, (62963/500000)⟩, ⟨169, true, (214607/1000000)⟩, ⟨167, true, (33661/200000)⟩, ⟨146, true, (221611/1000000)⟩, ⟨467, true, (31599/200000)⟩, ⟨135, false, (863807/1000000)⟩, ⟨145, false, (276861/500000)⟩, ⟨134, false, (689187/1000000)⟩, ⟨349, true, (212997/500000)⟩, ⟨278, true, (87949/250000)⟩, ⟨128, true, (178871/500000)⟩, ⟨239, true, (33429/100000)⟩, ⟨34, true, (360173/1000000)⟩, ⟨24, true, (355253/1000000)⟩, ⟨168, true, (117467/1000000)⟩, ⟨178, true, (184223/1000000)⟩, ⟨578, true, (66493/500000)⟩, ⟨346, true, (133107/1000000)⟩, ⟨268, true, (21/200)⟩, ⟨69, true, (1621/8000)⟩, ⟨479, true, (24987/250000)⟩, ⟨47, true, (125577/1000000)⟩, ⟨269, true, (14829/100000)⟩, ⟨126, true, (5411/40000)⟩, ⟨18, true, (72221/500000)⟩, ⟨345, true, (136193/1000000)⟩, ⟨489, true, (78857/500000)⟩, ⟨148, true, (22989/100000)⟩, ⟨248, true, (80479/500000)⟩, ⟨48, true, (53219/250000)⟩, ⟨234, true, (134621/1000000)⟩, ⟨689, true, (84949/250000)⟩, ⟨156, true, (353669/1000000)⟩, ⟨137, true, (353669/1000000)⟩, ⟨245, true, (394983/1000000)⟩, ⟨56, true, (20807/62500)⟩, ⟨25, true, (403943/1000000)⟩, ⟨279, true, (144773/1000000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨15, true, (110421/1000000)⟩, ⟨359, true, (40429/125000)⟩, ⟨235, true, (16283/50000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 42, 43, 45, 51, 55, 56, 57, 61, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [53, 34, 25, 21, 37, 71, 70], ⟨456, true, (210379/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [54, 63, 41, 13, 38, 72, 71], ⟨457, true, (1001/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 8, 77, 22, 96, 18, 95], ⟨26, true, (32097/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [13, 9, 78, 23, 54, 32, 51], ⟨689, false, (282929/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 39, 79, 49, 51, 13], ⟨456, false, (196341/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 73, 41, 51, 99, 44, 98], ⟨27, true, (220309/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [58, 10, 79, 81, 83, 36, 35], ⟨468, true, (120673/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [58, 69, 79, 7, 40, 38, 63], ⟨247, false, (293021/500000)⟩⟩]
def state58 : List Endpoint := [⟨247, false, (293021/500000)⟩, ⟨468, true, (120673/1000000)⟩, ⟨27, true, (220309/1000000)⟩, ⟨456, false, (196341/500000)⟩, ⟨689, false, (282929/500000)⟩, ⟨26, true, (32097/250000)⟩, ⟨457, true, (1001/8000)⟩, ⟨456, true, (210379/1000000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [59, 70, 80, 8, 22, 87], ⟨279, true, (72483/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 77, 78, 7, 41, 98, 36], ⟨78, true, (51813/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [60, 13, 33, 79, 3, 27, 44], ⟨678, true, (154159/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [60, 29, 30, 79, 49, 13, 98], ⟨67, true, (147329/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [8, 74, 75, 1, 14, 39, 100], ⟨17, true, (10309/100000)⟩⟩, ⟨.polynomial 49, [7, 103, 94], ⟨25, true, (406309/1000000)⟩⟩, ⟨.polynomial 53, [38, 104, 12], ⟨45, true, (171851/500000)⟩⟩, ⟨.polynomial 54, [105, 3, 81], ⟨56, true, (333329/1000000)⟩⟩]
def state59 : List Endpoint := [⟨56, true, (333329/1000000)⟩, ⟨45, true, (171851/500000)⟩, ⟨25, true, (406309/1000000)⟩, ⟨17, true, (10309/100000)⟩, ⟨67, true, (147329/1000000)⟩, ⟨678, true, (154159/1000000)⟩, ⟨78, true, (51813/250000)⟩, ⟨279, true, (72483/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 57, [100, 98, 15], ⟨245, true, (396379/1000000)⟩⟩, ⟨.polynomial 102, [101, 43, 23], ⟨124, true, (224943/500000)⟩⟩, ⟨.polynomial 58, [102, 98, 25], ⟨247, true, (68799/200000)⟩⟩, ⟨.polynomial 93, [39, 94, 25], ⟨134, true, (223859/500000)⟩⟩, ⟨.polynomial 61, [95, 94, 25], ⟨137, true, (70861/200000)⟩⟩, ⟨.polynomial 62, [96, 22, 38], ⟨138, true, (167877/500000)⟩⟩, ⟨.polynomial 63, [97, 95, 26], ⟨139, true, (400607/1000000)⟩⟩, ⟨.polynomial 64, [23, 95, 85], ⟨389, true, (19907/50000)⟩⟩]
def state60 : List Endpoint := [⟨389, true, (19907/50000)⟩, ⟨139, true, (400607/1000000)⟩, ⟨138, true, (167877/500000)⟩, ⟨137, true, (70861/200000)⟩, ⟨134, true, (223859/500000)⟩, ⟨247, true, (68799/200000)⟩, ⟨124, true, (224943/500000)⟩, ⟨245, true, (396379/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 65, [22, 93, 92], ⟨145, true, (2489/8000)⟩⟩, ⟨.polynomial 66, [94, 48, 28], ⟨149, true, (159437/500000)⟩⟩, ⟨.polynomial 94, [33, 49, 89], ⟨469, true, (350943/1000000)⟩⟩, ⟨.polynomial 67, [95, 93, 32], ⟨156, true, (70861/200000)⟩⟩, ⟨.polynomial 95, [46, 31, 90], ⟨189, true, (403149/1000000)⟩⟩, ⟨.polynomial 68, [18, 92, 91], ⟨689, true, (340159/1000000)⟩⟩, ⟨.polynomial 70, [115, 113, 44, 61, 83], ⟨234, true, (135379/1000000)⟩⟩, ⟨.polynomial 71, [59, 9, 108, 107, 41], ⟨358, true, (159999/1000000)⟩⟩]
def state61 : List Endpoint := [⟨358, true, (159999/1000000)⟩, ⟨234, true, (135379/1000000)⟩, ⟨689, true, (340159/1000000)⟩, ⟨189, true, (403149/1000000)⟩, ⟨156, true, (70861/200000)⟩, ⟨469, true, (350943/1000000)⟩, ⟨149, true, (159437/500000)⟩, ⟨145, true, (2489/8000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨358, true, (159999/1000000)⟩, ⟨234, true, (135379/1000000)⟩, ⟨689, true, (340159/1000000)⟩, ⟨189, true, (403149/1000000)⟩, ⟨156, true, (70861/200000)⟩, ⟨469, true, (350943/1000000)⟩, ⟨149, true, (159437/500000)⟩, ⟨145, true, (2489/8000)⟩, ⟨389, true, (19907/50000)⟩, ⟨139, true, (400607/1000000)⟩, ⟨137, true, (70861/200000)⟩, ⟨134, true, (223859/500000)⟩, ⟨247, true, (68799/200000)⟩, ⟨124, true, (224943/500000)⟩, ⟨245, true, (396379/1000000)⟩, ⟨56, true, (333329/1000000)⟩, ⟨45, true, (171851/500000)⟩, ⟨25, true, (406309/1000000)⟩, ⟨17, true, (10309/100000)⟩, ⟨678, true, (154159/1000000)⟩, ⟨78, true, (51813/250000)⟩, ⟨279, true, (72483/500000)⟩, ⟨247, false, (293021/500000)⟩, ⟨27, true, (220309/1000000)⟩, ⟨456, false, (196341/500000)⟩, ⟨26, true, (32097/250000)⟩, ⟨457, true, (1001/8000)⟩, ⟨368, true, (125287/1000000)⟩, ⟨16, true, (20591/200000)⟩, ⟨179, true, (62963/500000)⟩, ⟨146, true, (221611/1000000)⟩, ⟨467, true, (31599/200000)⟩, ⟨135, false, (863807/1000000)⟩, ⟨349, true, (212997/500000)⟩, ⟨128, true, (178871/500000)⟩, ⟨34, true, (360173/1000000)⟩, ⟨69, true, (1621/8000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨15, true, (110421/1000000)⟩, ⟨359, true, (40429/125000)⟩, ⟨235, true, (16283/50000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 29, 30, 33, 34, 35, 38, 39, 40, 43, 45, 47, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 72, [35, 67, 16, 73, 43], ⟨48, true, (106961/500000)⟩⟩, ⟨.polynomial 73, [2, 68, 15, 74, 44], ⟨248, true, (40403/250000)⟩⟩, ⟨.polynomial 6, [13, 69, 75, 9, 45], ⟨148, true, (57657/250000)⟩⟩, ⟨.polynomial 74, [76, 69, 36, 70, 46], ⟨489, true, (157733/1000000)⟩⟩, ⟨.polynomial 105, [92, 71, 20, 4, 57], ⟨345, true, (13649/100000)⟩⟩, ⟨.polynomial 77, [5, 71, 44, 72, 48], ⟨589, true, (5877/40000)⟩⟩, ⟨.polynomial 8, [95, 12, 90, 19, 56], ⟨14, true, (4579/31250)⟩⟩, ⟨.polynomial 9, [96, 10, 91, 41, 57], ⟨18, true, (36257/250000)⟩⟩]
def state62 : List Endpoint := [⟨18, true, (36257/250000)⟩, ⟨14, true, (4579/31250)⟩, ⟨589, true, (5877/40000)⟩, ⟨345, true, (13649/100000)⟩, ⟨489, true, (157733/1000000)⟩, ⟨148, true, (57657/250000)⟩, ⟨248, true, (40403/250000)⟩, ⟨48, true, (106961/500000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 96, [88, 12, 86, 38, 32], ⟨126, true, (27279/200000)⟩⟩, ⟨.polynomial 97, [89, 70, 87, 14, 33], ⟨269, true, (149191/1000000)⟩⟩, ⟨.polynomial 103, [33, 75, 28, 22, 61], ⟨47, true, (126431/1000000)⟩⟩, ⟨.polynomial 78, [90, 69, 32, 7, 60], ⟨479, true, (49993/500000)⟩⟩, ⟨.polynomial 98, [10, 48, 8, 37, 91, 95, 61], ⟨46, true, (67227/500000)⟩⟩, ⟨.polynomial 104, [76, 100, 22, 28, 52, 41, 45], ⟨69, true, (203149/1000000)⟩⟩, ⟨.polynomial 80, [16, 28, 8, 94, 75, 12, 66], ⟨568, true, (221443/1000000)⟩⟩, ⟨.polynomial 82, [82, 97, 15, 95, 88, 93, 58], ⟨268, true, (26289/250000)⟩⟩]
def state63 : List Endpoint := [⟨268, true, (26289/250000)⟩, ⟨568, true, (221443/1000000)⟩, ⟨69, true, (203149/1000000)⟩, ⟨46, true, (67227/500000)⟩, ⟨479, true, (49993/500000)⟩, ⟨47, true, (126431/1000000)⟩, ⟨269, true, (149191/1000000)⟩, ⟨126, true, (27279/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 84, [14, 85, 12, 98, 95, 43, 65], ⟨346, true, (66717/500000)⟩⟩, ⟨.polynomial 85, [15, 77, 13, 94, 92, 43, 69], ⟨578, true, (66653/500000)⟩⟩, ⟨.polynomial 86, [85, 28, 18, 83, 91, 82, 61], ⟨178, true, (46143/250000)⟩⟩, ⟨.polynomial 28, [91, 102, 57, 46, 56, 4, 74], ⟨168, true, (941/8000)⟩⟩, ⟨.polynomial 99, [45, 7, 100], ⟨24, true, (177921/500000)⟩⟩, ⟨.polynomial 88, [108, 8, 4], ⟨34, true, (45111/125000)⟩⟩, ⟨.polynomial 32, [104, 12, 91], ⟨239, true, (335191/1000000)⟩⟩, ⟨.polynomial 89, [14, 7, 3], ⟨128, true, (44897/125000)⟩⟩]
def state64 : List Endpoint := [⟨128, true, (44897/125000)⟩, ⟨239, true, (335191/1000000)⟩, ⟨34, true, (45111/125000)⟩, ⟨24, true, (177921/500000)⟩, ⟨168, true, (941/8000)⟩, ⟨178, true, (46143/250000)⟩, ⟨578, true, (66653/500000)⟩, ⟨346, true, (66717/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 36, [100, 8, 43], ⟨278, true, (70463/200000)⟩⟩, ⟨.polynomial 100, [8, 96, 55], ⟨134, true, (89609/200000)⟩⟩, ⟨.polynomial 90, [100, 94, 14], ⟨349, true, (26627/62500)⟩⟩, ⟨.polynomial 101, [58, 15, 86], ⟨469, true, (350981/1000000)⟩⟩, ⟨.polynomial 41, [9, 57, 86], ⟨189, true, (201749/500000)⟩⟩, ⟨.polynomial 45, [36], ⟨134, false, (5511/8000)⟩⟩, ⟨.polynomial 45, [4], ⟨145, false, (110391/200000)⟩⟩, ⟨.polynomial 46, [26], ⟨135, false, (86351/100000)⟩⟩]
def state65 : List Endpoint := [⟨135, false, (86351/100000)⟩, ⟨145, false, (110391/200000)⟩, ⟨134, false, (5511/8000)⟩, ⟨189, true, (201749/500000)⟩, ⟨469, true, (350981/1000000)⟩, ⟨349, true, (26627/62500)⟩, ⟨134, true, (89609/200000)⟩, ⟨278, true, (70463/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [89, 109, 118, 55, 31, 30, 99], ⟨478, true, (23709/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [89, 17, 116, 58, 22, 45, 0], ⟨467, true, (9903/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [88, 61, 117, 121, 27, 8, 31], ⟨146, true, (222489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [89, 62, 118, 122, 53, 45, 16], ⟨167, true, (84313/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [90, 63, 119, 123, 120, 45, 7], ⟨169, true, (214757/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [90, 19, 57, 123, 121, 100, 8], ⟨179, true, (31493/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [60, 4, 114, 118, 127, 31, 56], ⟨16, true, (20619/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [91, 11, 29, 119, 120, 112, 47], ⟨368, true, (125461/1000000)⟩⟩]
def state66 : List Endpoint := [⟨368, true, (125461/1000000)⟩, ⟨16, true, (20619/200000)⟩, ⟨179, true, (31493/250000)⟩, ⟨169, true, (214757/1000000)⟩, ⟨167, true, (84313/500000)⟩, ⟨146, true, (222489/1000000)⟩, ⟨467, true, (9903/62500)⟩, ⟨478, true, (23709/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨368, true, (125461/1000000)⟩, ⟨16, true, (20619/200000)⟩, ⟨179, true, (31493/250000)⟩, ⟨169, true, (214757/1000000)⟩, ⟨167, true, (84313/500000)⟩, ⟨146, true, (222489/1000000)⟩, ⟨467, true, (9903/62500)⟩, ⟨135, false, (86351/100000)⟩, ⟨145, false, (110391/200000)⟩, ⟨134, false, (5511/8000)⟩, ⟨349, true, (26627/62500)⟩, ⟨278, true, (70463/200000)⟩, ⟨128, true, (44897/125000)⟩, ⟨239, true, (335191/1000000)⟩, ⟨34, true, (45111/125000)⟩, ⟨24, true, (177921/500000)⟩, ⟨168, true, (941/8000)⟩, ⟨178, true, (46143/250000)⟩, ⟨578, true, (66653/500000)⟩, ⟨346, true, (66717/500000)⟩, ⟨268, true, (26289/250000)⟩, ⟨69, true, (203149/1000000)⟩, ⟨479, true, (49993/500000)⟩, ⟨47, true, (126431/1000000)⟩, ⟨269, true, (149191/1000000)⟩, ⟨126, true, (27279/200000)⟩, ⟨18, true, (36257/250000)⟩, ⟨345, true, (13649/100000)⟩, ⟨489, true, (157733/1000000)⟩, ⟨148, true, (57657/250000)⟩, ⟨248, true, (40403/250000)⟩, ⟨48, true, (106961/500000)⟩, ⟨234, true, (135379/1000000)⟩, ⟨689, true, (340159/1000000)⟩, ⟨156, true, (70861/200000)⟩, ⟨389, true, (19907/50000)⟩, ⟨137, true, (70861/200000)⟩, ⟨247, true, (68799/200000)⟩, ⟨245, true, (396379/1000000)⟩, ⟨56, true, (333329/1000000)⟩, ⟨25, true, (406309/1000000)⟩, ⟨279, true, (72483/500000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨15, true, (110421/1000000)⟩, ⟨359, true, (40429/125000)⟩, ⟨235, true, (16283/50000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (837869720447/1000000000000)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 41, 42, 44, 48, 50, 52, 54, 55, 57, 61, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [57, 22, 41, 37, 86, 78, 35], ⟨378, true, (13317/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [55, 34, 25, 21, 39, 73, 72], ⟨456, true, (211047/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [56, 65, 43, 13, 40, 74, 73], ⟨457, true, (62637/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 8, 79, 22, 98, 18, 97], ⟨26, true, (32121/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [13, 9, 80, 23, 56, 32, 53], ⟨689, false, (565761/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 39, 81, 51, 53, 13], ⟨456, false, (391593/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 75, 42, 53, 101, 46, 100], ⟨27, true, (221553/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [60, 10, 81, 83, 85, 36, 35], ⟨468, true, (120777/1000000)⟩⟩]
def state67 : List Endpoint := [⟨468, true, (120777/1000000)⟩, ⟨27, true, (221553/1000000)⟩, ⟨456, false, (391593/1000000)⟩, ⟨689, false, (565761/1000000)⟩, ⟨26, true, (32121/250000)⟩, ⟨457, true, (62637/500000)⟩, ⟨456, true, (211047/1000000)⟩, ⟨378, true, (13317/62500)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [60, 71, 81, 7, 40, 38, 65], ⟨247, false, (585843/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [61, 72, 82, 8, 22, 89], ⟨279, true, (145093/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [18, 79, 80, 7, 41, 100, 36], ⟨78, true, (104009/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [62, 13, 33, 81, 3, 27, 44], ⟨678, true, (154339/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [62, 29, 30, 81, 51, 13, 100], ⟨67, true, (147547/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [8, 76, 77, 1, 14, 39, 102], ⟨17, true, (103211/1000000)⟩⟩, ⟨.polynomial 49, [7, 105, 96], ⟨25, true, (407553/1000000)⟩⟩, ⟨.polynomial 53, [38, 106, 12], ⟨45, true, (68941/200000)⟩⟩]
def state68 : List Endpoint := [⟨45, true, (68941/200000)⟩, ⟨25, true, (407553/1000000)⟩, ⟨17, true, (103211/1000000)⟩, ⟨67, true, (147547/1000000)⟩, ⟨678, true, (154339/1000000)⟩, ⟨78, true, (104009/500000)⟩, ⟨279, true, (145093/1000000)⟩, ⟨247, false, (585843/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 54, [107, 3, 83], ⟨56, true, (333547/1000000)⟩⟩, ⟨.polynomial 57, [102, 100, 15], ⟨245, true, (397047/1000000)⟩⟩, ⟨.polynomial 102, [103, 43, 23], ⟨124, true, (112971/250000)⟩⟩, ⟨.polynomial 58, [104, 100, 25], ⟨247, true, (5382/15625)⟩⟩, ⟨.polynomial 93, [39, 96, 25], ⟨134, true, (448923/1000000)⟩⟩, ⟨.polynomial 61, [97, 96, 25], ⟨137, true, (177313/500000)⟩⟩, ⟨.polynomial 62, [98, 22, 38], ⟨138, true, (168043/500000)⟩⟩, ⟨.polynomial 63, [99, 97, 26], ⟨139, true, (400757/1000000)⟩⟩]
def state69 : List Endpoint := [⟨139, true, (400757/1000000)⟩, ⟨138, true, (168043/500000)⟩, ⟨137, true, (177313/500000)⟩, ⟨134, true, (448923/1000000)⟩, ⟨247, true, (5382/15625)⟩, ⟨124, true, (112971/250000)⟩, ⟨245, true, (397047/1000000)⟩, ⟨56, true, (333547/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 64, [23, 97, 87], ⟨389, true, (12471/31250)⟩⟩, ⟨.polynomial 65, [22, 95, 94], ⟨145, true, (155637/500000)⟩⟩, ⟨.polynomial 66, [96, 48, 28], ⟨149, true, (159479/500000)⟩⟩, ⟨.polynomial 94, [33, 49, 91], ⟨469, true, (175717/500000)⟩⟩, ⟨.polynomial 67, [97, 95, 32], ⟨156, true, (177313/500000)⟩⟩, ⟨.polynomial 95, [46, 31, 92], ⟨189, true, (50443/125000)⟩⟩, ⟨.polynomial 68, [18, 94, 93], ⟨689, true, (340339/1000000)⟩⟩, ⟨.polynomial 70, [117, 115, 44, 61, 85], ⟨234, true, (33949/250000)⟩⟩]
def state70 : List Endpoint := [⟨234, true, (33949/250000)⟩, ⟨689, true, (340339/1000000)⟩, ⟨189, true, (50443/125000)⟩, ⟨156, true, (177313/500000)⟩, ⟨469, true, (175717/500000)⟩, ⟨149, true, (159479/500000)⟩, ⟨145, true, (155637/500000)⟩, ⟨389, true, (12471/31250)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨234, true, (33949/250000)⟩, ⟨689, true, (340339/1000000)⟩, ⟨189, true, (50443/125000)⟩, ⟨156, true, (177313/500000)⟩, ⟨469, true, (175717/500000)⟩, ⟨149, true, (159479/500000)⟩, ⟨145, true, (155637/500000)⟩, ⟨389, true, (12471/31250)⟩, ⟨139, true, (400757/1000000)⟩, ⟨138, true, (168043/500000)⟩, ⟨137, true, (177313/500000)⟩, ⟨134, true, (448923/1000000)⟩, ⟨247, true, (5382/15625)⟩, ⟨124, true, (112971/250000)⟩, ⟨245, true, (397047/1000000)⟩, ⟨56, true, (333547/1000000)⟩, ⟨45, true, (68941/200000)⟩, ⟨25, true, (407553/1000000)⟩, ⟨17, true, (103211/1000000)⟩, ⟨678, true, (154339/1000000)⟩, ⟨78, true, (104009/500000)⟩, ⟨279, true, (145093/1000000)⟩, ⟨247, false, (585843/1000000)⟩, ⟨27, true, (221553/1000000)⟩, ⟨456, false, (391593/1000000)⟩, ⟨26, true, (32121/250000)⟩, ⟨457, true, (62637/500000)⟩, ⟨368, true, (125461/1000000)⟩, ⟨16, true, (20619/200000)⟩, ⟨179, true, (31493/250000)⟩, ⟨146, true, (222489/1000000)⟩, ⟨467, true, (9903/62500)⟩, ⟨135, false, (86351/100000)⟩, ⟨134, false, (5511/8000)⟩, ⟨349, true, (26627/62500)⟩, ⟨128, true, (44897/125000)⟩, ⟨34, true, (45111/125000)⟩, ⟨69, true, (203149/1000000)⟩, ⟨345, true, (13649/100000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨15, true, (110421/1000000)⟩, ⟨359, true, (40429/125000)⟩, ⟨235, true, (16283/50000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 28, 29, 32, 33, 34, 37, 38, 39, 41, 42, 44, 46, 53, 59, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 71, [38, 9, 74, 73, 33], ⟨358, true, (80141/500000)⟩⟩, ⟨.polynomial 72, [37, 69, 17, 75, 46], ⟨48, true, (53611/250000)⟩⟩, ⟨.polynomial 73, [2, 70, 16, 76, 47], ⟨248, true, (80971/500000)⟩⟩, ⟨.polynomial 6, [14, 71, 77, 9, 48], ⟨148, true, (722/3125)⟩⟩, ⟨.polynomial 74, [78, 71, 38, 72, 49], ⟨489, true, (31549/200000)⟩⟩, ⟨.polynomial 105, [94, 73, 21, 4, 59], ⟨345, true, (27357/200000)⟩⟩, ⟨.polynomial 77, [5, 73, 47, 74, 51], ⟨589, true, (147011/1000000)⟩⟩, ⟨.polynomial 8, [97, 12, 92, 20, 58], ⟨14, true, (5877/40000)⟩⟩]
def state71 : List Endpoint := [⟨14, true, (5877/40000)⟩, ⟨589, true, (147011/1000000)⟩, ⟨345, true, (27357/200000)⟩, ⟨489, true, (31549/200000)⟩, ⟨148, true, (722/3125)⟩, ⟨248, true, (80971/500000)⟩, ⟨48, true, (53611/250000)⟩, ⟨358, true, (80141/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 9, [98, 10, 93, 43, 59], ⟨18, true, (4543/31250)⟩⟩, ⟨.polynomial 96, [90, 12, 88, 39, 33], ⟨126, true, (137059/1000000)⟩⟩, ⟨.polynomial 97, [91, 72, 89, 14, 34], ⟨269, true, (74861/500000)⟩⟩, ⟨.polynomial 103, [34, 77, 29, 23, 63], ⟨47, true, (31723/250000)⟩⟩, ⟨.polynomial 78, [92, 71, 33, 7, 62], ⟨479, true, (100011/1000000)⟩⟩, ⟨.polynomial 98, [10, 50, 8, 38, 93, 97, 63], ⟨46, true, (134647/1000000)⟩⟩, ⟨.polynomial 104, [78, 102, 22, 29, 55, 42, 46], ⟨69, true, (20343/100000)⟩⟩, ⟨.polynomial 80, [16, 29, 8, 96, 77, 12, 68], ⟨568, true, (2219/10000)⟩⟩]
def state72 : List Endpoint := [⟨568, true, (2219/10000)⟩, ⟨69, true, (20343/100000)⟩, ⟨46, true, (134647/1000000)⟩, ⟨479, true, (100011/1000000)⟩, ⟨47, true, (31723/250000)⟩, ⟨269, true, (74861/500000)⟩, ⟨126, true, (137059/1000000)⟩, ⟨18, true, (4543/31250)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 82, [84, 99, 15, 97, 90, 95, 61], ⟨268, true, (52621/500000)⟩⟩, ⟨.polynomial 84, [14, 87, 12, 100, 97, 44, 67], ⟨346, true, (133609/1000000)⟩⟩, ⟨.polynomial 85, [15, 79, 13, 96, 94, 44, 71], ⟨578, true, (6673/50000)⟩⟩, ⟨.polynomial 86, [87, 29, 18, 85, 93, 84, 64], ⟨178, true, (46189/250000)⟩⟩, ⟨.polynomial 28, [93, 104, 60, 47, 59, 4, 76], ⟨168, true, (23541/200000)⟩⟩, ⟨.polynomial 99, [46, 7, 102], ⟨24, true, (356131/1000000)⟩⟩, ⟨.polynomial 88, [110, 8, 4], ⟨34, true, (45157/125000)⟩⟩, ⟨.polynomial 32, [106, 12, 93], ⟨239, true, (167861/500000)⟩⟩]
def state73 : List Endpoint := [⟨239, true, (167861/500000)⟩, ⟨34, true, (45157/125000)⟩, ⟨24, true, (356131/1000000)⟩, ⟨168, true, (23541/200000)⟩, ⟨178, true, (46189/250000)⟩, ⟨578, true, (6673/50000)⟩, ⟨346, true, (133609/1000000)⟩, ⟨268, true, (52621/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 89, [14, 7, 3], ⟨128, true, (180003/500000)⟩⟩, ⟨.polynomial 36, [102, 8, 44], ⟨278, true, (352581/1000000)⟩⟩, ⟨.polynomial 100, [8, 98, 56], ⟨134, true, (224549/500000)⟩⟩, ⟨.polynomial 90, [102, 96, 14], ⟨349, true, (426057/1000000)⟩⟩, ⟨.polynomial 101, [59, 15, 88], ⟨469, true, (351459/1000000)⟩⟩, ⟨.polynomial 41, [9, 58, 88], ⟨189, true, (25233/62500)⟩⟩, ⟨.polynomial 45, [36], ⟨134, false, (344363/500000)⟩⟩, ⟨.polynomial 45, [4], ⟨145, false, (275451/500000)⟩⟩]
def state74 : List Endpoint := [⟨145, false, (275451/500000)⟩, ⟨134, false, (344363/500000)⟩, ⟨189, true, (25233/62500)⟩, ⟨469, true, (351459/1000000)⟩, ⟨349, true, (426057/1000000)⟩, ⟨134, true, (224549/500000)⟩, ⟨278, true, (352581/1000000)⟩, ⟨128, true, (180003/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 46, [26], ⟨135, false, (172643/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [91, 111, 120, 56, 31, 30, 101], ⟨478, true, (5933/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [91, 17, 118, 59, 22, 46, 0], ⟨467, true, (158689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [90, 62, 119, 123, 27, 8, 31], ⟨146, true, (111509/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [91, 63, 120, 124, 54, 46, 16], ⟨167, true, (168799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [92, 64, 121, 125, 122, 45, 7], ⟨169, true, (13427/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [92, 19, 58, 125, 123, 102, 8], ⟨179, true, (31499/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [61, 4, 116, 120, 129, 31, 57], ⟨16, true, (103181/1000000)⟩⟩]
def state75 : List Endpoint := [⟨16, true, (103181/1000000)⟩, ⟨179, true, (31499/250000)⟩, ⟨169, true, (13427/62500)⟩, ⟨167, true, (168799/1000000)⟩, ⟨146, true, (111509/500000)⟩, ⟨467, true, (158689/1000000)⟩, ⟨478, true, (5933/50000)⟩, ⟨135, false, (172643/200000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨16, true, (103181/1000000)⟩, ⟨179, true, (31499/250000)⟩, ⟨169, true, (13427/62500)⟩, ⟨167, true, (168799/1000000)⟩, ⟨146, true, (111509/500000)⟩, ⟨467, true, (158689/1000000)⟩, ⟨135, false, (172643/200000)⟩, ⟨145, false, (275451/500000)⟩, ⟨134, false, (344363/500000)⟩, ⟨469, true, (351459/1000000)⟩, ⟨349, true, (426057/1000000)⟩, ⟨278, true, (352581/1000000)⟩, ⟨128, true, (180003/500000)⟩, ⟨239, true, (167861/500000)⟩, ⟨34, true, (45157/125000)⟩, ⟨24, true, (356131/1000000)⟩, ⟨168, true, (23541/200000)⟩, ⟨178, true, (46189/250000)⟩, ⟨346, true, (133609/1000000)⟩, ⟨268, true, (52621/500000)⟩, ⟨69, true, (20343/100000)⟩, ⟨479, true, (100011/1000000)⟩, ⟨47, true, (31723/250000)⟩, ⟨269, true, (74861/500000)⟩, ⟨126, true, (137059/1000000)⟩, ⟨18, true, (4543/31250)⟩, ⟨345, true, (27357/200000)⟩, ⟨489, true, (31549/200000)⟩, ⟨148, true, (722/3125)⟩, ⟨248, true, (80971/500000)⟩, ⟨48, true, (53611/250000)⟩, ⟨689, true, (340339/1000000)⟩, ⟨156, true, (177313/500000)⟩, ⟨389, true, (12471/31250)⟩, ⟨137, true, (177313/500000)⟩, ⟨247, true, (5382/15625)⟩, ⟨245, true, (397047/1000000)⟩, ⟨25, true, (407553/1000000)⟩, ⟨279, true, (145093/1000000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨15, true, (110421/1000000)⟩, ⟨359, true, (40429/125000)⟩, ⟨235, true, (16283/50000)⟩, ⟨356, true, (6983/50000)⟩, ⟨357, true, (17179/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (11490214197/20000000000)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨139, false, (169376605173/250000000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 41, 43, 47, 50, 52, 54, 57, 61, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [53, 9, 23, 81, 82, 74, 33], ⟨368, true, (3139/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [54, 22, 39, 36, 83, 75, 34], ⟨378, true, (213597/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [52, 33, 25, 21, 38, 70, 69], ⟨456, true, (21137/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [53, 62, 41, 14, 39, 71, 70], ⟨457, true, (25069/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [12, 8, 76, 22, 95, 19, 94], ⟨26, true, (128531/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [13, 9, 77, 23, 53, 32, 51], ⟨689, false, (565709/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 38, 78, 49, 51, 13], ⟨456, false, (390939/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 72, 41, 51, 98, 44, 97], ⟨27, true, (13889/62500)⟩⟩]
def state76 : List Endpoint := [⟨27, true, (13889/62500)⟩, ⟨456, false, (390939/1000000)⟩, ⟨689, false, (565709/1000000)⟩, ⟨26, true, (128531/1000000)⟩, ⟨457, true, (25069/200000)⟩, ⟨456, true, (21137/100000)⟩, ⟨378, true, (213597/1000000)⟩, ⟨368, true, (3139/25000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [57, 10, 78, 80, 82, 36, 35], ⟨468, true, (24167/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [57, 68, 78, 7, 22, 85], ⟨279, true, (9073/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [17, 75, 76, 6, 40, 96, 35], ⟨78, true, (208457/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [58, 12, 32, 77, 2, 27, 42], ⟨678, true, (15443/100000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [6, 71, 72, 0, 12, 37, 97], ⟨17, true, (25821/250000)⟩⟩, ⟨.polynomial 53, [35, 100, 9], ⟨45, true, (345237/1000000)⟩⟩, ⟨.polynomial 57, [95, 93, 11], ⟨245, true, (39737/100000)⟩⟩, ⟨.polynomial 102, [96, 39, 19], ⟨124, true, (453077/1000000)⟩⟩]
def state77 : List Endpoint := [⟨124, true, (453077/1000000)⟩, ⟨245, true, (39737/100000)⟩, ⟨45, true, (345237/1000000)⟩, ⟨17, true, (25821/250000)⟩, ⟨678, true, (15443/100000)⟩, ⟨78, true, (208457/1000000)⟩, ⟨279, true, (9073/62500)⟩, ⟨468, true, (24167/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 58, [97, 93, 21], ⟨247, true, (344689/1000000)⟩⟩, ⟨.polynomial 93, [35, 89, 21], ⟨134, true, (449627/1000000)⟩⟩, ⟨.polynomial 61, [90, 89, 21], ⟨137, true, (354799/1000000)⟩⟩, ⟨.polynomial 62, [91, 18, 35], ⟨138, true, (67253/200000)⟩⟩, ⟨.polynomial 64, [18, 89, 79], ⟨389, true, (399597/1000000)⟩⟩, ⟨.polynomial 65, [17, 87, 86], ⟨145, true, (62269/200000)⟩⟩, ⟨.polynomial 66, [88, 43, 23], ⟨149, true, (319007/1000000)⟩⟩, ⟨.polynomial 94, [28, 44, 83], ⟨469, true, (3517/10000)⟩⟩]
def state78 : List Endpoint := [⟨469, true, (3517/10000)⟩, ⟨149, true, (319007/1000000)⟩, ⟨145, true, (62269/200000)⟩, ⟨389, true, (399597/1000000)⟩, ⟨138, true, (67253/200000)⟩, ⟨137, true, (354799/1000000)⟩, ⟨134, true, (449627/1000000)⟩, ⟨247, true, (344689/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨469, true, (3517/10000)⟩, ⟨149, true, (319007/1000000)⟩, ⟨145, true, (62269/200000)⟩, ⟨389, true, (399597/1000000)⟩, ⟨138, true, (67253/200000)⟩, ⟨137, true, (354799/1000000)⟩, ⟨134, true, (449627/1000000)⟩, ⟨247, true, (344689/1000000)⟩, ⟨124, true, (453077/1000000)⟩, ⟨245, true, (39737/100000)⟩, ⟨45, true, (345237/1000000)⟩, ⟨17, true, (25821/250000)⟩, ⟨678, true, (15443/100000)⟩, ⟨78, true, (208457/1000000)⟩, ⟨279, true, (9073/62500)⟩, ⟨27, true, (13889/62500)⟩, ⟨456, false, (390939/1000000)⟩, ⟨26, true, (128531/1000000)⟩, ⟨457, true, (25069/200000)⟩, ⟨368, true, (3139/25000)⟩, ⟨179, true, (31499/250000)⟩, ⟨167, true, (168799/1000000)⟩, ⟨146, true, (111509/500000)⟩, ⟨467, true, (158689/1000000)⟩, ⟨134, false, (344363/500000)⟩, ⟨349, true, (426057/1000000)⟩, ⟨128, true, (180003/500000)⟩, ⟨239, true, (167861/500000)⟩, ⟨34, true, (45157/125000)⟩, ⟨178, true, (46189/250000)⟩, ⟨69, true, (20343/100000)⟩, ⟨345, true, (27357/200000)⟩, ⟨248, true, (80971/500000)⟩, ⟨13, true, (110421/1000000)⟩, ⟨15, true, (110421/1000000)⟩, ⟨359, true, (40429/125000)⟩, ⟨235, true, (16283/50000)⟩, ⟨356, true, (6983/50000)⟩, ⟨345, false, (153/500)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨129, false, (487924428447/1000000000000)⟩, ⟨127, false, (885085943387/2000000000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨35, false, (874197/1000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 23, 25, 27, 28, 29, 32, 34, 36, 37, 38, 41, 44, 50, 53, 63, 64, 65, 66, 67, 69, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 67, [55, 53, 21], ⟨156, true, (354799/1000000)⟩⟩, ⟨.polynomial 95, [30, 21, 50], ⟨189, true, (50469/125000)⟩⟩, ⟨.polynomial 68, [14, 52, 51], ⟨689, true, (34043/100000)⟩⟩, ⟨.polynomial 70, [75, 73, 30, 35, 43], ⟨234, true, (136021/1000000)⟩⟩, ⟨.polynomial 71, [35, 8, 68, 67, 28], ⟨358, true, (10031/62500)⟩⟩, ⟨.polynomial 72, [33, 63, 15, 69, 43], ⟨48, true, (107359/500000)⟩⟩, ⟨.polynomial 73, [2, 64, 15, 70, 44], ⟨248, true, (162109/1000000)⟩⟩, ⟨.polynomial 6, [13, 65, 71, 9, 45], ⟨148, true, (9251/40000)⟩⟩]
def state79 : List Endpoint := [⟨148, true, (9251/40000)⟩, ⟨248, true, (162109/1000000)⟩, ⟨48, true, (107359/500000)⟩, ⟨358, true, (10031/62500)⟩, ⟨234, true, (136021/1000000)⟩, ⟨689, true, (34043/100000)⟩, ⟨189, true, (50469/125000)⟩, ⟨156, true, (354799/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 74, [72, 65, 33, 66, 46], ⟨489, true, (19719/125000)⟩⟩, ⟨.polynomial 105, [88, 67, 19, 4, 53], ⟨345, true, (68483/500000)⟩⟩, ⟨.polynomial 77, [5, 67, 45, 68, 48], ⟨589, true, (36769/250000)⟩⟩, ⟨.polynomial 8, [91, 12, 86, 19, 52], ⟨14, true, (147161/1000000)⟩⟩, ⟨.polynomial 9, [92, 10, 87, 38, 53], ⟨18, true, (72787/500000)⟩⟩, ⟨.polynomial 97, [84, 65, 82, 13, 29], ⟨269, true, (37509/250000)⟩⟩, ⟨.polynomial 103, [29, 70, 25, 21, 56], ⟨47, true, (63573/500000)⟩⟩, ⟨.polynomial 78, [85, 64, 29, 6, 55], ⟨479, true, (50013/500000)⟩⟩]
def state80 : List Endpoint := [⟨479, true, (50013/500000)⟩, ⟨47, true, (63573/500000)⟩, ⟨269, true, (37509/250000)⟩, ⟨18, true, (72787/500000)⟩, ⟨14, true, (147161/1000000)⟩, ⟨589, true, (36769/250000)⟩, ⟨345, true, (68483/500000)⟩, ⟨489, true, (19719/125000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 98, [9, 46, 7, 33, 86, 90, 56], ⟨46, true, (134747/1000000)⟩⟩, ⟨.polynomial 80, [14, 26, 6, 88, 69, 10, 60], ⟨568, true, (222127/1000000)⟩⟩, ⟨.polynomial 82, [76, 91, 13, 89, 82, 87, 56], ⟨268, true, (105307/1000000)⟩⟩, ⟨.polynomial 84, [12, 79, 10, 92, 89, 38, 59], ⟨346, true, (66853/500000)⟩⟩, ⟨.polynomial 85, [13, 71, 11, 88, 86, 38, 63], ⟨578, true, (26707/200000)⟩⟩, ⟨.polynomial 86, [79, 26, 16, 77, 85, 76, 59], ⟨178, true, (184873/1000000)⟩⟩, ⟨.polynomial 28, [85, 96, 56, 41, 55, 4, 68], ⟨168, true, (58873/500000)⟩⟩, ⟨.polynomial 99, [40, 6, 94], ⟨24, true, (178139/500000)⟩⟩]
def state81 : List Endpoint := [⟨24, true, (178139/500000)⟩, ⟨168, true, (58873/500000)⟩, ⟨178, true, (184873/1000000)⟩, ⟨578, true, (26707/200000)⟩, ⟨346, true, (66853/500000)⟩, ⟨268, true, (105307/1000000)⟩, ⟨568, true, (222127/1000000)⟩, ⟨46, true, (134747/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨24, true, (178139/500000)⟩, ⟨168, true, (58873/500000)⟩, ⟨178, true, (184873/1000000)⟩, ⟨578, true, (26707/200000)⟩, ⟨346, true, (66853/500000)⟩, ⟨268, true, (105307/1000000)⟩, ⟨479, true, (50013/500000)⟩, ⟨47, true, (63573/500000)⟩, ⟨269, true, (37509/250000)⟩, ⟨18, true, (72787/500000)⟩, ⟨14, true, (147161/1000000)⟩, ⟨345, true, (68483/500000)⟩, ⟨148, true, (9251/40000)⟩, ⟨248, true, (162109/1000000)⟩, ⟨48, true, (107359/500000)⟩, ⟨689, true, (34043/100000)⟩, ⟨156, true, (354799/1000000)⟩, ⟨145, true, (62269/200000)⟩, ⟨389, true, (399597/1000000)⟩, ⟨137, true, (354799/1000000)⟩, ⟨247, true, (344689/1000000)⟩, ⟨245, true, (39737/100000)⟩, ⟨17, true, (25821/250000)⟩, ⟨678, true, (15443/100000)⟩, ⟨78, true, (208457/1000000)⟩, ⟨279, true, (9073/62500)⟩, ⟨27, true, (13889/62500)⟩, ⟨26, true, (128531/1000000)⟩, ⟨368, true, (3139/25000)⟩, ⟨179, true, (31499/250000)⟩, ⟨146, true, (111509/500000)⟩, ⟨467, true, (158689/1000000)⟩, ⟨235, true, (16283/50000)⟩, ⟨356, true, (6983/50000)⟩, ⟨345, false, (153/500)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨38, false, (5193269728293/11000000000000)⟩, ⟨28, false, (6008383335717/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93218524301/400000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (4949827029167/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 14, 16, 17, 18, 21, 23, 26, 27, 29, 31, 33, 35, 36, 37, 38, 39, 41, 43, 44, 46, 47, 60, 61, 62, 63, 64, 67, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 32, [65, 8, 52], ⟨239, true, (84009/250000)⟩⟩, ⟨.polynomial 36, [60, 6, 24], ⟨278, true, (352737/1000000)⟩⟩, ⟨.polynomial 100, [6, 56, 32], ⟨134, true, (112431/250000)⟩⟩, ⟨.polynomial 90, [60, 54, 9], ⟨349, true, (53259/125000)⟩⟩, ⟨.polynomial 101, [35, 10, 47], ⟨469, true, (70343/200000)⟩⟩, ⟨.polynomial 41, [7, 34, 47], ⟨189, true, (403869/1000000)⟩⟩, ⟨.polynomial 45, [23], ⟨134, false, (137731/200000)⟩⟩, ⟨.polynomial 45, [4], ⟨145, false, (137569/250000)⟩⟩]
def state82 : List Endpoint := [⟨145, false, (137569/250000)⟩, ⟨134, false, (137731/200000)⟩, ⟨189, true, (403869/1000000)⟩, ⟨469, true, (70343/200000)⟩, ⟨349, true, (53259/125000)⟩, ⟨134, true, (112431/250000)⟩, ⟨278, true, (352737/1000000)⟩, ⟨239, true, (84009/250000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 46, [19], ⟨135, false, (431517/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [50, 69, 78, 35, 23, 22, 59], ⟨478, true, (371/3125)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [50, 15, 76, 37, 17, 30, 0], ⟨467, true, (79409/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 39, 77, 81, 21, 8, 23], ⟨146, true, (22333/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [51, 40, 78, 82, 34, 31, 14], ⟨167, true, (1689/10000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [51, 16, 37, 82, 80, 59, 7], ⟨179, true, (126011/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [51, 9, 22, 77, 78, 70, 32], ⟨368, true, (7851/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [52, 21, 40, 35, 79, 71, 33], ⟨378, true, (3342/15625)⟩⟩]
def state83 : List Endpoint := [⟨378, true, (3342/15625)⟩, ⟨368, true, (7851/62500)⟩, ⟨179, true, (126011/1000000)⟩, ⟨167, true, (1689/10000)⟩, ⟨146, true, (22333/100000)⟩, ⟨467, true, (79409/500000)⟩, ⟨478, true, (371/3125)⟩, ⟨135, false, (431517/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [52, 31, 24, 21, 37, 66, 65], ⟨456, true, (211527/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [53, 59, 42, 15, 38, 67, 66], ⟨457, true, (125379/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 6, 72, 22, 90, 18, 89], ⟨26, true, (64277/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 35, 73, 52, 53, 11], ⟨456, false, (97639/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [55, 62, 71, 4, 19, 78], ⟨279, true, (36303/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [13, 68, 69, 3, 35, 89, 30], ⟨78, true, (104353/500000)⟩⟩, ⟨.polynomial 52, [92, 88, 7], ⟨38, true, (4869/15625)⟩⟩, ⟨.polynomial 57, [86, 84, 6], ⟨245, true, (397527/1000000)⟩⟩]
def state84 : List Endpoint := [⟨245, true, (397527/1000000)⟩, ⟨38, true, (4869/15625)⟩, ⟨78, true, (104353/500000)⟩, ⟨279, true, (36303/250000)⟩, ⟨456, false, (97639/250000)⟩, ⟨26, true, (64277/500000)⟩, ⟨457, true, (125379/1000000)⟩, ⟨456, true, (211527/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨245, true, (397527/1000000)⟩, ⟨38, true, (4869/15625)⟩, ⟨78, true, (104353/500000)⟩, ⟨279, true, (36303/250000)⟩, ⟨456, false, (97639/250000)⟩, ⟨26, true, (64277/500000)⟩, ⟨457, true, (125379/1000000)⟩, ⟨378, true, (3342/15625)⟩, ⟨368, true, (7851/62500)⟩, ⟨179, true, (126011/1000000)⟩, ⟨167, true, (1689/10000)⟩, ⟨467, true, (79409/500000)⟩, ⟨134, false, (137731/200000)⟩, ⟨349, true, (53259/125000)⟩, ⟨239, true, (84009/250000)⟩, ⟨168, true, (58873/500000)⟩, ⟨479, true, (50013/500000)⟩, ⟨345, true, (68483/500000)⟩, ⟨248, true, (162109/1000000)⟩, ⟨235, true, (16283/50000)⟩, ⟨345, false, (153/500)⟩, ⟨389, false, (113381929631/171875000000)⟩, ⟨289, false, (874197/1000000)⟩, ⟨249, false, (874197/1000000)⟩, ⟨58, false, (109471/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 17, 20, 23, 25, 30, 35, 37, 56, 58, 59, 60, 61, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 95, 96] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 58, [45, 41, 11], ⟨247, true, (172409/500000)⟩⟩, ⟨.polynomial 59, [43, 4, 28], ⟨259, true, (82803/250000)⟩⟩, ⟨.polynomial 61, [39, 38, 12], ⟨137, true, (3549/10000)⟩⟩, ⟨.polynomial 62, [40, 11, 18], ⟨138, true, (168181/500000)⟩⟩, ⟨.polynomial 64, [11, 38, 29], ⟨389, true, (24993/62500)⟩⟩, ⟨.polynomial 65, [11, 36, 35], ⟨145, true, (311379/1000000)⟩⟩, ⟨.polynomial 94, [17, 22, 32], ⟨469, true, (87961/250000)⟩⟩, ⟨.polynomial 70, [53, 51, 21, 25, 29], ⟨234, true, (136143/1000000)⟩⟩]
def state85 : List Endpoint := [⟨234, true, (136143/1000000)⟩, ⟨469, true, (87961/250000)⟩, ⟨145, true, (311379/1000000)⟩, ⟨389, true, (24993/62500)⟩, ⟨138, true, (168181/500000)⟩, ⟨137, true, (3549/10000)⟩, ⟨259, true, (82803/250000)⟩, ⟨247, true, (172409/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 71, [25, 4, 47, 46, 20], ⟨358, true, (8031/50000)⟩⟩, ⟨.polynomial 73, [1, 42, 9, 48, 29], ⟨248, true, (162193/1000000)⟩⟩, ⟨.polynomial 74, [49, 42, 23, 43, 30], ⟨489, true, (157757/1000000)⟩⟩, ⟨.polynomial 97, [56, 39, 54, 4, 15], ⟨269, true, (150217/1000000)⟩⟩, ⟨.polynomial 78, [56, 37, 15, 1, 34], ⟨479, true, (50017/500000)⟩⟩, ⟨.polynomial 82, [46, 60, 4, 58, 52, 56, 33], ⟨268, true, (21069/200000)⟩⟩, ⟨.polynomial 85, [4, 41, 3, 56, 54, 20, 37], ⟨578, true, (33393/250000)⟩⟩, ⟨.polynomial 86, [48, 12, 6, 46, 54, 45, 35], ⟨178, true, (92471/500000)⟩⟩]
def state86 : List Endpoint := [⟨178, true, (92471/500000)⟩, ⟨578, true, (33393/250000)⟩, ⟨268, true, (21069/200000)⟩, ⟨479, true, (50017/500000)⟩, ⟨269, true, (150217/1000000)⟩, ⟨489, true, (157757/1000000)⟩, ⟨248, true, (162193/1000000)⟩, ⟨358, true, (8031/50000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 87, [21, 64, 2], ⟨28, true, (326899/1000000)⟩⟩, ⟨.polynomial 32, [64, 5, 52], ⟨239, true, (336217/1000000)⟩⟩, ⟨.polynomial 106, [49, 5, 27], ⟨149, true, (63809/200000)⟩⟩, ⟨.polynomial 41, [3, 28, 44], ⟨189, true, (403953/1000000)⟩⟩, ⟨.polynomial 45, [14], ⟨134, false, (688621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [45, 6, 23, 71, 70, 50, 1], ⟨179, true, (6301/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [45, 9, 25, 21, 68, 61, 17], ⟨378, true, (6689/31250)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [44, 48, 57, 0, 5, 63], ⟨279, true, (72619/500000)⟩⟩]
def state87 : List Endpoint := [⟨279, true, (72619/500000)⟩, ⟨378, true, (6689/31250)⟩, ⟨179, true, (6301/50000)⟩, ⟨134, false, (688621/1000000)⟩, ⟨189, true, (403953/1000000)⟩, ⟨149, true, (63809/200000)⟩, ⟨239, true, (336217/1000000)⟩, ⟨28, true, (326899/1000000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-326899/1000000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-16283/50000),[])]
def factor6 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-336217/1000000),[])]
def factor7 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-82803/250000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-24993/62500),[])]
def factor11 : Polynomial := [((-347/500),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor12 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((688621/1000000),[])]
def factor13 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor14 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((688621/1000000),[])]
def factor15 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-63809/200000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-3549/10000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-150217/1000000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-72619/500000),[])]
def factor24 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor32 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor33 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-6301/50000),[])]
def factor35 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-4869/15625),[])]
def factor37 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-21069/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (326899/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((326899/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (16283/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((16283/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (336217/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((336217/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (82803/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((82803/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨389, true, (24993/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((24993/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (688621/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((688621/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (311379/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((311379/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (63809/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((63809/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (3549/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((3549/10000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (150217/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((150217/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (72619/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((72619/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (6301/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((6301/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (4869/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((4869/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (21069/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((21069/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((312843/1000000),(549071/1000000)), ((92947/500000),(186273/500000)), ((593119/1000000),(412481/500000)), ((228471/500000),(773511/1000000)), ((593119/1000000),(412481/500000)), ((567441/1000000),(813127/1000000)), ((67999/200000),(160731/250000)), ((7487/50000),(78149/200000)), ((21529/62500),(198269/400000)), ((26227/40000),(769711/1000000)), ((219091/250000),1), ((5789/40000),(240561/687500)), ((92947/500000),(365281/1000000)), ((425743/500000),1)]

def box0 : Box := [((299427/1000000),(574467/1000000)), ((82439/500000),(136053/250000)), ((245269/500000),(874197/1000000)), ((425533/1000000),(863479/1000000)), ((450547/1000000),(874197/1000000)), ((262599/500000),(863479/1000000)), ((269787/1000000),(88721/125000)), ((15529/125000),(482273/1000000)), ((263729/1000000),(198269/400000)), ((286049/500000),(851131/1000000)), ((8197/10000),1), ((131111/1000000),(240561/687500)), ((82439/500000),(411921/1000000)), ((793777/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(62133/500000)⟩, ⟨1,0,true,(299427/1000000)⟩, ⟨2,1,true,(82439/500000)⟩, ⟨2,5,true,(117579/250000)⟩, ⟨3,5,true,(262599/500000)⟩, ⟨3,12,true,(82439/500000)⟩, ⟨4,11,true,(131111/1000000)⟩, ⟨5,2,true,(245269/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((299427/1000000),(574467/1000000)), ((82439/500000),(190979/500000)), ((100219/200000),(834373/1000000)), ((425533/1000000),(863479/1000000)), ((49609/100000),(874197/1000000)), ((262599/500000),(863479/1000000)), ((269787/1000000),(88721/125000)), ((15529/125000),(482273/1000000)), ((263729/1000000),(198269/400000)), ((286049/500000),(851131/1000000)), ((429439/500000),1), ((131111/1000000),(240561/687500)), ((82439/500000),(411921/1000000)), ((103877/125000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(26899/50000)⟩, ⟨6,2,true,(100219/200000)⟩, ⟨7,1,false,(190979/500000)⟩, ⟨7,10,true,(429439/500000)⟩, ⟨7,13,true,(103877/125000)⟩, ⟨8,4,true,(49609/100000)⟩, ⟨9,2,false,(174603/200000)⟩, ⟨10,2,false,(834373/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((299427/1000000),(574467/1000000)), ((82439/500000),(190979/500000)), ((100219/200000),(834373/1000000)), ((425533/1000000),(406687/500000)), ((70887/125000),(874197/1000000)), ((262599/500000),(429933/500000)), ((269787/1000000),(88721/125000)), ((13891/100000),(482273/1000000)), ((263729/1000000),(198269/400000)), ((127709/200000),(41647/50000)), ((429439/500000),1), ((131111/1000000),(240561/687500)), ((82439/500000),(411921/1000000)), ((103877/125000),1)]
def cutGroup2 : List Cut := [⟨11,4,true,(504497/1000000)⟩, ⟨12,3,false,(85133/100000)⟩, ⟨13,4,true,(70887/125000)⟩, ⟨14,3,false,(406687/500000)⟩, ⟨15,5,false,(429933/500000)⟩, ⟨16,7,true,(13891/100000)⟩, ⟨17,9,true,(127709/200000)⟩, ⟨18,9,false,(41647/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((299427/1000000),(574467/1000000)), ((82439/500000),(190979/500000)), ((100219/200000),(834373/1000000)), ((425533/1000000),(406687/500000)), ((70887/125000),(874197/1000000)), ((262599/500000),(429933/500000)), ((63019/200000),(133247/200000)), ((13891/100000),(41071/100000)), ((77529/250000),(198269/400000)), ((127709/200000),(782413/1000000)), ((429439/500000),1), ((131111/1000000),(240561/687500)), ((82439/500000),(376473/1000000)), ((103877/125000),1)]
def cutGroup3 : List Cut := [⟨19,6,true,(36627/125000)⟩, ⟨20,6,false,(133247/200000)⟩, ⟨21,8,true,(14887/50000)⟩, ⟨22,6,true,(63019/200000)⟩, ⟨23,8,true,(77529/250000)⟩, ⟨24,9,false,(782413/1000000)⟩, ⟨25,7,false,(41071/100000)⟩, ⟨26,12,false,(376473/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((299427/1000000),(554157/1000000)), ((165941/1000000),(190979/500000)), ((70887/125000),(834373/1000000)), ((446011/1000000),(406687/500000)), ((70887/125000),(834373/1000000)), ((68307/125000),(429933/500000)), ((63019/200000),(133247/200000)), ((13891/100000),(41071/100000)), ((77529/250000),(198269/400000)), ((127709/200000),(782413/1000000)), ((429439/500000),1), ((13891/100000),(240561/687500)), ((165941/1000000),(376473/1000000)), ((103877/125000),1)]
def cutGroup4 : List Cut := [⟨27,2,true,(70887/125000)⟩, ⟨27,4,false,(834373/1000000)⟩, ⟨28,11,true,(13891/100000)⟩, ⟨29,5,true,(68307/125000)⟩, ⟨29,12,true,(165941/1000000)⟩, ⟨30,1,true,(165941/1000000)⟩, ⟨31,3,true,(446011/1000000)⟩, ⟨32,0,false,(554157/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((312679/1000000),(554157/1000000)), ((4249/25000),(379223/1000000)), ((70887/125000),(834373/1000000)), ((446011/1000000),(406687/500000)), ((70887/125000),(834373/1000000)), ((139927/250000),(429933/500000)), ((63019/200000),(133247/200000)), ((13891/100000),(41071/100000)), ((77529/250000),(198269/400000)), ((127709/200000),(782413/1000000)), ((21599/25000),1), ((139973/1000000),(240561/687500)), ((4249/25000),(376473/1000000)), ((103877/125000),1)]
def cutGroup5 : List Cut := [⟨1,0,true,(312679/1000000)⟩, ⟨2,1,true,(4249/25000)⟩, ⟨2,5,true,(556161/1000000)⟩, ⟨3,5,true,(139927/250000)⟩, ⟨3,12,true,(4249/25000)⟩, ⟨4,11,true,(139973/1000000)⟩, ⟨7,1,false,(379223/1000000)⟩, ⟨7,10,true,(21599/25000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((312679/1000000),(554157/1000000)), ((4249/25000),(379223/1000000)), ((70887/125000),(415819/500000)), ((446011/1000000),(779799/1000000)), ((585727/1000000),(834373/1000000)), ((139927/250000),(82281/100000)), ((158561/500000),(133247/200000)), ((140551/1000000),(41071/100000)), ((77529/250000),(198269/400000)), ((127709/200000),(782413/1000000)), ((21599/25000),1), ((139973/1000000),(240561/687500)), ((4249/25000),(376473/1000000)), ((104513/125000),1)]
def cutGroup6 : List Cut := [⟨7,13,true,(104513/125000)⟩, ⟨10,2,false,(415819/500000)⟩, ⟨12,3,false,(78703/100000)⟩, ⟨13,4,true,(585727/1000000)⟩, ⟨14,3,false,(779799/1000000)⟩, ⟨15,5,false,(82281/100000)⟩, ⟨16,7,true,(140551/1000000)⟩, ⟨33,6,true,(158561/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((312679/1000000),(554157/1000000)), ((4249/25000),(379223/1000000)), ((70887/125000),(415819/500000)), ((446011/1000000),(779799/1000000)), ((585727/1000000),(834373/1000000)), ((139927/250000),(82281/100000)), ((320177/1000000),(652423/1000000)), ((140551/1000000),(395761/1000000)), ((338263/1000000),(198269/400000)), ((652859/1000000),(193169/250000)), ((21599/25000),1), ((139973/1000000),(240561/687500)), ((4249/25000),(376473/1000000)), ((42049/50000),1)]
def cutGroup7 : List Cut := [⟨34,8,true,(316651/1000000)⟩, ⟨34,13,true,(42049/50000)⟩, ⟨17,9,true,(652859/1000000)⟩, ⟨20,6,false,(652423/1000000)⟩, ⟨22,6,true,(320177/1000000)⟩, ⟨24,8,true,(338263/1000000)⟩, ⟨24,9,false,(193169/250000)⟩, ⟨25,7,false,(395761/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((312679/1000000),(554157/1000000)), ((91153/500000),(379223/1000000)), ((585727/1000000),(415819/500000)), ((446011/1000000),(779799/1000000)), ((585727/1000000),(415819/500000)), ((70589/125000),(82281/100000)), ((80349/250000),(652423/1000000)), ((140551/1000000),(395761/1000000)), ((338263/1000000),(198269/400000)), ((652859/1000000),(193169/250000)), ((21599/25000),1), ((140551/1000000),(240561/687500)), ((91153/500000),(184499/500000)), ((42049/50000),1)]
def cutGroup8 : List Cut := [⟨35,6,true,(80349/250000)⟩, ⟨26,12,false,(184499/500000)⟩, ⟨27,2,true,(585727/1000000)⟩, ⟨27,4,false,(415819/500000)⟩, ⟨28,11,true,(140551/1000000)⟩, ⟨29,5,true,(70589/125000)⟩, ⟨29,12,true,(91153/500000)⟩, ⟨30,1,true,(91153/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((312843/1000000),(55269/100000)), ((45591/250000),(379223/1000000)), ((585727/1000000),(415819/500000)), ((454937/1000000),(779799/1000000)), ((585727/1000000),(415819/500000)), ((141219/250000),(82281/100000)), ((80349/250000),(652423/1000000)), ((140551/1000000),(395761/1000000)), ((338263/1000000),(198269/400000)), ((652859/1000000),(193169/250000)), ((21599/25000),1), ((35809/250000),(240561/687500)), ((45591/250000),(184499/500000)), ((42049/50000),1)]
def cutGroup9 : List Cut := [⟨31,3,true,(454937/1000000)⟩, ⟨32,0,false,(55269/100000)⟩, ⟨1,0,true,(312843/1000000)⟩, ⟨2,1,true,(45591/250000)⟩, ⟨36,11,true,(141109/1000000)⟩, ⟨3,5,true,(141219/250000)⟩, ⟨3,12,true,(45591/250000)⟩, ⟨4,11,true,(35809/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((312843/1000000),(55269/100000)), ((45591/250000),(186273/500000)), ((585727/1000000),(412481/500000)), ((454937/1000000),(773511/1000000)), ((593119/1000000),(415819/500000)), ((141219/250000),(813127/1000000)), ((80349/250000),(652423/1000000)), ((140551/1000000),(395761/1000000)), ((338263/1000000),(198269/400000)), ((652859/1000000),(193169/250000)), ((219091/250000),1), ((35809/250000),(240561/687500)), ((45591/250000),(184499/500000)), ((212197/250000),1)]
def cutGroup10 : List Cut := [⟨7,1,false,(186273/500000)⟩, ⟨7,10,true,(219091/250000)⟩, ⟨7,13,true,(212197/250000)⟩, ⟨10,2,false,(412481/500000)⟩, ⟨12,3,false,(48509/62500)⟩, ⟨13,4,true,(593119/1000000)⟩, ⟨14,3,false,(773511/1000000)⟩, ⟨15,5,false,(813127/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((312843/1000000),(55269/100000)), ((45591/250000),(186273/500000)), ((585727/1000000),(412481/500000)), ((454937/1000000),(773511/1000000)), ((593119/1000000),(415819/500000)), ((141219/250000),(813127/1000000)), ((67999/200000),(160731/250000)), ((5789/40000),(78149/200000)), ((21529/62500),(198269/400000)), ((26227/40000),(769711/1000000)), ((219091/250000),1), ((35809/250000),(240561/687500)), ((45591/250000),(184499/500000)), ((425743/500000),1)]
def cutGroup11 : List Cut := [⟨16,7,true,(5789/40000)⟩, ⟨33,6,true,(67999/200000)⟩, ⟨34,13,true,(425743/500000)⟩, ⟨17,9,true,(26227/40000)⟩, ⟨20,6,false,(160731/250000)⟩, ⟨24,8,true,(21529/62500)⟩, ⟨24,9,false,(769711/1000000)⟩, ⟨25,7,false,(78149/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((312843/1000000),(55269/100000)), ((92947/500000),(186273/500000)), ((593119/1000000),(412481/500000)), ((454937/1000000),(773511/1000000)), ((593119/1000000),(412481/500000)), ((567441/1000000),(813127/1000000)), ((67999/200000),(160731/250000)), ((7487/50000),(78149/200000)), ((21529/62500),(198269/400000)), ((26227/40000),(769711/1000000)), ((219091/250000),1), ((5789/40000),(240561/687500)), ((92947/500000),(365281/1000000)), ((425743/500000),1)]
def cutGroup12 : List Cut := [⟨37,7,true,(7487/50000)⟩, ⟨26,12,false,(365281/1000000)⟩, ⟨27,2,true,(593119/1000000)⟩, ⟨27,4,false,(412481/500000)⟩, ⟨28,11,true,(5789/40000)⟩, ⟨29,5,true,(567441/1000000)⟩, ⟨29,12,true,(92947/500000)⟩, ⟨30,1,true,(92947/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨31,3,true,(228471/500000)⟩, ⟨32,0,false,(549071/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state87, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : splitBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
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
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  exact coordinate_bounds p hbox hs hstate87


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-12618202541/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((5781812099/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((46447359/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-132251441369/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-13924347187/85937500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-4664480611/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-588343748473/2000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,7) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((68433997/1600000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-29316941063/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-10593258391/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,1,7) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((15544918637/275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1579919297593/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-182898686987/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1299714611/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1414352546071/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,7,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-1451068709/687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((122078539/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩]) ht17 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (3,9,7) false) := by
    apply Bracket.fact_intro (3,9,7) false
    change sarea (W 3) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (3,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (3,9,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,9,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (0,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
          [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((681154016917/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (3,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨157, false, (445039447833/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨145, false, (261858238019/500000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨139, false, (564120153679/1000000000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨358, false, (406881/1000000)⟩, ⟨135, false, (412481/500000)⟩, ⟨349, false, (28874960679/40000000000)⟩, ⟨345, false, (406881/1000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨279, false, (619557/2000000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨128, false, (3998594404313/5500000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨245, false, (12560555881/20000000000)⟩, ⟨239, false, (159767/250000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨57, false, (320568493753/2000000000000)⟩, ⟨49, false, (330184930247/500000000000)⟩, ⟨45, false, (601689145219/1000000000000)⟩, ⟨39, false, (681154016917/1000000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨35, false, (412481/500000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨25, false, (9702414149/15625000000)⟩, ⟨24, false, (7908565303/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (4823647475591/11000000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (45955910219/400000000000)⟩, ⟨456, true, (18484047659/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (194893/2000000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (265234243359/1000000000000)⟩, ⟨134, true, (238141761981/500000000000)⟩, ⟨345, true, (87519/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (29692653703/85937500000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (588343748473/2000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (263137519773/500000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨78, true, (13924347187/85937500000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (5646365434511/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (398310854781/1000000000000)⟩, ⟨29, true, (39571534621/250000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (2143669537/12500000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (169815069753/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (146742280799/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((146742280799/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (1,7,9) true (396010859463/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 9 true
              [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12])] ((396010859463/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,7,9) false (2200470891/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 9 false
              [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12])] ((2200470891/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,7) true (445039447833/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 true
              [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8])] ((445039447833/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (472922185219/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((472922185219/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (261858238019/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((261858238019/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (15107725629/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((15107725629/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (564120153679/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((564120153679/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (5922205991901/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((5922205991901/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (1434015881/3200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((1434015881/3200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (406881/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((406881/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (412481/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((412481/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (28874960679/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((28874960679/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (406881/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((406881/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (407053/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((407053/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (619557/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((619557/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (73684708227/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((73684708227/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (3998594404313/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((3998594404313/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,7) false (789947838007/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 false
              [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5])] ((789947838007/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (407053/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((407053/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (12560555881/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((12560555881/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (159767/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((159767/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (38433709287/171875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((38433709287/171875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (374283655579/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((374283655579/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,7) false (320568493753/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((320568493753/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (330184930247/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((330184930247/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (601689145219/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((601689145219/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (681154016917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((681154016917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (948074585841/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((948074585841/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (412481/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((412481/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (74054639121/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((74054639121/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (563252349533/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((563252349533/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (1133945423/3200000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((1133945423/3200000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (9702414149/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((9702414149/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (7908565303/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((7908565303/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (4823647475591/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-4823647475591/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,7) true (45955910219/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 7 false
              [(-1,[4, 9]), (1,[3, 4]), (1,[9]), (1,[8]), (-1,[]), (-1,[3, 8])] ((-45955910219/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,6) true (18484047659/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-18484047659/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,7) true (194893/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
              [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-194893/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (265234243359/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-265234243359/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (238141761981/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-238141761981/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (87519/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-87519/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,8) false (29692653703/85937500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 true
              [(1,[4, 11]), (-1,[1, 11]), (-1,[10]), (1,[1])] ((-29692653703/85937500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,7) true (588343748473/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
              [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-588343748473/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (263137519773/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-263137519773/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,7,8) false (13924347187/85937500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
              [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-13924347187/85937500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (5646365434511/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-5646365434511/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (398310854781/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-398310854781/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (39571534621/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-39571534621/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (2143669537/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-2143669537/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (169815069753/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-169815069753/500000000000))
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
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨2,0,4,5,6⟩
def clause : Clause := [[(-1,[24, 256]), (-1,[25, 246]), (1,[26, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(1,[145, 178]), (-1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (1,[378, 179]), (-1,[379, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (1,[146, 38]), (-1,[136, 48]), (-1,[346, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (1,[156, 38]), (-1,[136, 58]), (-1,[356, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 8 3 1 6 7
def clause : Clause := [[(-1,[136, 78]), (1,[167, 38]), (-1,[367, 18]), (-1,[137, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (1,[169, 38]), (-1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 2 9 4 1 7 8
def clause : Clause := [[(-1,[147, 289]), (1,[178, 249]), (-1,[478, 129]), (-1,[148, 279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(1,[46, 138]), (-1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (-1,[689, 13]), (-1,[89, 136]), (1,[69, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (-1,[578, 14]), (1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 8 0 2 1 9
def clause : Clause := [[(-1,[12, 689]), (-1,[129, 68]), (-1,[19, 268]), (1,[29, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(1,[137]), (-1,[379]), (-1,[139]), (1,[179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (1,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(1,[134, 178]), (-1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 8 3 4 1 7
def clause : Clause := [[(1,[134, 78]), (-1,[147, 38]), (-1,[137, 48]), (-1,[347, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C113

namespace C114
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C114

namespace C115
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨2,3,4,7,8⟩
def clause : Clause := [[(1,[234, 278]), (-1,[237, 248]), (-1,[238, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(-1,[136, 389]), (-1,[138, 369]), (1,[139, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(1,[27, 578]), (-1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 7 9 0 1 6 8
def clause : Clause := [[(-1,[16, 789]), (1,[168, 79]), (-1,[68, 179]), (-1,[18, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(1,[346, 169]), (-1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨7,1,6,8,9⟩
def clause : Clause := [[(-1,[167, 789]), (-1,[178, 679]), (1,[179, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 2 6 3 4 1 8
def clause : Clause := [[(1,[134, 268]), (-1,[148, 236]), (-1,[138, 246]), (-1,[348, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (1,[347, 289]), (-1,[247, 389]), (-1,[237, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.supportPent (5,4,8,7,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C141

namespace C142
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨7,5,6,8,9⟩
def clause : Clause := [[(-1,[567, 789]), (-1,[578, 679]), (1,[579, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 3 6 0 2 1 7
def clause : Clause := [[(-1,[12, 367]), (1,[127, 36]), (-1,[17, 236]), (-1,[27, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 4 5 2 3 8 9
def clause : Clause := [[(1,[238, 459]), (-1,[389, 245]), (1,[289, 345]), (-1,[239, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 1 6 3 4 5 8
def clause : Clause := [[(-1,[345, 168]), (-1,[458, 136]), (1,[358, 146]), (-1,[348, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(-1,[457, 679]), (1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 2 8 3 4 6 9
def clause : Clause := [[(1,[346, 289]), (-1,[469, 238]), (-1,[369, 248]), (-1,[349, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 4 5 0 7 8 9
def clause : Clause := [[(-1,[78, 459]), (-1,[789, 45]), (1,[89, 457]), (-1,[79, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C71.terms (by simpa [C71.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C72.terms (by
      have h := p.upper_area.1
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C73.terms (by
      have h := p.upper_area.2
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,7,9) false (by decide +kernel) (by decide +kernel),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [98, 88, 69], ⟨25, true, (357493/1000000)⟩⟩, ⟨.polynomial 1, [83, 82, 36], ⟨89, true, (87007/250000)⟩⟩, ⟨.polynomial 2, [76, 72, 54], ⟨245, true, (20867/62500)⟩⟩, ⟨.polynomial 3, [65, 56, 47], ⟨349, true, (225617/500000)⟩⟩, ⟨.polynomial 4, [10, 57, 39], ⟨378, false, (90843/250000)⟩⟩, ⟨.polynomial 5, [56, 53, 48], ⟨145, true, (300889/1000000)⟩⟩, ⟨.polynomial 6, [107, 96, 105, 100, 39], ⟨13, true, (29467/250000)⟩⟩, ⟨.polynomial 7, [6, 91, 106, 93, 37], ⟨15, true, (28287/250000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (28287/250000)⟩, ⟨13, true, (29467/250000)⟩, ⟨145, true, (300889/1000000)⟩, ⟨378, false, (90843/250000)⟩, ⟨349, true, (225617/500000)⟩, ⟨245, true, (20867/62500)⟩, ⟨89, true, (87007/250000)⟩, ⟨25, true, (357493/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [107, 6, 105, 92, 38], ⟨18, true, (9843/62500)⟩⟩, ⟨.polynomial 9, [109, 79, 8, 83, 29], ⟨26, true, (103231/1000000)⟩⟩, ⟨.polynomial 10, [84, 77, 81, 80, 30], ⟨269, true, (36021/250000)⟩⟩, ⟨.polynomial 11, [85, 76, 83, 0, 30], ⟨268, true, (95739/1000000)⟩⟩, ⟨.polynomial 12, [90, 73, 89, 74, 7], ⟨234, true, (139289/1000000)⟩⟩, ⟨.polynomial 13, [76, 68, 75, 71, 22], ⟨346, true, (76943/500000)⟩⟩, ⟨.polynomial 14, [74, 69, 73, 72, 23], ⟨356, true, (20531/125000)⟩⟩, ⟨.polynomial 15, [78, 65, 76, 9, 28], ⟨148, true, (44409/250000)⟩⟩]
def state1 : List Endpoint := [⟨148, true, (44409/250000)⟩, ⟨356, true, (20531/125000)⟩, ⟨346, true, (76943/500000)⟩, ⟨234, true, (139289/1000000)⟩, ⟨268, true, (95739/1000000)⟩, ⟨269, true, (36021/250000)⟩, ⟨26, true, (103231/1000000)⟩, ⟨18, true, (9843/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [77, 65, 12, 66, 29], ⟨489, true, (62197/500000)⟩⟩, ⟨.polynomial 17, [111, 86, 105, 97, 50], ⟨357, true, (5829/40000)⟩⟩, ⟨.polynomial 18, [106, 86, 105, 87, 51], ⟨578, true, (1029/8000)⟩⟩, ⟨.polynomial 19, [11, 1, 107, 79, 48], ⟨157, true, (98223/1000000)⟩⟩, ⟨.polynomial 20, [119, 67, 104, 95, 36], ⟨14, true, (203273/1000000)⟩⟩, ⟨.polynomial 21, [14, 62, 105, 81, 28], ⟨15, true, (133843/1000000)⟩⟩, ⟨.polynomial 22, [70, 64, 6, 2, 27], ⟨178, true, (22237/200000)⟩⟩, ⟨.polynomial 23, [115, 58, 105, 76, 18], ⟨79, true, (903/8000)⟩⟩]
def state2 : List Endpoint := [⟨79, true, (903/8000)⟩, ⟨178, true, (22237/200000)⟩, ⟨15, true, (133843/1000000)⟩, ⟨14, true, (203273/1000000)⟩, ⟨157, true, (98223/1000000)⟩, ⟨578, true, (1029/8000)⟩, ⟨357, true, (5829/40000)⟩, ⟨489, true, (62197/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81, 59, 77, 1, 19], ⟨179, true, (49931/500000)⟩⟩, ⟨.polynomial 25, [116, 75, 112, 86, 35], ⟨48, true, (36219/200000)⟩⟩, ⟨.polynomial 26, [103, 9, 91, 87, 32], ⟨248, true, (138541/1000000)⟩⟩, ⟨.polynomial 27, [123, 74, 111, 98, 52], ⟨129, true, (16461/100000)⟩⟩, ⟨.polynomial 28, [104, 63, 93, 81, 34], ⟨279, true, (164713/1000000)⟩⟩, ⟨.polynomial 28, [105, 64, 94, 82, 44], ⟨389, true, (73027/250000)⟩⟩, ⟨.polynomial 29, [101, 65, 1, 13, 44], ⟨479, true, (104447/1000000)⟩⟩, ⟨.polynomial 30, [28, 114, 101, 5, 105, 118, 62], ⟨456, true, (93379/500000)⟩⟩]
def state3 : List Endpoint := [⟨456, true, (93379/500000)⟩, ⟨479, true, (104447/1000000)⟩, ⟨389, true, (73027/250000)⟩, ⟨279, true, (164713/1000000)⟩, ⟨129, true, (16461/100000)⟩, ⟨248, true, (138541/1000000)⟩, ⟨48, true, (36219/200000)⟩, ⟨179, true, (49931/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [95, 115, 90, 6, 18, 23, 60], ⟨146, true, (198103/1000000)⟩⟩, ⟨.polynomial 32, [93, 116, 91, 120, 18, 24, 61], ⟨156, true, (40071/125000)⟩⟩, ⟨.polynomial 33, [92, 116, 89, 25, 91, 117, 62], ⟨167, true, (129163/1000000)⟩⟩, ⟨.polynomial 34, [93, 33, 89, 26, 91, 118, 63], ⟨169, true, (169303/1000000)⟩⟩, ⟨.polynomial 35, [84, 101, 81, 8, 20, 7, 55], ⟨178, true, (134023/1000000)⟩⟩, ⟨.polynomial 36, [83, 30, 120, 100, 11, 95, 45], ⟨46, true, (26783/200000)⟩⟩, ⟨.polynomial 37, [121, 94, 74, 31, 36, 96, 46], ⟨69, true, (84697/500000)⟩⟩, ⟨.polynomial 38, [113, 92, 105, 35, 112, 93, 60], ⟨467, true, (15251/125000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (15251/125000)⟩, ⟨69, true, (84697/500000)⟩, ⟨46, true, (26783/200000)⟩, ⟨178, true, (134023/1000000)⟩, ⟨169, true, (169303/1000000)⟩, ⟨167, true, (129163/1000000)⟩, ⟨156, true, (40071/125000)⟩, ⟨146, true, (198103/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨467, true, (15251/125000)⟩, ⟨69, true, (84697/500000)⟩, ⟨46, true, (26783/200000)⟩, ⟨178, true, (134023/1000000)⟩, ⟨169, true, (169303/1000000)⟩, ⟨167, true, (129163/1000000)⟩, ⟨156, true, (40071/125000)⟩, ⟨146, true, (198103/1000000)⟩, ⟨456, true, (93379/500000)⟩, ⟨479, true, (104447/1000000)⟩, ⟨389, true, (73027/250000)⟩, ⟨279, true, (164713/1000000)⟩, ⟨129, true, (16461/100000)⟩, ⟨248, true, (138541/1000000)⟩, ⟨48, true, (36219/200000)⟩, ⟨179, true, (49931/500000)⟩, ⟨79, true, (903/8000)⟩, ⟨15, true, (133843/1000000)⟩, ⟨14, true, (203273/1000000)⟩, ⟨157, true, (98223/1000000)⟩, ⟨578, true, (1029/8000)⟩, ⟨148, true, (44409/250000)⟩, ⟨356, true, (20531/125000)⟩, ⟨346, true, (76943/500000)⟩, ⟨234, true, (139289/1000000)⟩, ⟨268, true, (95739/1000000)⟩, ⟨269, true, (36021/250000)⟩, ⟨26, true, (103231/1000000)⟩, ⟨18, true, (9843/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨25, true, (357493/1000000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨157, false, (445039447833/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨145, false, (261858238019/500000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨135, false, (412481/500000)⟩, ⟨349, false, (28874960679/40000000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨128, false, (3998594404313/5500000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨245, false, (12560555881/20000000000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨57, false, (320568493753/2000000000000)⟩, ⟨49, false, (330184930247/500000000000)⟩, ⟨45, false, (601689145219/1000000000000)⟩, ⟨39, false, (681154016917/1000000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨35, false, (412481/500000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨25, false, (9702414149/15625000000)⟩, ⟨24, false, (7908565303/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (45955910219/400000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (265234243359/1000000000000)⟩, ⟨134, true, (238141761981/500000000000)⟩, ⟨345, true, (87519/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (588343748473/2000000000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (263137519773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (5646365434511/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (398310854781/1000000000000)⟩, ⟨29, true, (39571534621/250000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 35, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 88, 89, 90, 91, 93, 94, 95, 98, 100, 101, 102, 103, 104, 105, 106, 109, 110, 111, 113, 114, 115, 117, 118, 119, 123, 124, 125, 127, 128, 129, 131, 133, 134, 135, 136, 139, 141] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [30, 68, 83, 18, 96, 88, 36], ⟨27, true, (193033/1000000)⟩⟩, ⟨.polynomial 40, [98, 69, 67, 19, 97, 8, 37], ⟨67, true, (120819/1000000)⟩⟩, ⟨.polynomial 41, [98, 23, 22, 20, 97, 70, 38], ⟨78, true, (172619/1000000)⟩⟩, ⟨.polynomial 42, [64, 82, 13, 71, 75, 24, 38], ⟨378, true, (46509/250000)⟩⟩, ⟨.polynomial 43, [65, 11, 66, 72, 67, 25, 39], ⟨678, true, (64377/500000)⟩⟩, ⟨.polynomial 44, [108, 14, 98, 91, 107, 73, 48], ⟨47, true, (140577/1000000)⟩⟩, ⟨.polynomial 45, [109, 68, 18, 98, 99, 31, 62], ⟨168, true, (67733/500000)⟩⟩, ⟨.polynomial 46, [6, 103, 90], ⟨25, true, (379033/1000000)⟩⟩]
def state5 : List Endpoint := [⟨25, true, (379033/1000000)⟩, ⟨168, true, (67733/500000)⟩, ⟨47, true, (140577/1000000)⟩, ⟨678, true, (64377/500000)⟩, ⟨378, true, (46509/250000)⟩, ⟨78, true, (172619/1000000)⟩, ⟨67, true, (120819/1000000)⟩, ⟨27, true, (193033/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [35, 100, 33], ⟨28, true, (29197/100000)⟩⟩, ⟨.polynomial 48, [108, 7, 83], ⟨37, true, (306819/1000000)⟩⟩, ⟨.polynomial 49, [109, 11, 83], ⟨39, true, (177697/500000)⟩⟩, ⟨.polynomial 50, [5, 107, 82], ⟨45, true, (174233/500000)⟩⟩, ⟨.polynomial 51, [108, 10, 78], ⟨56, true, (306819/1000000)⟩⟩, ⟨.polynomial 52, [10, 29, 74], ⟨89, true, (189247/500000)⟩⟩, ⟨.polynomial 53, [105, 98, 36], ⟨235, true, (43781/125000)⟩⟩, ⟨.polynomial 54, [106, 41, 88], ⟨239, true, (82521/250000)⟩⟩]
def state6 : List Endpoint := [⟨239, true, (82521/250000)⟩, ⟨235, true, (43781/125000)⟩, ⟨89, true, (189247/500000)⟩, ⟨56, true, (306819/1000000)⟩, ⟨45, true, (174233/500000)⟩, ⟨39, true, (177697/500000)⟩, ⟨37, true, (306819/1000000)⟩, ⟨28, true, (29197/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 55, [103, 100, 24], ⟨245, true, (186379/500000)⟩⟩, ⟨.polynomial 56, [104, 99, 17], ⟨247, true, (38501/125000)⟩⟩, ⟨.polynomial 57, [101, 29, 82], ⟨259, true, (350713/1000000)⟩⟩, ⟨.polynomial 58, [101, 44, 14], ⟨278, true, (317493/1000000)⟩⟩, ⟨.polynomial 59, [98, 92, 29], ⟨349, true, (462681/1000000)⟩⟩, ⟨.polynomial 60, [96, 95, 26], ⟨137, true, (315163/1000000)⟩⟩, ⟨.polynomial 61, [97, 95, 26], ⟨139, true, (355303/1000000)⟩⟩, ⟨.polynomial 62, [62, 95, 55], ⟨139, false, (34571/62500)⟩⟩]
def state7 : List Endpoint := [⟨139, false, (34571/62500)⟩, ⟨139, true, (355303/1000000)⟩, ⟨137, true, (315163/1000000)⟩, ⟨349, true, (462681/1000000)⟩, ⟨278, true, (317493/1000000)⟩, ⟨259, true, (350713/1000000)⟩, ⟨247, true, (38501/125000)⟩, ⟨245, true, (186379/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 63, [20, 96, 85], ⟨389, true, (93009/250000)⟩⟩, ⟨.polynomial 64, [96, 93, 44], ⟨145, true, (4783/15625)⟩⟩, ⟨.polynomial 65, [94, 35, 41], ⟨149, true, (297309/1000000)⟩⟩, ⟨.polynomial 66, [27, 36, 90], ⟨469, true, (63891/200000)⟩⟩, ⟨.polynomial 67, [31, 43, 89], ⟨189, true, (65377/200000)⟩⟩, ⟨.polynomial 68, [24, 92, 90], ⟨689, true, (157377/500000)⟩⟩, ⟨.polynomial 69, [120, 69], ⟨123, true, (78391/500000)⟩⟩, ⟨.polynomial 70, [9, 69], ⟨178, true, (149299/1000000)⟩⟩]
def state8 : List Endpoint := [⟨178, true, (149299/1000000)⟩, ⟨123, true, (78391/500000)⟩, ⟨689, true, (157377/500000)⟩, ⟨189, true, (65377/200000)⟩, ⟨469, true, (63891/200000)⟩, ⟨149, true, (297309/1000000)⟩, ⟨145, true, (4783/15625)⟩, ⟨389, true, (93009/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 71, [49], ⟨13, true, (133843/1000000)⟩⟩, ⟨.polynomial 72, [7], ⟨134, false, (10842/15625)⟩⟩, ⟨.polynomial 73, [110], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [95, 122, 37, 62, 133, 124, 112], ⟨368, true, (6017/50000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [95, 119, 132, 35, 136, 21], ⟨357, true, (39099/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [96, 120, 133, 36, 51, 50, 107], ⟨478, true, (56507/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [95, 63, 130, 65, 26, 21, 108], ⟨456, true, (7663/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [96, 64, 131, 66, 33, 21, 1], ⟨467, true, (153583/1000000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (153583/1000000)⟩, ⟨456, true, (7663/40000)⟩, ⟨478, true, (56507/500000)⟩, ⟨357, true, (39099/250000)⟩, ⟨368, true, (6017/50000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (10842/15625)⟩, ⟨13, true, (133843/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [95, 3, 136, 30, 57, 116], ⟨157, true, (10361/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [95, 5, 133, 140, 59, 120, 62], ⟨146, true, (62311/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [96, 6, 134, 141, 136, 20, 10], ⟨167, true, (153093/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [97, 7, 135, 142, 136, 20, 14], ⟨169, true, (2501/12500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [96, 115, 140, 38, 137, 17, 111], ⟨179, true, (62289/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [92, 6, 129, 132, 148, 63, 62], ⟨16, true, (115377/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [93, 7, 130, 133, 131, 27], ⟨269, true, (154703/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [93, 19, 0, 134, 60, 128], ⟨268, true, (52803/500000)⟩⟩]
def state10 : List Endpoint := [⟨268, true, (52803/500000)⟩, ⟨269, true, (154703/1000000)⟩, ⟨16, true, (115377/1000000)⟩, ⟨179, true, (62289/500000)⟩, ⟨169, true, (2501/12500)⟩, ⟨167, true, (153093/1000000)⟩, ⟨146, true, (62311/250000)⟩, ⟨157, true, (10361/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨268, true, (52803/500000)⟩, ⟨269, true, (154703/1000000)⟩, ⟨16, true, (115377/1000000)⟩, ⟨179, true, (62289/500000)⟩, ⟨169, true, (2501/12500)⟩, ⟨167, true, (153093/1000000)⟩, ⟨146, true, (62311/250000)⟩, ⟨157, true, (10361/100000)⟩, ⟨467, true, (153583/1000000)⟩, ⟨478, true, (56507/500000)⟩, ⟨357, true, (39099/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (10842/15625)⟩, ⟨13, true, (133843/1000000)⟩, ⟨178, true, (149299/1000000)⟩, ⟨123, true, (78391/500000)⟩, ⟨689, true, (157377/500000)⟩, ⟨469, true, (63891/200000)⟩, ⟨145, true, (4783/15625)⟩, ⟨389, true, (93009/250000)⟩, ⟨139, false, (34571/62500)⟩, ⟨137, true, (315163/1000000)⟩, ⟨349, true, (462681/1000000)⟩, ⟨278, true, (317493/1000000)⟩, ⟨247, true, (38501/125000)⟩, ⟨245, true, (186379/500000)⟩, ⟨239, true, (82521/250000)⟩, ⟨89, true, (189247/500000)⟩, ⟨56, true, (306819/1000000)⟩, ⟨39, true, (177697/500000)⟩, ⟨28, true, (29197/100000)⟩, ⟨25, true, (379033/1000000)⟩, ⟨168, true, (67733/500000)⟩, ⟨47, true, (140577/1000000)⟩, ⟨46, true, (26783/200000)⟩, ⟨156, true, (40071/125000)⟩, ⟨479, true, (104447/1000000)⟩, ⟨279, true, (164713/1000000)⟩, ⟨129, true, (16461/100000)⟩, ⟨248, true, (138541/1000000)⟩, ⟨48, true, (36219/200000)⟩, ⟨15, true, (133843/1000000)⟩, ⟨14, true, (203273/1000000)⟩, ⟨148, true, (44409/250000)⟩, ⟨356, true, (20531/125000)⟩, ⟨346, true, (76943/500000)⟩, ⟨234, true, (139289/1000000)⟩, ⟨18, true, (9843/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨157, false, (445039447833/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨145, false, (261858238019/500000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨135, false, (412481/500000)⟩, ⟨349, false, (28874960679/40000000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨128, false, (3998594404313/5500000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨57, false, (320568493753/2000000000000)⟩, ⟨49, false, (330184930247/500000000000)⟩, ⟨39, false, (681154016917/1000000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨35, false, (412481/500000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨25, false, (9702414149/15625000000)⟩, ⟨24, false, (7908565303/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (265234243359/1000000000000)⟩, ⟨134, true, (238141761981/500000000000)⟩, ⟨345, true, (87519/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (263137519773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (5646365434511/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (398310854781/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 26, 27, 28, 30, 31, 32, 34, 35, 37, 39, 40, 41, 42, 50, 54, 57, 59, 60, 61, 62, 65, 66, 69, 70, 71, 72, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 143, 144, 148, 149, 151, 152] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 17, 1, 100, 102, 91, 19], ⟨368, true, (999/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [65, 37, 38, 25, 103, 92, 20], ⟨378, true, (19857/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [62, 18, 3, 2, 27, 87, 86], ⟨456, true, (201161/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [63, 80, 40, 26, 28, 88, 87], ⟨457, true, (62479/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 10, 93, 49, 15, 58], ⟨456, false, (375321/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [63, 40, 94, 49, 114, 18], ⟨36, true, (26221/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [64, 13, 27, 16, 118, 37, 117], ⟨27, true, (101137/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,4, true⟩, [65, 14, 28, 17, 18, 19], ⟨347, false, (229277/500000)⟩⟩]
def state11 : List Endpoint := [⟨347, false, (229277/500000)⟩, ⟨27, true, (101137/500000)⟩, ⟨36, true, (26221/250000)⟩, ⟨456, false, (375321/1000000)⟩, ⟨457, true, (62479/500000)⟩, ⟨456, true, (201161/1000000)⟩, ⟨378, true, (19857/100000)⟩, ⟨368, true, (999/8000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [65, 13, 96, 97, 79, 49, 75], ⟨56, false, (488043/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [66, 14, 97, 98, 99, 19], ⟨356, true, (176481/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [67, 15, 98, 99, 22, 93], ⟨146, false, (48323/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [68, 16, 99, 100, 102, 54, 20], ⟨468, true, (114717/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [69, 17, 100, 101, 70, 64], ⟨156, false, (105747/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,8, false⟩, [70, 18, 101, 102, 69, 27], ⟨168, false, (283939/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,9, false⟩, [71, 19, 102, 103, 34, 64], ⟨169, false, (72929/200000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [71, 47, 14, 104, 127, 126, 45], ⟨26, true, (12737/100000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (12737/100000)⟩, ⟨169, false, (72929/200000)⟩, ⟨168, false, (283939/1000000)⟩, ⟨156, false, (105747/200000)⟩, ⟨468, true, (114717/1000000)⟩, ⟨146, false, (48323/125000)⟩, ⟨356, true, (176481/1000000)⟩, ⟨56, false, (488043/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [36, 20, 103, 105, 109, 38], ⟨346, true, (15787/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,9, true⟩, [37, 21, 104, 106, 76, 70], ⟨469, false, (558647/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 8,9, true⟩, [38, 22, 105, 107, 73, 67], ⟨689, false, (237341/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,3, true⟩, [74, 96, 105, 17, 89, 88], ⟨37, false, (523489/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [75, 97, 106, 18, 49, 47], ⟨79, true, (24847/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [76, 98, 107, 19, 67, 60, 85], ⟨247, false, (122861/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [77, 99, 108, 20, 124, 82], ⟨278, false, (130683/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [78, 100, 109, 21, 49, 118], ⟨279, true, (173361/1000000)⟩⟩]
def state13 : List Endpoint := [⟨279, true, (173361/1000000)⟩, ⟨278, false, (130683/250000)⟩, ⟨247, false, (122861/250000)⟩, ⟨79, true, (24847/200000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨689, false, (237341/500000)⟩, ⟨469, false, (558647/1000000)⟩, ⟨346, true, (15787/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [78, 31, 107, 20, 58, 52, 26], ⟨67, true, (1913/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [79, 32, 108, 21, 65, 132, 72], ⟨78, true, (225343/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [79, 29, 62, 109, 14, 58, 42], ⟨678, true, (39659/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 105, 63, 35, 69, 29, 133], ⟨17, true, (115541/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [15, 33, 109, 35, 118, 18], ⟨357, true, (156651/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [78, 106, 32, 43, 47, 114, 113], ⟨457, true, (25353/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [11, 107, 108, 3, 62, 79], ⟨178, false, (33043/100000)⟩⟩, ⟨.polynomial 0, [24, 139, 128], ⟨25, true, (194137/500000)⟩⟩]
def state14 : List Endpoint := [⟨25, true, (194137/500000)⟩, ⟨178, false, (33043/100000)⟩, ⟨457, true, (25353/200000)⟩, ⟨357, true, (156651/1000000)⟩, ⟨17, true, (115541/1000000)⟩, ⟨678, true, (39659/250000)⟩, ⟨78, true, (225343/1000000)⟩, ⟨67, true, (1913/12500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨25, true, (194137/500000)⟩, ⟨178, false, (33043/100000)⟩, ⟨457, true, (25353/200000)⟩, ⟨357, true, (156651/1000000)⟩, ⟨17, true, (115541/1000000)⟩, ⟨678, true, (39659/250000)⟩, ⟨78, true, (225343/1000000)⟩, ⟨67, true, (1913/12500)⟩, ⟨279, true, (173361/1000000)⟩, ⟨278, false, (130683/250000)⟩, ⟨247, false, (122861/250000)⟩, ⟨79, true, (24847/200000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨346, true, (15787/100000)⟩, ⟨26, true, (12737/100000)⟩, ⟨169, false, (72929/200000)⟩, ⟨168, false, (283939/1000000)⟩, ⟨146, false, (48323/125000)⟩, ⟨356, true, (176481/1000000)⟩, ⟨56, false, (488043/1000000)⟩, ⟨347, false, (229277/500000)⟩, ⟨27, true, (101137/500000)⟩, ⟨36, true, (26221/250000)⟩, ⟨456, false, (375321/1000000)⟩, ⟨456, true, (201161/1000000)⟩, ⟨368, true, (999/8000)⟩, ⟨268, true, (52803/500000)⟩, ⟨269, true, (154703/1000000)⟩, ⟨16, true, (115377/1000000)⟩, ⟨179, true, (62289/500000)⟩, ⟨169, true, (2501/12500)⟩, ⟨167, true, (153093/1000000)⟩, ⟨146, true, (62311/250000)⟩, ⟨157, true, (10361/100000)⟩, ⟨467, true, (153583/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (10842/15625)⟩, ⟨13, true, (133843/1000000)⟩, ⟨123, true, (78391/500000)⟩, ⟨139, false, (34571/62500)⟩, ⟨349, true, (462681/1000000)⟩, ⟨168, true, (67733/500000)⟩, ⟨47, true, (140577/1000000)⟩, ⟨479, true, (104447/1000000)⟩, ⟨129, true, (16461/100000)⟩, ⟨15, true, (133843/1000000)⟩, ⟨234, true, (139289/1000000)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨157, false, (445039447833/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨135, false, (412481/500000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨128, false, (3998594404313/5500000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨57, false, (320568493753/2000000000000)⟩, ⟨49, false, (330184930247/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨35, false, (412481/500000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨25, false, (9702414149/15625000000)⟩, ⟨24, false, (7908565303/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (265234243359/1000000000000)⟩, ⟨345, true, (87519/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (263137519773/500000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (5646365434511/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (398310854781/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 47, 52, 54, 64, 65, 68, 70, 73, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [14, 100, 26], ⟨28, true, (40747/125000)⟩⟩, ⟨.polynomial 75, [23, 8, 85], ⟨37, true, (87731/250000)⟩⟩, ⟨.polynomial 76, [24, 102, 27], ⟨38, true, (322759/1000000)⟩⟩, ⟨.polynomial 77, [45, 106, 5], ⟨45, true, (180171/500000)⟩⟩, ⟨.polynomial 78, [107, 11, 81], ⟨56, true, (2119/6250)⟩⟩, ⟨.polynomial 1, [11, 16, 78], ⟨89, true, (221289/500000)⟩⟩, ⟨.polynomial 79, [105, 99, 24], ⟨235, true, (362481/1000000)⟩⟩, ⟨.polynomial 80, [106, 34, 90], ⟨239, true, (340703/1000000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (340703/1000000)⟩, ⟨235, true, (362481/1000000)⟩, ⟨89, true, (221289/500000)⟩, ⟨56, true, (2119/6250)⟩, ⟨45, true, (180171/500000)⟩, ⟨38, true, (322759/1000000)⟩, ⟨37, true, (87731/250000)⟩, ⟨28, true, (40747/125000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 2, [103, 101, 32], ⟨245, true, (387161/1000000)⟩⟩, ⟨.polynomial 81, [104, 100, 43], ⟨247, true, (339583/1000000)⟩⟩, ⟨.polynomial 82, [23, 95, 42], ⟨134, true, (250057/500000)⟩⟩, ⟨.polynomial 83, [96, 95, 42], ⟨137, true, (339093/1000000)⟩⟩, ⟨.polynomial 84, [97, 37, 53], ⟨138, true, (353341/1000000)⟩⟩, ⟨.polynomial 85, [98, 96, 43], ⟨139, true, (2413/6250)⟩⟩, ⟨.polynomial 5, [16, 93, 47], ⟨145, true, (2587/8000)⟩⟩, ⟨.polynomial 86, [94, 58, 44], ⟨149, true, (12881/40000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (12881/40000)⟩, ⟨145, true, (2587/8000)⟩, ⟨139, true, (2413/6250)⟩, ⟨138, true, (353341/1000000)⟩, ⟨137, true, (339093/1000000)⟩, ⟨134, true, (250057/500000)⟩, ⟨247, true, (339583/1000000)⟩, ⟨245, true, (387161/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 87, [50, 59, 90], ⟨469, true, (35103/100000)⟩⟩, ⟨.polynomial 88, [50, 94, 48], ⟨156, true, (349703/1000000)⟩⟩, ⟨.polynomial 89, [23, 92, 91], ⟨689, true, (86159/250000)⟩⟩, ⟨.polynomial 8, [125, 13, 18, 120, 87], ⟨18, true, (96517/500000)⟩⟩, ⟨.polynomial 90, [126, 110, 19, 64, 79], ⟨29, true, (162583/1000000)⟩⟩, ⟨.polynomial 91, [116, 29, 115, 112, 31], ⟨269, true, (164137/1000000)⟩⟩, ⟨.polynomial 92, [126, 107, 59, 40, 78], ⟨36, true, (26717/250000)⟩⟩, ⟨.polynomial 93, [112, 10, 110, 109, 59], ⟨358, true, (182147/1000000)⟩⟩]
def state17 : List Endpoint := [⟨358, true, (182147/1000000)⟩, ⟨36, true, (26717/250000)⟩, ⟨269, true, (164137/1000000)⟩, ⟨29, true, (162583/1000000)⟩, ⟨18, true, (96517/500000)⟩, ⟨689, true, (86159/250000)⟩, ⟨156, true, (349703/1000000)⟩, ⟨469, true, (35103/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 94, [13, 107, 64, 109, 63], ⟨346, true, (40469/250000)⟩⟩, ⟨.polynomial 14, [111, 109, 28, 110, 80], ⟨356, true, (88267/500000)⟩⟩, ⟨.polynomial 95, [131, 107, 22, 113, 61], ⟨48, true, (23057/100000)⟩⟩, ⟨.polynomial 96, [73, 108, 18, 114, 62], ⟨248, true, (159999/1000000)⟩⟩, ⟨.polynomial 15, [17, 109, 115, 13, 63], ⟨148, true, (62569/250000)⟩⟩, ⟨.polynomial 16, [116, 109, 69, 110, 64], ⟨489, true, (168883/1000000)⟩⟩, ⟨.polynomial 17, [134, 122, 133, 23, 101], ⟨357, true, (39557/250000)⟩⟩, ⟨.polynomial 19, [76, 0, 134, 117, 98], ⟨157, true, (103907/1000000)⟩⟩]
def state18 : List Endpoint := [⟨157, true, (103907/1000000)⟩, ⟨357, true, (39557/250000)⟩, ⟨489, true, (168883/1000000)⟩, ⟨148, true, (62569/250000)⟩, ⟨248, true, (159999/1000000)⟩, ⟨48, true, (23057/100000)⟩, ⟨356, true, (88267/500000)⟩, ⟨346, true, (40469/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 97, [136, 109, 135, 6, 51], ⟨357, true, (82943/500000)⟩⟩, ⟨.polynomial 98, [139, 19, 134, 71, 91], ⟨13, true, (17129/125000)⟩⟩, ⟨.polynomial 20, [140, 18, 135, 130, 92], ⟨14, true, (214133/1000000)⟩⟩, ⟨.polynomial 21, [1, 113, 136, 121, 74], ⟨15, true, (139723/1000000)⟩⟩, ⟨.polynomial 99, [24, 7, 23, 115, 72], ⟨178, true, (169663/1000000)⟩⟩, ⟨.polynomial 100, [132, 19, 130, 69, 60], ⟨126, true, (148411/1000000)⟩⟩, ⟨.polynomial 23, [36, 111, 44, 120, 85], ⟨79, true, (147487/1000000)⟩⟩, ⟨.polynomial 101, [59, 88, 121, 118, 27], ⟨479, false, (15141/62500)⟩⟩]
def state19 : List Endpoint := [⟨479, false, (15141/62500)⟩, ⟨79, true, (147487/1000000)⟩, ⟨126, true, (148411/1000000)⟩, ⟨178, true, (169663/1000000)⟩, ⟨15, true, (139723/1000000)⟩, ⟨14, true, (214133/1000000)⟩, ⟨13, true, (17129/125000)⟩, ⟨357, true, (82943/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨479, false, (15141/62500)⟩, ⟨79, true, (147487/1000000)⟩, ⟨126, true, (148411/1000000)⟩, ⟨178, true, (169663/1000000)⟩, ⟨15, true, (139723/1000000)⟩, ⟨14, true, (214133/1000000)⟩, ⟨13, true, (17129/125000)⟩, ⟨357, true, (82943/500000)⟩, ⟨157, true, (103907/1000000)⟩, ⟨489, true, (168883/1000000)⟩, ⟨148, true, (62569/250000)⟩, ⟨248, true, (159999/1000000)⟩, ⟨48, true, (23057/100000)⟩, ⟨356, true, (88267/500000)⟩, ⟨346, true, (40469/250000)⟩, ⟨358, true, (182147/1000000)⟩, ⟨36, true, (26717/250000)⟩, ⟨269, true, (164137/1000000)⟩, ⟨29, true, (162583/1000000)⟩, ⟨18, true, (96517/500000)⟩, ⟨689, true, (86159/250000)⟩, ⟨469, true, (35103/100000)⟩, ⟨149, true, (12881/40000)⟩, ⟨139, true, (2413/6250)⟩, ⟨137, true, (339093/1000000)⟩, ⟨134, true, (250057/500000)⟩, ⟨247, true, (339583/1000000)⟩, ⟨245, true, (387161/1000000)⟩, ⟨239, true, (340703/1000000)⟩, ⟨89, true, (221289/500000)⟩, ⟨56, true, (2119/6250)⟩, ⟨38, true, (322759/1000000)⟩, ⟨37, true, (87731/250000)⟩, ⟨25, true, (194137/500000)⟩, ⟨178, false, (33043/100000)⟩, ⟨457, true, (25353/200000)⟩, ⟨17, true, (115541/1000000)⟩, ⟨67, true, (1913/12500)⟩, ⟨278, false, (130683/250000)⟩, ⟨247, false, (122861/250000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨26, true, (12737/100000)⟩, ⟨169, false, (72929/200000)⟩, ⟨168, false, (283939/1000000)⟩, ⟨146, false, (48323/125000)⟩, ⟨56, false, (488043/1000000)⟩, ⟨27, true, (101137/500000)⟩, ⟨368, true, (999/8000)⟩, ⟨16, true, (115377/1000000)⟩, ⟨146, true, (62311/250000)⟩, ⟨467, true, (153583/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (10842/15625)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨157, false, (445039447833/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨57, false, (320568493753/2000000000000)⟩, ⟨49, false, (330184930247/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨35, false, (412481/500000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨25, false, (9702414149/15625000000)⟩, ⟨24, false, (7908565303/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (265234243359/1000000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (5646365434511/11000000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 28, 29, 30, 31, 32, 34, 35, 37, 38, 40, 41, 42, 44, 47, 49, 50, 52, 54, 55, 56, 57, 59, 61, 65, 68, 72, 74, 75, 76, 79, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 146, 147] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [24, 78, 87, 3, 56], ⟨378, true, (119477/500000)⟩⟩, ⟨.polynomial 24, [25, 79, 88, 4, 55], ⟨179, true, (130209/1000000)⟩⟩, ⟨.polynomial 27, [20, 24, 106, 100, 72], ⟨129, true, (88509/500000)⟩⟩, ⟨.polynomial 28, [31, 81, 97, 90, 63], ⟨279, true, (87579/500000)⟩⟩, ⟨.polynomial 29, [102, 82, 0, 13, 67], ⟨479, true, (23123/200000)⟩⟩, ⟨.polynomial 102, [30, 108, 15, 21, 97, 53, 66], ⟨46, true, (155999/1000000)⟩⟩, ⟨.polynomial 30, [33, 109, 103, 18, 105, 111, 80], ⟨456, true, (205423/1000000)⟩⟩, ⟨.polynomial 103, [91, 38, 31, 19, 100, 26, 59], ⟨78, true, (5743/25000)⟩⟩]
def state20 : List Endpoint := [⟨78, true, (5743/25000)⟩, ⟨456, true, (205423/1000000)⟩, ⟨46, true, (155999/1000000)⟩, ⟨479, true, (23123/200000)⟩, ⟨279, true, (87579/500000)⟩, ⟨129, true, (88509/500000)⟩, ⟨179, true, (130209/1000000)⟩, ⟨378, true, (119477/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 33, [98, 0, 97, 27, 32, 111, 79], ⟨167, true, (164411/1000000)⟩⟩, ⟨.polynomial 34, [99, 38, 97, 28, 32, 112, 80], ⟨169, true, (220487/1000000)⟩⟩, ⟨.polynomial 104, [96, 112, 25, 109, 102, 107, 61], ⟨268, true, (111887/1000000)⟩⟩, ⟨.polynomial 37, [114, 34, 31, 17, 40, 101, 72], ⟨69, true, (11543/50000)⟩⟩, ⟨.polynomial 105, [44, 22, 11, 17, 43, 96, 64], ⟨78, true, (60893/250000)⟩⟩, ⟨.polynomial 43, [91, 62, 33, 97, 92, 23, 72], ⟨678, true, (166003/1000000)⟩⟩, ⟨.polynomial 106, [122, 35, 11, 8, 118, 113, 58], ⟨29, true, (44563/250000)⟩⟩, ⟨.polynomial 44, [123, 10, 119, 41, 0, 99, 79], ⟨47, true, (159899/1000000)⟩⟩]
def state21 : List Endpoint := [⟨47, true, (159899/1000000)⟩, ⟨29, true, (44563/250000)⟩, ⟨678, true, (166003/1000000)⟩, ⟨78, true, (60893/250000)⟩, ⟨69, true, (11543/50000)⟩, ⟨268, true, (111887/1000000)⟩, ⟨169, true, (220487/1000000)⟩, ⟨167, true, (164411/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 107, [102, 40, 31, 100, 108, 24, 50], ⟨345, true, (43987/250000)⟩⟩, ⟨.polynomial 107, [103, 41, 32, 101, 109, 25, 68], ⟨178, true, (37999/200000)⟩⟩, ⟨.polynomial 45, [126, 38, 15, 121, 122, 7, 61], ⟨29, true, (103753/500000)⟩⟩, ⟨.polynomial 45, [127, 39, 16, 122, 123, 8, 92], ⟨168, true, (159123/1000000)⟩⟩, ⟨.polynomial 47, [61, 123, 9], ⟨28, true, (332257/1000000)⟩⟩, ⟨.polynomial 48, [37, 58, 110], ⟨37, true, (88227/250000)⟩⟩, ⟨.polynomial 108, [38, 125, 69], ⟨38, true, (324743/1000000)⟩⟩, ⟨.polynomial 49, [39, 11, 111], ⟨39, true, (53841/125000)⟩⟩]
def state22 : List Endpoint := [⟨39, true, (53841/125000)⟩, ⟨38, true, (324743/1000000)⟩, ⟨37, true, (88227/250000)⟩, ⟨28, true, (332257/1000000)⟩, ⟨168, true, (159123/1000000)⟩, ⟨29, true, (103753/500000)⟩, ⟨178, true, (37999/200000)⟩, ⟨345, true, (43987/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 50, [8, 130, 59], ⟨45, true, (23729/62500)⟩⟩, ⟨.polynomial 52, [12, 26, 103], ⟨89, true, (484059/1000000)⟩⟩, ⟨.polynomial 54, [128, 43, 114], ⟨239, true, (350137/1000000)⟩⟩, ⟨.polynomial 55, [126, 124, 20], ⟨245, true, (391423/1000000)⟩⟩, ⟨.polynomial 109, [42, 118, 77], ⟨134, true, (12603/25000)⟩⟩, ⟨.polynomial 59, [122, 116, 24], ⟨349, true, (473849/1000000)⟩⟩, ⟨.polynomial 110, [37, 117, 110], ⟨359, true, (175943/500000)⟩⟩, ⟨.polynomial 60, [121, 120, 22], ⟨137, true, (350411/1000000)⟩⟩]
def state23 : List Endpoint := [⟨137, true, (350411/1000000)⟩, ⟨359, true, (175943/500000)⟩, ⟨349, true, (473849/1000000)⟩, ⟨134, true, (12603/25000)⟩, ⟨245, true, (391423/1000000)⟩, ⟨239, true, (350137/1000000)⟩, ⟨89, true, (484059/1000000)⟩, ⟨45, true, (23729/62500)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 111, [122, 79, 12], ⟨138, true, (188499/500000)⟩⟩, ⟨.polynomial 61, [123, 121, 23], ⟨139, true, (406487/1000000)⟩⟩, ⟨.polynomial 63, [33, 121, 112], ⟨389, true, (212477/500000)⟩⟩, ⟨.polynomial 64, [70, 119, 43], ⟨145, true, (40459/125000)⟩⟩, ⟨.polynomial 66, [86, 31, 115], ⟨469, true, (181099/500000)⟩⟩, ⟨.polynomial 112, [45, 119, 28], ⟨156, true, (180659/500000)⟩⟩, ⟨.polynomial 67, [20, 36, 116], ⟨189, true, (103301/250000)⟩⟩, ⟨.polynomial 68, [25, 118, 117], ⟨689, true, (352003/1000000)⟩⟩]
def state24 : List Endpoint := [⟨689, true, (352003/1000000)⟩, ⟨189, true, (103301/250000)⟩, ⟨156, true, (180659/500000)⟩, ⟨469, true, (181099/500000)⟩, ⟨145, true, (40459/125000)⟩, ⟨389, true, (212477/500000)⟩, ⟨139, true, (406487/1000000)⟩, ⟨138, true, (188499/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨689, true, (352003/1000000)⟩, ⟨189, true, (103301/250000)⟩, ⟨156, true, (180659/500000)⟩, ⟨469, true, (181099/500000)⟩, ⟨145, true, (40459/125000)⟩, ⟨389, true, (212477/500000)⟩, ⟨139, true, (406487/1000000)⟩, ⟨138, true, (188499/500000)⟩, ⟨137, true, (350411/1000000)⟩, ⟨359, true, (175943/500000)⟩, ⟨349, true, (473849/1000000)⟩, ⟨134, true, (12603/25000)⟩, ⟨245, true, (391423/1000000)⟩, ⟨239, true, (350137/1000000)⟩, ⟨89, true, (484059/1000000)⟩, ⟨45, true, (23729/62500)⟩, ⟨39, true, (53841/125000)⟩, ⟨38, true, (324743/1000000)⟩, ⟨37, true, (88227/250000)⟩, ⟨28, true, (332257/1000000)⟩, ⟨168, true, (159123/1000000)⟩, ⟨29, true, (103753/500000)⟩, ⟨178, true, (37999/200000)⟩, ⟨345, true, (43987/250000)⟩, ⟨47, true, (159899/1000000)⟩, ⟨78, true, (60893/250000)⟩, ⟨268, true, (111887/1000000)⟩, ⟨46, true, (155999/1000000)⟩, ⟨479, true, (23123/200000)⟩, ⟨279, true, (87579/500000)⟩, ⟨378, true, (119477/500000)⟩, ⟨479, false, (15141/62500)⟩, ⟨79, true, (147487/1000000)⟩, ⟨126, true, (148411/1000000)⟩, ⟨15, true, (139723/1000000)⟩, ⟨14, true, (214133/1000000)⟩, ⟨357, true, (82943/500000)⟩, ⟨489, true, (168883/1000000)⟩, ⟨148, true, (62569/250000)⟩, ⟨248, true, (159999/1000000)⟩, ⟨48, true, (23057/100000)⟩, ⟨356, true, (88267/500000)⟩, ⟨346, true, (40469/250000)⟩, ⟨36, true, (26717/250000)⟩, ⟨18, true, (96517/500000)⟩, ⟨247, true, (339583/1000000)⟩, ⟨56, true, (2119/6250)⟩, ⟨25, true, (194137/500000)⟩, ⟨17, true, (115541/1000000)⟩, ⟨67, true, (1913/12500)⟩, ⟨278, false, (130683/250000)⟩, ⟨247, false, (122861/250000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨26, true, (12737/100000)⟩, ⟨169, false, (72929/200000)⟩, ⟨56, false, (488043/1000000)⟩, ⟨27, true, (101137/500000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨157, false, (445039447833/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨57, false, (320568493753/2000000000000)⟩, ⟨49, false, (330184930247/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨35, false, (412481/500000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨25, false, (9702414149/15625000000)⟩, ⟨24, false, (7908565303/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (265234243359/1000000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 34, 35, 36, 39, 40, 41, 42, 44, 45, 47, 49, 50, 51, 52, 53, 54, 56, 59, 66, 70, 73, 76, 77, 78, 79, 80, 81, 82, 85, 86, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 146, 147, 148, 149] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 113, [13, 58], ⟨123, true, (160817/1000000)⟩⟩, ⟨.polynomial 114, [107, 52], ⟨234, true, (144969/1000000)⟩⟩, ⟨.polynomial 71, [36], ⟨13, true, (139723/1000000)⟩⟩, ⟨.polynomial 72, [7], ⟨134, false, (84541/125000)⟩⟩, ⟨.polynomial 72, [15], ⟨145, false, (12397/25000)⟩⟩, ⟨.polynomial 73, [28], ⟨135, false, (206013/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [88, 110, 33, 59, 23, 111, 103], ⟨368, true, (15883/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [88, 108, 117, 63, 47, 46, 98], ⟨478, true, (61819/500000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (61819/500000)⟩, ⟨368, true, (15883/125000)⟩, ⟨135, false, (206013/250000)⟩, ⟨145, false, (12397/25000)⟩, ⟨134, false, (84541/125000)⟩, ⟨13, true, (139723/1000000)⟩, ⟨234, true, (144969/1000000)⟩, ⟨123, true, (160817/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [87, 34, 116, 61, 32, 53, 0], ⟨467, true, (85391/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [86, 45, 119, 27, 43, 105], ⟨157, true, (26583/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [62, 104, 59, 53, 50, 107, 2], ⟨468, true, (61847/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [87, 4, 119, 54, 46, 22, 49], ⟨146, true, (71419/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [88, 5, 120, 55, 60, 20, 34], ⟨167, true, (18469/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [89, 6, 121, 56, 122, 19, 14], ⟨169, true, (120029/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [69, 101, 63, 124, 54, 105, 3], ⟨478, true, (125063/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [88, 98, 47, 40, 30, 106, 105], ⟨457, true, (64307/500000)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (64307/500000)⟩, ⟨478, true, (125063/1000000)⟩, ⟨169, true, (120029/500000)⟩, ⟨167, true, (18469/100000)⟩, ⟨146, true, (71419/250000)⟩, ⟨468, true, (61847/500000)⟩, ⟨157, true, (26583/250000)⟩, ⟨467, true, (85391/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [67, 7, 116, 120, 128, 51, 64], ⟨16, true, (30047/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [68, 8, 117, 121, 120, 46], ⟨269, true, (164477/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,9, true⟩, [69, 9, 118, 122, 89, 49], ⟨469, false, (551831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [90, 22, 1, 123, 124, 116, 24], ⟨368, true, (130921/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [88, 20, 2, 46, 32, 111, 110], ⟨456, true, (13877/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [17, 9, 116, 63, 78, 16], ⟨456, false, (347489/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [18, 10, 117, 64, 87, 59, 82], ⟨689, false, (233577/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [17, 25, 118, 64, 134, 20], ⟨36, true, (21651/200000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (21651/200000)⟩, ⟨689, false, (233577/500000)⟩, ⟨456, false, (347489/1000000)⟩, ⟨456, true, (13877/62500)⟩, ⟨368, true, (130921/1000000)⟩, ⟨469, false, (551831/1000000)⟩, ⟨269, true, (164477/1000000)⟩, ⟨16, true, (30047/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 14, 32, 60, 137, 71, 136], ⟨27, true, (218559/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [92, 12, 119, 120, 102, 59, 99], ⟨56, false, (243411/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [93, 13, 120, 121, 122, 62], ⟨356, true, (178451/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [94, 14, 121, 122, 23, 116], ⟨146, false, (376313/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [95, 15, 122, 123, 125, 66, 13], ⟨468, true, (132293/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [96, 16, 123, 124, 23, 92], ⟨156, false, (264101/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,8, false⟩, [97, 17, 124, 125, 96, 52], ⟨168, false, (275493/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [97, 51, 11, 126, 144, 143, 50], ⟨26, true, (134329/1000000)⟩⟩]
def state28 : List Endpoint := [⟨26, true, (134329/1000000)⟩, ⟨168, false, (275493/1000000)⟩, ⟨156, false, (264101/500000)⟩, ⟨468, true, (132293/1000000)⟩, ⟨146, false, (376313/1000000)⟩, ⟨356, true, (178451/1000000)⟩, ⟨56, false, (243411/500000)⟩, ⟨27, true, (218559/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨26, true, (134329/1000000)⟩, ⟨168, false, (275493/1000000)⟩, ⟨156, false, (264101/500000)⟩, ⟨468, true, (132293/1000000)⟩, ⟨146, false, (376313/1000000)⟩, ⟨356, true, (178451/1000000)⟩, ⟨56, false, (243411/500000)⟩, ⟨27, true, (218559/1000000)⟩, ⟨36, true, (21651/200000)⟩, ⟨689, false, (233577/500000)⟩, ⟨456, false, (347489/1000000)⟩, ⟨456, true, (13877/62500)⟩, ⟨469, false, (551831/1000000)⟩, ⟨269, true, (164477/1000000)⟩, ⟨16, true, (30047/250000)⟩, ⟨457, true, (64307/500000)⟩, ⟨169, true, (120029/500000)⟩, ⟨167, true, (18469/100000)⟩, ⟨146, true, (71419/250000)⟩, ⟨157, true, (26583/250000)⟩, ⟨467, true, (85391/500000)⟩, ⟨135, false, (206013/250000)⟩, ⟨145, false, (12397/25000)⟩, ⟨134, false, (84541/125000)⟩, ⟨13, true, (139723/1000000)⟩, ⟨234, true, (144969/1000000)⟩, ⟨123, true, (160817/1000000)⟩, ⟨689, true, (352003/1000000)⟩, ⟨189, true, (103301/250000)⟩, ⟨145, true, (40459/125000)⟩, ⟨389, true, (212477/500000)⟩, ⟨139, true, (406487/1000000)⟩, ⟨138, true, (188499/500000)⟩, ⟨359, true, (175943/500000)⟩, ⟨349, true, (473849/1000000)⟩, ⟨134, true, (12603/25000)⟩, ⟨89, true, (484059/1000000)⟩, ⟨39, true, (53841/125000)⟩, ⟨168, true, (159123/1000000)⟩, ⟨29, true, (103753/500000)⟩, ⟨178, true, (37999/200000)⟩, ⟨345, true, (43987/250000)⟩, ⟨47, true, (159899/1000000)⟩, ⟨268, true, (111887/1000000)⟩, ⟨46, true, (155999/1000000)⟩, ⟨479, true, (23123/200000)⟩, ⟨378, true, (119477/500000)⟩, ⟨126, true, (148411/1000000)⟩, ⟨14, true, (214133/1000000)⟩, ⟨148, true, (62569/250000)⟩, ⟨248, true, (159999/1000000)⟩, ⟨48, true, (23057/100000)⟩, ⟨18, true, (96517/500000)⟩, ⟨56, true, (2119/6250)⟩, ⟨278, false, (130683/250000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨157, false, (445039447833/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨57, false, (320568493753/2000000000000)⟩, ⟨49, false, (330184930247/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨35, false, (412481/500000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (265234243359/1000000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 41, 42, 43, 46, 48, 52, 53, 54, 55, 56, 58, 59, 60, 62, 65, 67, 70, 71, 72, 76, 78, 82, 84, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [58, 16, 91, 93, 35, 34], ⟨346, true, (41107/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [59, 17, 92, 94, 33, 31], ⟨368, true, (134833/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [67, 83, 92, 48, 39, 38], ⟨79, true, (154859/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [68, 84, 93, 49, 28, 53, 74], ⟨247, false, (9737/20000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [69, 85, 94, 50, 35, 32], ⟨179, true, (3469/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [27, 24, 92, 20, 49, 58, 19], ⟨67, true, (168911/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [70, 1, 51, 93, 57, 58, 42], ⟨78, true, (261277/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [71, 2, 52, 94, 10, 45, 34], ⟨678, true, (91029/500000)⟩⟩]
def state29 : List Endpoint := [⟨678, true, (91029/500000)⟩, ⟨78, true, (261277/1000000)⟩, ⟨67, true, (168911/1000000)⟩, ⟨179, true, (3469/25000)⟩, ⟨247, false, (9737/20000)⟩, ⟨79, true, (154859/1000000)⟩, ⟨368, true, (134833/1000000)⟩, ⟨346, true, (41107/250000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [20, 90, 53, 28, 56, 22, 115], ⟨17, true, (11911/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [11, 26, 94, 28, 98, 58, 12], ⟨478, true, (128601/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [70, 91, 5, 50, 39, 99, 98], ⟨457, true, (129547/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [20, 92, 93, 3, 49, 71], ⟨178, false, (321587/1000000)⟩⟩, ⟨.polynomial 0, [19, 120, 111], ⟨25, true, (404559/1000000)⟩⟩, ⟨.polynomial 74, [13, 119, 56], ⟨28, true, (21201/62500)⟩⟩, ⟨.polynomial 115, [22, 58, 13], ⟨34, true, (214341/500000)⟩⟩, ⟨.polynomial 75, [23, 9, 107], ⟨37, true, (185083/500000)⟩⟩]
def state30 : List Endpoint := [⟨37, true, (185083/500000)⟩, ⟨34, true, (214341/500000)⟩, ⟨28, true, (21201/62500)⟩, ⟨25, true, (404559/1000000)⟩, ⟨178, false, (321587/1000000)⟩, ⟨457, true, (129547/1000000)⟩, ⟨478, true, (128601/1000000)⟩, ⟨17, true, (11911/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 76, [24, 122, 14], ⟨38, true, (42011/125000)⟩⟩, ⟨.polynomial 77, [59, 125, 6], ⟨45, true, (191223/500000)⟩⟩, ⟨.polynomial 78, [126, 12, 103], ⟨56, true, (354911/1000000)⟩⟩, ⟨.polynomial 1, [12, 16, 100], ⟨89, true, (31821/62500)⟩⟩, ⟨.polynomial 80, [125, 33, 111], ⟨239, true, (350477/1000000)⟩⟩, ⟨.polynomial 2, [123, 121, 32], ⟨245, true, (12751/31250)⟩⟩, ⟨.polynomial 116, [124, 69, 40], ⟨124, true, (527087/1000000)⟩⟩, ⟨.polynomial 81, [125, 121, 43], ⟨247, true, (178391/500000)⟩⟩]
def state31 : List Endpoint := [⟨247, true, (178391/500000)⟩, ⟨124, true, (527087/1000000)⟩, ⟨245, true, (12751/31250)⟩, ⟨239, true, (350477/1000000)⟩, ⟨89, true, (31821/62500)⟩, ⟨56, true, (354911/1000000)⟩, ⟨45, true, (191223/500000)⟩, ⟨38, true, (42011/125000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 117, [122, 67, 16], ⟨278, true, (77389/200000)⟩⟩, ⟨.polynomial 82, [24, 118, 43], ⟨134, true, (8486/15625)⟩⟩, ⟨.polynomial 83, [119, 118, 43], ⟨137, true, (37069/100000)⟩⟩, ⟨.polynomial 84, [120, 25, 65], ⟨138, true, (96739/250000)⟩⟩, ⟨.polynomial 85, [121, 119, 44], ⟨139, true, (213029/500000)⟩⟩, ⟨.polynomial 5, [18, 116, 48], ⟨145, true, (328879/1000000)⟩⟩, ⟨.polynomial 86, [117, 75, 25], ⟨149, true, (2779/8000)⟩⟩, ⟨.polynomial 87, [51, 76, 113], ⟨469, true, (379397/1000000)⟩⟩]
def state32 : List Endpoint := [⟨469, true, (379397/1000000)⟩, ⟨149, true, (2779/8000)⟩, ⟨145, true, (328879/1000000)⟩, ⟨139, true, (213029/500000)⟩, ⟨138, true, (96739/250000)⟩, ⟨137, true, (37069/100000)⟩, ⟨134, true, (8486/15625)⟩, ⟨278, true, (77389/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨469, true, (379397/1000000)⟩, ⟨149, true, (2779/8000)⟩, ⟨145, true, (328879/1000000)⟩, ⟨139, true, (213029/500000)⟩, ⟨138, true, (96739/250000)⟩, ⟨137, true, (37069/100000)⟩, ⟨134, true, (8486/15625)⟩, ⟨278, true, (77389/200000)⟩, ⟨247, true, (178391/500000)⟩, ⟨124, true, (527087/1000000)⟩, ⟨245, true, (12751/31250)⟩, ⟨239, true, (350477/1000000)⟩, ⟨89, true, (31821/62500)⟩, ⟨56, true, (354911/1000000)⟩, ⟨45, true, (191223/500000)⟩, ⟨38, true, (42011/125000)⟩, ⟨37, true, (185083/500000)⟩, ⟨34, true, (214341/500000)⟩, ⟨28, true, (21201/62500)⟩, ⟨25, true, (404559/1000000)⟩, ⟨178, false, (321587/1000000)⟩, ⟨478, true, (128601/1000000)⟩, ⟨17, true, (11911/100000)⟩, ⟨678, true, (91029/500000)⟩, ⟨78, true, (261277/1000000)⟩, ⟨67, true, (168911/1000000)⟩, ⟨247, false, (9737/20000)⟩, ⟨168, false, (275493/1000000)⟩, ⟨468, true, (132293/1000000)⟩, ⟨146, false, (376313/1000000)⟩, ⟨356, true, (178451/1000000)⟩, ⟨56, false, (243411/500000)⟩, ⟨456, false, (347489/1000000)⟩, ⟨16, true, (30047/250000)⟩, ⟨167, true, (18469/100000)⟩, ⟨146, true, (71419/250000)⟩, ⟨157, true, (26583/250000)⟩, ⟨135, false, (206013/250000)⟩, ⟨134, false, (84541/125000)⟩, ⟨13, true, (139723/1000000)⟩, ⟨123, true, (160817/1000000)⟩, ⟨389, true, (212477/500000)⟩, ⟨359, true, (175943/500000)⟩, ⟨349, true, (473849/1000000)⟩, ⟨29, true, (103753/500000)⟩, ⟨345, true, (43987/250000)⟩, ⟨47, true, (159899/1000000)⟩, ⟨46, true, (155999/1000000)⟩, ⟨248, true, (159999/1000000)⟩, ⟨278, false, (130683/250000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨157, false, (445039447833/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨57, false, (320568493753/2000000000000)⟩, ⟨49, false, (330184930247/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨35, false, (412481/500000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (265234243359/1000000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 28, 33, 35, 36, 37, 38, 42, 46, 49, 50, 51, 53, 55, 56, 58, 62, 65, 66, 71, 73, 74, 76, 82, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 139, 140, 141, 142, 143] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 88, [36, 80, 34], ⟨156, true, (192011/500000)⟩⟩, ⟨.polynomial 89, [24, 78, 77], ⟨689, true, (184029/500000)⟩⟩, ⟨.polynomial 8, [106, 14, 20, 103, 75], ⟨18, true, (213077/1000000)⟩⟩, ⟨.polynomial 118, [102, 51, 101, 11, 52], ⟨234, true, (18609/125000)⟩⟩, ⟨.polynomial 92, [107, 92, 43, 34, 41], ⟨36, true, (5429/50000)⟩⟩, ⟨.polynomial 93, [50, 9, 95, 94, 43], ⟨358, true, (196097/1000000)⟩⟩, ⟨.polynomial 94, [12, 92, 49, 94, 59], ⟨346, true, (85491/500000)⟩⟩, ⟨.polynomial 119, [95, 48, 11, 93, 60], ⟨368, true, (34127/250000)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (34127/250000)⟩, ⟨346, true, (85491/500000)⟩, ⟨358, true, (196097/1000000)⟩, ⟨36, true, (5429/50000)⟩, ⟨234, true, (18609/125000)⟩, ⟨18, true, (213077/1000000)⟩, ⟨689, true, (184029/500000)⟩, ⟨156, true, (192011/500000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 95, [25, 92, 22, 98, 60], ⟨48, true, (246519/1000000)⟩⟩, ⟨.polynomial 96, [5, 93, 19, 99, 61], ⟨248, true, (33851/200000)⟩⟩, ⟨.polynomial 15, [16, 94, 100, 12, 62], ⟨148, true, (132507/500000)⟩⟩, ⟨.polynomial 16, [101, 94, 54, 95, 63], ⟨489, true, (172277/1000000)⟩⟩, ⟨.polynomial 120, [6, 95, 54, 96, 64], ⟨589, true, (166543/1000000)⟩⟩, ⟨.polynomial 98, [117, 16, 114, 53, 77], ⟨13, true, (148143/1000000)⟩⟩, ⟨.polynomial 20, [118, 15, 115, 23, 78], ⟨14, true, (220737/1000000)⟩⟩, ⟨.polynomial 21, [1, 96, 116, 104, 68], ⟨15, true, (141591/1000000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (141591/1000000)⟩, ⟨14, true, (220737/1000000)⟩, ⟨13, true, (148143/1000000)⟩, ⟨589, true, (166543/1000000)⟩, ⟨489, true, (172277/1000000)⟩, ⟨148, true, (132507/500000)⟩, ⟨248, true, (33851/200000)⟩, ⟨48, true, (246519/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 99, [21, 5, 20, 98, 54], ⟨178, true, (198461/1000000)⟩⟩, ⟨.polynomial 121, [64, 112, 30, 114, 49], ⟨26, true, (136737/1000000)⟩⟩, ⟨.polynomial 122, [115, 48, 113, 11, 50], ⟨236, true, (1169/12500)⟩⟩, ⟨.polynomial 100, [116, 18, 114, 54, 51], ⟨126, true, (89617/500000)⟩⟩, ⟨.polynomial 123, [117, 99, 115, 20, 52], ⟨269, true, (176209/1000000)⟩⟩, ⟨.polynomial 124, [37, 115, 123, 120, 96], ⟨357, true, (170371/1000000)⟩⟩, ⟨.polynomial 125, [68, 116, 124, 30, 97], ⟨457, true, (135601/1000000)⟩⟩, ⟨.polynomial 126, [125, 30, 47, 117, 98], ⟨578, true, (170123/1000000)⟩⟩]
def state35 : List Endpoint := [⟨578, true, (170123/1000000)⟩, ⟨457, true, (135601/1000000)⟩, ⟨357, true, (170371/1000000)⟩, ⟨269, true, (176209/1000000)⟩, ⟨126, true, (89617/500000)⟩, ⟨236, true, (1169/12500)⟩, ⟨26, true, (136737/1000000)⟩, ⟨178, true, (198461/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 24, [29, 100, 109, 7, 80], ⟨378, true, (267321/1000000)⟩⟩, ⟨.polynomial 24, [30, 101, 110, 8, 79], ⟨179, true, (72833/500000)⟩⟩, ⟨.polynomial 27, [70, 27, 127, 122, 96], ⟨129, true, (20689/100000)⟩⟩, ⟨.polynomial 28, [38, 103, 119, 112, 87], ⟨279, true, (176813/1000000)⟩⟩, ⟨.polynomial 29, [124, 104, 0, 16, 91], ⟨479, true, (23339/200000)⟩⟩, ⟨.polynomial 34, [117, 41, 115, 26, 32, 129, 100], ⟨169, true, (247803/1000000)⟩⟩, ⟨.polynomial 104, [114, 11, 24, 127, 120, 125, 82], ⟨268, true, (23257/200000)⟩⟩, ⟨.polynomial 36, [59, 17, 131, 37, 22, 119, 92], ⟨46, true, (172801/1000000)⟩⟩]
def state36 : List Endpoint := [⟨46, true, (172801/1000000)⟩, ⟨268, true, (23257/200000)⟩, ⟨169, true, (247803/1000000)⟩, ⟨479, true, (23339/200000)⟩, ⟨279, true, (176813/1000000)⟩, ⟨129, true, (20689/100000)⟩, ⟨179, true, (72833/500000)⟩, ⟨378, true, (267321/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 37, [132, 35, 30, 18, 44, 120, 93], ⟨69, true, (262821/1000000)⟩⟩, ⟨.polynomial 105, [49, 22, 8, 18, 48, 115, 71], ⟨78, true, (69627/250000)⟩⟩, ⟨.polynomial 106, [138, 34, 7, 2, 135, 131, 63], ⟨29, true, (52937/250000)⟩⟩, ⟨.polynomial 44, [139, 6, 136, 43, 0, 117, 99], ⟨47, true, (172969/1000000)⟩⟩, ⟨.polynomial 107, [120, 41, 30, 118, 126, 72, 56], ⟨345, true, (194659/1000000)⟩⟩, ⟨.polynomial 107, [121, 42, 31, 119, 127, 73, 89], ⟨178, true, (8183/40000)⟩⟩, ⟨.polynomial 45, [142, 36, 11, 138, 139, 7, 65], ⟨29, true, (3646/15625)⟩⟩, ⟨.polynomial 45, [143, 37, 12, 139, 140, 8, 112], ⟨168, true, (86807/500000)⟩⟩]
def state37 : List Endpoint := [⟨168, true, (86807/500000)⟩, ⟨29, true, (3646/15625)⟩, ⟨178, true, (8183/40000)⟩, ⟨345, true, (194659/1000000)⟩, ⟨47, true, (172969/1000000)⟩, ⟨29, true, (52937/250000)⟩, ⟨78, true, (69627/250000)⟩, ⟨69, true, (262821/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨168, true, (86807/500000)⟩, ⟨29, true, (3646/15625)⟩, ⟨178, true, (8183/40000)⟩, ⟨345, true, (194659/1000000)⟩, ⟨47, true, (172969/1000000)⟩, ⟨78, true, (69627/250000)⟩, ⟨69, true, (262821/1000000)⟩, ⟨46, true, (172801/1000000)⟩, ⟨268, true, (23257/200000)⟩, ⟨169, true, (247803/1000000)⟩, ⟨479, true, (23339/200000)⟩, ⟨179, true, (72833/500000)⟩, ⟨378, true, (267321/1000000)⟩, ⟨578, true, (170123/1000000)⟩, ⟨457, true, (135601/1000000)⟩, ⟨357, true, (170371/1000000)⟩, ⟨269, true, (176209/1000000)⟩, ⟨126, true, (89617/500000)⟩, ⟨236, true, (1169/12500)⟩, ⟨26, true, (136737/1000000)⟩, ⟨15, true, (141591/1000000)⟩, ⟨14, true, (220737/1000000)⟩, ⟨13, true, (148143/1000000)⟩, ⟨589, true, (166543/1000000)⟩, ⟨489, true, (172277/1000000)⟩, ⟨148, true, (132507/500000)⟩, ⟨248, true, (33851/200000)⟩, ⟨48, true, (246519/1000000)⟩, ⟨368, true, (34127/250000)⟩, ⟨346, true, (85491/500000)⟩, ⟨36, true, (5429/50000)⟩, ⟨18, true, (213077/1000000)⟩, ⟨689, true, (184029/500000)⟩, ⟨156, true, (192011/500000)⟩, ⟨137, true, (37069/100000)⟩, ⟨247, true, (178391/500000)⟩, ⟨245, true, (12751/31250)⟩, ⟨56, true, (354911/1000000)⟩, ⟨25, true, (404559/1000000)⟩, ⟨478, true, (128601/1000000)⟩, ⟨17, true, (11911/100000)⟩, ⟨67, true, (168911/1000000)⟩, ⟨247, false, (9737/20000)⟩, ⟨168, false, (275493/1000000)⟩, ⟨468, true, (132293/1000000)⟩, ⟨356, true, (178451/1000000)⟩, ⟨56, false, (243411/500000)⟩, ⟨16, true, (30047/250000)⟩, ⟨146, true, (71419/250000)⟩, ⟨157, true, (26583/250000)⟩, ⟨278, false, (130683/250000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨157, false, (445039447833/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨57, false, (320568493753/2000000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨35, false, (412481/500000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (265234243359/1000000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 39, 45, 48, 50, 53, 59, 61, 62, 65, 66, 67, 68, 70, 71, 73, 75, 76, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 141, 142, 143, 144, 145] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 127, [47, 76, 98, 11, 31, 77, 43], ⟨79, true, (6467/40000)⟩⟩, ⟨.polynomial 128, [37, 33, 95, 25, 97, 24, 65], ⟨456, true, (27897/125000)⟩⟩, ⟨.polynomial 48, [32, 43, 88], ⟨37, true, (370491/1000000)⟩⟩, ⟨.polynomial 49, [33, 9, 88], ⟨39, true, (464401/1000000)⟩⟩, ⟨.polynomial 50, [8, 104, 18], ⟨45, true, (40157/100000)⟩⟩, ⟨.polynomial 129, [105, 10, 18], ⟨58, true, (541631/1000000)⟩⟩, ⟨.polynomial 52, [11, 5, 82], ⟨89, true, (533183/1000000)⟩⟩, ⟨.polynomial 130, [25, 99, 93], ⟨237, true, (1747/6250)⟩⟩]
def state38 : List Endpoint := [⟨237, true, (1747/6250)⟩, ⟨89, true, (533183/1000000)⟩, ⟨58, true, (541631/1000000)⟩, ⟨45, true, (40157/100000)⟩, ⟨39, true, (464401/1000000)⟩, ⟨37, true, (370491/1000000)⟩, ⟨456, true, (27897/125000)⟩, ⟨79, true, (6467/40000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 54, [26, 24, 93], ⟨239, true, (362729/1000000)⟩⟩, ⟨.polynomial 55, [105, 103, 7], ⟨245, true, (51147/125000)⟩⟩, ⟨.polynomial 131, [27, 18, 10], ⟨128, true, (469133/1000000)⟩⟩, ⟨.polynomial 109, [40, 98, 59], ⟨134, true, (274829/500000)⟩⟩, ⟨.polynomial 59, [102, 96, 22], ⟨349, true, (474929/1000000)⟩⟩, ⟨.polynomial 111, [100, 41, 13], ⟨138, true, (201561/500000)⟩⟩, ⟨.polynomial 61, [101, 99, 23], ⟨139, true, (433803/1000000)⟩⟩, ⟨.polynomial 63, [27, 99, 91], ⟨389, true, (453321/1000000)⟩⟩]
def state39 : List Endpoint := [⟨389, true, (453321/1000000)⟩, ⟨139, true, (433803/1000000)⟩, ⟨138, true, (201561/500000)⟩, ⟨349, true, (474929/1000000)⟩, ⟨134, true, (274829/500000)⟩, ⟨128, true, (469133/1000000)⟩, ⟨245, true, (51147/125000)⟩, ⟨239, true, (362729/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 64, [30, 97, 65], ⟨145, true, (334933/1000000)⟩⟩, ⟨.polynomial 67, [19, 28, 93], ⟨189, true, (443241/1000000)⟩⟩, ⟨.polynomial 113, [9, 72], ⟨123, true, (166601/1000000)⟩⟩, ⟨.polynomial 72, [2], ⟨134, false, (665067/1000000)⟩⟩, ⟨.polynomial 72, [8], ⟨145, false, (225171/500000)⟩⟩, ⟨.polynomial 73, [24], ⟨135, false, (805341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [96, 30, 120, 41, 26, 57, 61], ⟨467, true, (180119/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [95, 38, 123, 20, 43, 111], ⟨157, true, (107477/1000000)⟩⟩]
def state40 : List Endpoint := [⟨157, true, (107477/1000000)⟩, ⟨467, true, (180119/1000000)⟩, ⟨135, false, (805341/1000000)⟩, ⟨145, false, (225171/500000)⟩, ⟨134, false, (665067/1000000)⟩, ⟨123, true, (166601/1000000)⟩, ⟨189, true, (443241/1000000)⟩, ⟨145, true, (334933/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [95, 52, 122, 54, 45, 12, 49], ⟨146, true, (75719/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [96, 53, 123, 55, 65, 59, 27], ⟨167, true, (24367/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [97, 54, 124, 56, 125, 11, 8], ⟨169, true, (254793/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [73, 107, 68, 127, 54, 110, 71], ⟨478, true, (129833/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [70, 5, 120, 124, 130, 49, 68], ⟨16, true, (30597/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [93, 61, 45, 37, 19, 112, 111], ⟨456, true, (235943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [10, 5, 117, 59, 83, 9], ⟨456, false, (160817/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [11, 6, 118, 60, 92, 55, 87], ⟨689, false, (231839/500000)⟩⟩]
def state41 : List Endpoint := [⟨689, false, (231839/500000)⟩, ⟨456, false, (160817/500000)⟩, ⟨456, true, (235943/1000000)⟩, ⟨16, true, (30597/250000)⟩, ⟨478, true, (129833/1000000)⟩, ⟨169, true, (254793/1000000)⟩, ⟨167, true, (24367/125000)⟩, ⟨146, true, (75719/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨689, false, (231839/500000)⟩, ⟨456, false, (160817/500000)⟩, ⟨456, true, (235943/1000000)⟩, ⟨16, true, (30597/250000)⟩, ⟨478, true, (129833/1000000)⟩, ⟨169, true, (254793/1000000)⟩, ⟨167, true, (24367/125000)⟩, ⟨146, true, (75719/250000)⟩, ⟨157, true, (107477/1000000)⟩, ⟨467, true, (180119/1000000)⟩, ⟨135, false, (805341/1000000)⟩, ⟨145, false, (225171/500000)⟩, ⟨134, false, (665067/1000000)⟩, ⟨123, true, (166601/1000000)⟩, ⟨189, true, (443241/1000000)⟩, ⟨389, true, (453321/1000000)⟩, ⟨139, true, (433803/1000000)⟩, ⟨138, true, (201561/500000)⟩, ⟨349, true, (474929/1000000)⟩, ⟨134, true, (274829/500000)⟩, ⟨128, true, (469133/1000000)⟩, ⟨239, true, (362729/1000000)⟩, ⟨237, true, (1747/6250)⟩, ⟨89, true, (533183/1000000)⟩, ⟨58, true, (541631/1000000)⟩, ⟨45, true, (40157/100000)⟩, ⟨39, true, (464401/1000000)⟩, ⟨168, true, (86807/500000)⟩, ⟨29, true, (3646/15625)⟩, ⟨178, true, (8183/40000)⟩, ⟨345, true, (194659/1000000)⟩, ⟨47, true, (172969/1000000)⟩, ⟨46, true, (172801/1000000)⟩, ⟨268, true, (23257/200000)⟩, ⟨479, true, (23339/200000)⟩, ⟨378, true, (267321/1000000)⟩, ⟨457, true, (135601/1000000)⟩, ⟨357, true, (170371/1000000)⟩, ⟨126, true, (89617/500000)⟩, ⟨15, true, (141591/1000000)⟩, ⟨13, true, (148143/1000000)⟩, ⟨148, true, (132507/500000)⟩, ⟨248, true, (33851/200000)⟩, ⟨48, true, (246519/1000000)⟩, ⟨18, true, (213077/1000000)⟩, ⟨689, true, (184029/500000)⟩, ⟨156, true, (192011/500000)⟩, ⟨137, true, (37069/100000)⟩, ⟨56, true, (354911/1000000)⟩, ⟨25, true, (404559/1000000)⟩, ⟨356, true, (178451/1000000)⟩, ⟨278, false, (130683/250000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨157, false, (445039447833/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨57, false, (320568493753/2000000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨35, false, (412481/500000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 39, 40, 42, 44, 46, 47, 49, 52, 54, 57, 58, 59, 63, 64, 65, 66, 69, 70, 77, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 46, 88, 50, 101, 40], ⟨36, true, (14121/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 9, 48, 38, 104, 50, 103], ⟨27, true, (236407/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [12, 10, 49, 39, 56, 13], ⟨457, false, (13987/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [67, 9, 90, 91, 76, 42, 74], ⟨56, false, (97287/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [68, 10, 91, 92, 93, 41], ⟨356, true, (89691/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [69, 11, 92, 93, 95, 46, 9], ⟨468, true, (136341/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [70, 12, 93, 94, 16, 66], ⟨156, false, (517257/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 1,8, false⟩, [71, 13, 94, 95, 70, 36], ⟨168, false, (68117/250000)⟩⟩]
def state42 : List Endpoint := [⟨168, false, (68117/250000)⟩, ⟨156, false, (517257/1000000)⟩, ⟨468, true, (136341/1000000)⟩, ⟨356, true, (89691/500000)⟩, ⟨56, false, (97287/200000)⟩, ⟨457, false, (13987/62500)⟩, ⟨27, true, (236407/1000000)⟩, ⟨36, true, (14121/125000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [63, 13, 94, 96, 27, 26], ⟨346, true, (86133/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [64, 14, 95, 97, 26, 24], ⟨368, true, (28799/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [72, 87, 95, 45, 36, 33], ⟨79, true, (1351/8000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [73, 88, 96, 46, 32, 102], ⟨279, true, (178887/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [74, 89, 97, 47, 28, 26], ⟨179, true, (148469/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 21, 95, 49, 45, 61, 16], ⟨67, true, (182437/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [25, 22, 96, 50, 57, 38, 58], ⟨78, true, (288907/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [76, 2, 49, 97, 9, 42, 60], ⟨678, true, (38221/200000)⟩⟩]
def state43 : List Endpoint := [⟨678, true, (38221/200000)⟩, ⟨78, true, (288907/1000000)⟩, ⟨67, true, (182437/1000000)⟩, ⟨179, true, (148469/1000000)⟩, ⟨279, true, (178887/1000000)⟩, ⟨79, true, (1351/8000)⟩, ⟨368, true, (28799/200000)⟩, ⟨346, true, (86133/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [9, 22, 97, 24, 100, 57, 10], ⟨478, true, (33233/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [17, 94, 95, 1, 20, 61, 116], ⟨17, true, (61489/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [18, 95, 96, 2, 45, 75], ⟨178, false, (316691/1000000)⟩⟩, ⟨.polynomial 0, [17, 119, 112], ⟨25, true, (422407/1000000)⟩⟩, ⟨.polynomial 115, [19, 52, 11], ⟨34, true, (91607/200000)⟩⟩, ⟨.polynomial 75, [20, 7, 108], ⟨37, true, (77681/200000)⟩⟩, ⟨.polynomial 76, [21, 120, 12], ⟨38, true, (349963/1000000)⟩⟩, ⟨.polynomial 78, [123, 9, 104], ⟨56, true, (368437/1000000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (368437/1000000)⟩, ⟨38, true, (349963/1000000)⟩, ⟨37, true, (77681/200000)⟩, ⟨34, true, (91607/200000)⟩, ⟨25, true, (422407/1000000)⟩, ⟨178, false, (316691/1000000)⟩, ⟨17, true, (61489/500000)⟩, ⟨478, true, (33233/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 1, [9, 13, 101], ⟨89, true, (275391/500000)⟩⟩, ⟨.polynomial 2, [121, 119, 27], ⟨245, true, (421943/1000000)⟩⟩, ⟨.polynomial 116, [122, 64, 33], ⟨124, true, (57511/100000)⟩⟩, ⟨.polynomial 81, [123, 119, 36], ⟨247, true, (366119/1000000)⟩⟩, ⟨.polynomial 117, [120, 61, 12], ⟨278, true, (40039/100000)⟩⟩, ⟨.polynomial 82, [20, 117, 36], ⟨134, true, (284071/500000)⟩⟩, ⟨.polynomial 83, [118, 117, 36], ⟨137, true, (47617/125000)⟩⟩, ⟨.polynomial 84, [119, 21, 58], ⟨138, true, (410609/1000000)⟩⟩]
def state45 : List Endpoint := [⟨138, true, (410609/1000000)⟩, ⟨137, true, (47617/125000)⟩, ⟨134, true, (284071/500000)⟩, ⟨278, true, (40039/100000)⟩, ⟨247, true, (366119/1000000)⟩, ⟨124, true, (57511/100000)⟩, ⟨245, true, (421943/1000000)⟩, ⟨89, true, (275391/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨138, true, (410609/1000000)⟩, ⟨137, true, (47617/125000)⟩, ⟨134, true, (284071/500000)⟩, ⟨278, true, (40039/100000)⟩, ⟨247, true, (366119/1000000)⟩, ⟨124, true, (57511/100000)⟩, ⟨245, true, (421943/1000000)⟩, ⟨89, true, (275391/500000)⟩, ⟨56, true, (368437/1000000)⟩, ⟨38, true, (349963/1000000)⟩, ⟨37, true, (77681/200000)⟩, ⟨34, true, (91607/200000)⟩, ⟨25, true, (422407/1000000)⟩, ⟨178, false, (316691/1000000)⟩, ⟨17, true, (61489/500000)⟩, ⟨478, true, (33233/250000)⟩, ⟨678, true, (38221/200000)⟩, ⟨78, true, (288907/1000000)⟩, ⟨179, true, (148469/1000000)⟩, ⟨279, true, (178887/1000000)⟩, ⟨168, false, (68117/250000)⟩, ⟨468, true, (136341/1000000)⟩, ⟨356, true, (89691/500000)⟩, ⟨56, false, (97287/200000)⟩, ⟨457, false, (13987/62500)⟩, ⟨456, false, (160817/500000)⟩, ⟨169, true, (254793/1000000)⟩, ⟨167, true, (24367/125000)⟩, ⟨146, true, (75719/250000)⟩, ⟨157, true, (107477/1000000)⟩, ⟨467, true, (180119/1000000)⟩, ⟨135, false, (805341/1000000)⟩, ⟨145, false, (225171/500000)⟩, ⟨134, false, (665067/1000000)⟩, ⟨123, true, (166601/1000000)⟩, ⟨389, true, (453321/1000000)⟩, ⟨349, true, (474929/1000000)⟩, ⟨128, true, (469133/1000000)⟩, ⟨237, true, (1747/6250)⟩, ⟨45, true, (40157/100000)⟩, ⟨29, true, (3646/15625)⟩, ⟨178, true, (8183/40000)⟩, ⟨345, true, (194659/1000000)⟩, ⟨47, true, (172969/1000000)⟩, ⟨46, true, (172801/1000000)⟩, ⟨479, true, (23339/200000)⟩, ⟨457, true, (135601/1000000)⟩, ⟨13, true, (148143/1000000)⟩, ⟨248, true, (33851/200000)⟩, ⟨278, false, (130683/250000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 26, 27, 28, 29, 33, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 50, 52, 54, 57, 60, 61, 62, 63, 64, 66, 68, 72, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 85, [83, 81, 26], ⟨139, true, (440793/1000000)⟩⟩, ⟨.polynomial 5, [47, 78, 30], ⟨145, true, (168039/500000)⟩⟩, ⟨.polynomial 86, [79, 47, 20], ⟨149, true, (89541/250000)⟩⟩, ⟨.polynomial 87, [33, 48, 76], ⟨469, true, (194907/500000)⟩⟩, ⟨.polynomial 88, [33, 80, 31], ⟨156, true, (395413/1000000)⟩⟩, ⟨.polynomial 132, [46, 23, 77], ⟨189, true, (111511/250000)⟩⟩, ⟨.polynomial 89, [22, 79, 78], ⟨689, true, (75421/200000)⟩⟩, ⟨.polynomial 118, [45, 55, 99, 11, 56], ⟨234, true, (77821/500000)⟩⟩]
def state46 : List Endpoint := [⟨234, true, (77821/500000)⟩, ⟨689, true, (75421/200000)⟩, ⟨189, true, (111511/250000)⟩, ⟨156, true, (395413/1000000)⟩, ⟨469, true, (194907/500000)⟩, ⟨149, true, (89541/250000)⟩, ⟨145, true, (168039/500000)⟩, ⟨139, true, (440793/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 92, [104, 91, 55, 30, 39], ⟨36, true, (113139/1000000)⟩⟩, ⟨.polynomial 93, [51, 9, 94, 93, 42], ⟨358, true, (217227/1000000)⟩⟩, ⟨.polynomial 94, [12, 91, 46, 93, 63], ⟨346, true, (175373/1000000)⟩⟩, ⟨.polynomial 119, [94, 46, 11, 92, 64], ⟨368, true, (72627/500000)⟩⟩, ⟨.polynomial 95, [23, 91, 51, 97, 64], ⟨48, true, (65313/250000)⟩⟩, ⟨.polynomial 96, [5, 92, 19, 98, 65], ⟨248, true, (8777/50000)⟩⟩, ⟨.polynomial 15, [16, 93, 99, 12, 66], ⟨148, true, (274811/1000000)⟩⟩, ⟨.polynomial 16, [100, 93, 51, 94, 67], ⟨489, true, (34521/200000)⟩⟩]
def state47 : List Endpoint := [⟨489, true, (34521/200000)⟩, ⟨148, true, (274811/1000000)⟩, ⟨248, true, (8777/50000)⟩, ⟨48, true, (65313/250000)⟩, ⟨368, true, (72627/500000)⟩, ⟨346, true, (175373/1000000)⟩, ⟨358, true, (217227/1000000)⟩, ⟨36, true, (113139/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 98, [113, 15, 110, 50, 79], ⟨13, true, (76661/500000)⟩⟩, ⟨.polynomial 20, [114, 14, 111, 22, 80], ⟨14, true, (235583/1000000)⟩⟩, ⟨.polynomial 133, [115, 12, 112, 55, 81], ⟨18, true, (46203/200000)⟩⟩, ⟨.polynomial 99, [20, 4, 19, 96, 52], ⟨178, true, (214823/1000000)⟩⟩, ⟨.polynomial 121, [64, 109, 28, 111, 45], ⟨26, true, (78249/500000)⟩⟩, ⟨.polynomial 122, [112, 43, 110, 10, 46], ⟨236, true, (6411/62500)⟩⟩, ⟨.polynomial 100, [113, 17, 111, 50, 47], ⟨126, true, (201909/1000000)⟩⟩, ⟨.polynomial 123, [114, 98, 112, 19, 48], ⟨269, true, (96693/500000)⟩⟩]
def state48 : List Endpoint := [⟨269, true, (96693/500000)⟩, ⟨126, true, (201909/1000000)⟩, ⟨236, true, (6411/62500)⟩, ⟨26, true, (78249/500000)⟩, ⟨178, true, (214823/1000000)⟩, ⟨18, true, (46203/200000)⟩, ⟨14, true, (235583/1000000)⟩, ⟨13, true, (76661/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 134, [107, 20, 105, 52, 75], ⟨346, true, (35333/200000)⟩⟩, ⟨.polynomial 124, [35, 113, 120, 63, 96], ⟨357, true, (87647/500000)⟩⟩, ⟨.polynomial 125, [69, 114, 121, 30, 97], ⟨457, true, (141481/1000000)⟩⟩, ⟨.polynomial 126, [122, 30, 44, 115, 98], ⟨578, true, (180903/1000000)⟩⟩, ⟨.polynomial 135, [123, 29, 42, 2, 78], ⟨157, true, (54427/500000)⟩⟩, ⟨.polynomial 23, [39, 101, 46, 109, 83], ⟨79, true, (43337/250000)⟩⟩, ⟨.polynomial 101, [31, 75, 110, 107, 86], ⟨347, true, (134093/500000)⟩⟩, ⟨.polynomial 24, [32, 103, 111, 11, 87], ⟨378, true, (139909/500000)⟩⟩]
def state49 : List Endpoint := [⟨378, true, (139909/500000)⟩, ⟨347, true, (134093/500000)⟩, ⟨79, true, (43337/250000)⟩, ⟨157, true, (54427/500000)⟩, ⟨578, true, (180903/1000000)⟩, ⟨457, true, (141481/1000000)⟩, ⟨357, true, (87647/500000)⟩, ⟨346, true, (35333/200000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 24, [33, 104, 112, 12, 86], ⟨179, true, (38119/250000)⟩⟩, ⟨.polynomial 136, [60, 105, 13, 106, 89], ⟨678, true, (192457/1000000)⟩⟩, ⟨.polynomial 137, [74, 28, 128, 120, 101], ⟨129, true, (225261/1000000)⟩⟩, ⟨.polynomial 29, [125, 107, 54, 19, 97], ⟨479, true, (58603/500000)⟩⟩, ⟨.polynomial 103, [113, 45, 37, 23, 5, 17, 69], ⟨78, true, (72933/250000)⟩⟩, ⟨.polynomial 33, [120, 0, 119, 18, 38, 130, 105], ⟨167, true, (9751/50000)⟩⟩, ⟨.polynomial 34, [121, 45, 119, 19, 37, 131, 106], ⟨169, true, (131921/500000)⟩⟩, ⟨.polynomial 138, [24, 17, 39, 130, 124, 16, 72], ⟨268, true, (128037/1000000)⟩⟩]
def state50 : List Endpoint := [⟨268, true, (128037/1000000)⟩, ⟨169, true, (131921/500000)⟩, ⟨167, true, (9751/50000)⟩, ⟨78, true, (72933/250000)⟩, ⟨479, true, (58603/500000)⟩, ⟨129, true, (225261/1000000)⟩, ⟨678, true, (192457/1000000)⟩, ⟨179, true, (38119/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨268, true, (128037/1000000)⟩, ⟨169, true, (131921/500000)⟩, ⟨167, true, (9751/50000)⟩, ⟨479, true, (58603/500000)⟩, ⟨129, true, (225261/1000000)⟩, ⟨678, true, (192457/1000000)⟩, ⟨179, true, (38119/250000)⟩, ⟨378, true, (139909/500000)⟩, ⟨79, true, (43337/250000)⟩, ⟨157, true, (54427/500000)⟩, ⟨578, true, (180903/1000000)⟩, ⟨457, true, (141481/1000000)⟩, ⟨357, true, (87647/500000)⟩, ⟨346, true, (35333/200000)⟩, ⟨269, true, (96693/500000)⟩, ⟨126, true, (201909/1000000)⟩, ⟨236, true, (6411/62500)⟩, ⟨26, true, (78249/500000)⟩, ⟨18, true, (46203/200000)⟩, ⟨14, true, (235583/1000000)⟩, ⟨13, true, (76661/500000)⟩, ⟨489, true, (34521/200000)⟩, ⟨148, true, (274811/1000000)⟩, ⟨248, true, (8777/50000)⟩, ⟨48, true, (65313/250000)⟩, ⟨368, true, (72627/500000)⟩, ⟨358, true, (217227/1000000)⟩, ⟨36, true, (113139/1000000)⟩, ⟨234, true, (77821/500000)⟩, ⟨689, true, (75421/200000)⟩, ⟨139, true, (440793/1000000)⟩, ⟨137, true, (47617/125000)⟩, ⟨134, true, (284071/500000)⟩, ⟨247, true, (366119/1000000)⟩, ⟨124, true, (57511/100000)⟩, ⟨245, true, (421943/1000000)⟩, ⟨89, true, (275391/500000)⟩, ⟨56, true, (368437/1000000)⟩, ⟨38, true, (349963/1000000)⟩, ⟨37, true, (77681/200000)⟩, ⟨25, true, (422407/1000000)⟩, ⟨178, false, (316691/1000000)⟩, ⟨17, true, (61489/500000)⟩, ⟨478, true, (33233/250000)⟩, ⟨168, false, (68117/250000)⟩, ⟨468, true, (136341/1000000)⟩, ⟨356, true, (89691/500000)⟩, ⟨56, false, (97287/200000)⟩, ⟨457, false, (13987/62500)⟩, ⟨456, false, (160817/500000)⟩, ⟨146, true, (75719/250000)⟩, ⟨467, true, (180119/1000000)⟩, ⟨145, false, (225171/500000)⟩, ⟨134, false, (665067/1000000)⟩, ⟨389, true, (453321/1000000)⟩, ⟨237, true, (1747/6250)⟩, ⟨29, true, (3646/15625)⟩, ⟨278, false, (130683/250000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨579, false, (2200470891/10000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 39, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 60, 61, 62, 63, 64, 65, 68, 70, 72, 73, 75, 78, 80, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 36, [45, 20, 100, 32, 24, 91, 68], ⟨46, true, (11381/62500)⟩⟩, ⟨.polynomial 37, [101, 31, 30, 21, 37, 92, 69], ⟨69, true, (278677/1000000)⟩⟩, ⟨.polynomial 39, [42, 87, 97, 21, 104, 36, 54], ⟨27, true, (254647/1000000)⟩⟩, ⟨.polynomial 105, [42, 25, 10, 22, 41, 88, 56], ⟨78, true, (308547/1000000)⟩⟩, ⟨.polynomial 40, [41, 89, 88, 23, 106, 54, 56], ⟨67, true, (93641/500000)⟩⟩, ⟨.polynomial 44, [109, 8, 106, 38, 61, 90, 76], ⟨47, true, (90453/500000)⟩⟩, ⟨.polynomial 107, [93, 37, 32, 91, 99, 15, 47], ⟨345, true, (207623/1000000)⟩⟩, ⟨.polynomial 107, [94, 38, 33, 92, 100, 16, 67], ⟨178, true, (214877/1000000)⟩⟩]
def state51 : List Endpoint := [⟨178, true, (214877/1000000)⟩, ⟨345, true, (207623/1000000)⟩, ⟨47, true, (90453/500000)⟩, ⟨67, true, (93641/500000)⟩, ⟨78, true, (308547/1000000)⟩, ⟨27, true, (254647/1000000)⟩, ⟨69, true, (278677/1000000)⟩, ⟨46, true, (11381/62500)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 45, [112, 37, 12, 108, 109, 8, 52], ⟨29, true, (31163/125000)⟩⟩, ⟨.polynomial 45, [113, 38, 13, 109, 110, 9, 86], ⟨168, true, (45863/250000)⟩⟩, ⟨.polynomial 139, [45, 91, 106, 13, 108, 92, 59], ⟨279, true, (2856/15625)⟩⟩, ⟨.polynomial 140, [39, 91, 44, 65, 66, 32, 81], ⟨347, true, (28091/100000)⟩⟩, ⟨.polynomial 46, [9, 114, 107], ⟨25, true, (440647/1000000)⟩⟩, ⟨.polynomial 49, [40, 11, 102], ⟨39, true, (30301/62500)⟩⟩, ⟨.polynomial 50, [8, 116, 25], ⟨45, true, (415387/1000000)⟩⟩, ⟨.polynomial 51, [117, 10, 99], ⟨56, true, (186641/500000)⟩⟩]
def state52 : List Endpoint := [⟨56, true, (186641/500000)⟩, ⟨45, true, (415387/1000000)⟩, ⟨39, true, (30301/62500)⟩, ⟨25, true, (440647/1000000)⟩, ⟨347, true, (28091/100000)⟩, ⟨279, true, (2856/15625)⟩, ⟨168, true, (45863/250000)⟩, ⟨29, true, (31163/125000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 129, [118, 12, 26], ⟨58, true, (11649/20000)⟩⟩, ⟨.polynomial 52, [13, 25, 97], ⟨89, true, (114979/200000)⟩⟩, ⟨.polynomial 130, [34, 112, 108], ⟨237, true, (4509/15625)⟩⟩, ⟨.polynomial 54, [35, 33, 108], ⟨239, true, (194481/500000)⟩⟩, ⟨.polynomial 131, [35, 20, 10], ⟨128, true, (256699/500000)⟩⟩, ⟨.polynomial 58, [115, 21, 26], ⟨278, true, (206747/500000)⟩⟩, ⟨.polynomial 109, [35, 113, 72], ⟨134, true, (572541/1000000)⟩⟩, ⟨.polynomial 59, [11, 111, 26], ⟨349, true, (122779/250000)⟩⟩]
def state53 : List Endpoint := [⟨349, true, (122779/250000)⟩, ⟨134, true, (572541/1000000)⟩, ⟨278, true, (206747/500000)⟩, ⟨128, true, (256699/500000)⟩, ⟨239, true, (194481/500000)⟩, ⟨237, true, (4509/15625)⟩, ⟨89, true, (114979/200000)⟩, ⟨58, true, (11649/20000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 110, [36, 112, 106], ⟨359, true, (180647/500000)⟩⟩, ⟨.polynomial 60, [116, 115, 27], ⟨137, true, (19051/50000)⟩⟩, ⟨.polynomial 111, [117, 51, 16], ⟨138, true, (210853/500000)⟩⟩, ⟨.polynomial 61, [118, 116, 28], ⟨139, true, (224921/500000)⟩⟩, ⟨.polynomial 63, [35, 116, 108], ⟨389, true, (232909/500000)⟩⟩, ⟨.polynomial 64, [40, 114, 38], ⟨145, true, (68667/200000)⟩⟩, ⟨.polynomial 64, [82, 41, 115], ⟨157, false, (215861/1000000)⟩⟩, ⟨.polynomial 65, [116, 34, 37], ⟨149, true, (181341/500000)⟩⟩]
def state54 : List Endpoint := [⟨149, true, (181341/500000)⟩, ⟨157, false, (215861/1000000)⟩, ⟨145, true, (68667/200000)⟩, ⟨389, true, (232909/500000)⟩, ⟨139, true, (224921/500000)⟩, ⟨138, true, (210853/500000)⟩, ⟨137, true, (19051/50000)⟩, ⟨359, true, (180647/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 66, [83, 35, 113], ⟨469, true, (15613/40000)⟩⟩, ⟨.polynomial 112, [42, 117, 35], ⟨156, true, (198437/500000)⟩⟩, ⟨.polynomial 67, [26, 40, 114], ⟨189, true, (460353/1000000)⟩⟩, ⟨.polynomial 68, [40, 116, 115], ⟨689, true, (378457/1000000)⟩⟩, ⟨.polynomial 113, [16, 97], ⟨123, true, (3573/20000)⟩⟩, ⟨.polynomial 141, [85, 102], ⟨459, false, (142561/500000)⟩⟩, ⟨.polynomial 72, [8], ⟨134, false, (131333/200000)⟩⟩, ⟨.polynomial 72, [16], ⟨145, false, (427459/1000000)⟩⟩]
def state55 : List Endpoint := [⟨145, false, (427459/1000000)⟩, ⟨134, false, (131333/200000)⟩, ⟨459, false, (142561/500000)⟩, ⟨123, true, (3573/20000)⟩, ⟨689, true, (378457/1000000)⟩, ⟨189, true, (460353/1000000)⟩, ⟨156, true, (198437/500000)⟩, ⟨469, true, (15613/40000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨145, false, (427459/1000000)⟩, ⟨134, false, (131333/200000)⟩, ⟨459, false, (142561/500000)⟩, ⟨123, true, (3573/20000)⟩, ⟨689, true, (378457/1000000)⟩, ⟨189, true, (460353/1000000)⟩, ⟨156, true, (198437/500000)⟩, ⟨469, true, (15613/40000)⟩, ⟨149, true, (181341/500000)⟩, ⟨157, false, (215861/1000000)⟩, ⟨145, true, (68667/200000)⟩, ⟨389, true, (232909/500000)⟩, ⟨139, true, (224921/500000)⟩, ⟨138, true, (210853/500000)⟩, ⟨137, true, (19051/50000)⟩, ⟨359, true, (180647/500000)⟩, ⟨349, true, (122779/250000)⟩, ⟨134, true, (572541/1000000)⟩, ⟨278, true, (206747/500000)⟩, ⟨128, true, (256699/500000)⟩, ⟨239, true, (194481/500000)⟩, ⟨237, true, (4509/15625)⟩, ⟨89, true, (114979/200000)⟩, ⟨58, true, (11649/20000)⟩, ⟨56, true, (186641/500000)⟩, ⟨45, true, (415387/1000000)⟩, ⟨39, true, (30301/62500)⟩, ⟨25, true, (440647/1000000)⟩, ⟨347, true, (28091/100000)⟩, ⟨279, true, (2856/15625)⟩, ⟨168, true, (45863/250000)⟩, ⟨29, true, (31163/125000)⟩, ⟨178, true, (214877/1000000)⟩, ⟨345, true, (207623/1000000)⟩, ⟨47, true, (90453/500000)⟩, ⟨67, true, (93641/500000)⟩, ⟨46, true, (11381/62500)⟩, ⟨268, true, (128037/1000000)⟩, ⟨378, true, (139909/500000)⟩, ⟨157, true, (54427/500000)⟩, ⟨457, true, (141481/1000000)⟩, ⟨357, true, (87647/500000)⟩, ⟨346, true, (35333/200000)⟩, ⟨269, true, (96693/500000)⟩, ⟨126, true, (201909/1000000)⟩, ⟨26, true, (78249/500000)⟩, ⟨18, true, (46203/200000)⟩, ⟨14, true, (235583/1000000)⟩, ⟨13, true, (76661/500000)⟩, ⟨489, true, (34521/200000)⟩, ⟨148, true, (274811/1000000)⟩, ⟨248, true, (8777/50000)⟩, ⟨48, true, (65313/250000)⟩, ⟨368, true, (72627/500000)⟩, ⟨36, true, (113139/1000000)⟩, ⟨247, true, (366119/1000000)⟩, ⟨245, true, (421943/1000000)⟩, ⟨17, true, (61489/500000)⟩, ⟨478, true, (33233/250000)⟩, ⟨468, true, (136341/1000000)⟩, ⟨356, true, (89691/500000)⟩, ⟨56, false, (97287/200000)⟩, ⟨278, false, (130683/250000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 40, 47, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 73, 75, 82, 83, 85, 86, 87, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 73, [33], ⟨135, false, (792377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [83, 38, 104, 46, 35, 56, 59], ⟨467, true, (2341/12500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [82, 55, 105, 56, 49, 19, 52], ⟨146, true, (318599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [83, 56, 106, 57, 60, 17, 35], ⟨167, true, (202791/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [65, 91, 39, 109, 56, 94, 63], ⟨478, true, (133453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [82, 12, 48, 106, 112, 52, 109], ⟨16, true, (126869/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [80, 10, 49, 43, 62, 96, 95], ⟨456, true, (245917/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [81, 91, 36, 25, 107, 56], ⟨479, true, (118033/1000000)⟩⟩]
def state56 : List Endpoint := [⟨479, true, (118033/1000000)⟩, ⟨456, true, (245917/1000000)⟩, ⟨16, true, (126869/1000000)⟩, ⟨478, true, (133453/1000000)⟩, ⟨167, true, (202791/1000000)⟩, ⟨146, true, (318599/1000000)⟩, ⟨467, true, (2341/12500)⟩, ⟨135, false, (792377/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [9, 5, 102, 50, 73, 8], ⟨456, false, (38499/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [10, 6, 103, 51, 21, 17], ⟨169, true, (269617/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [11, 7, 104, 52, 81, 59, 78], ⟨689, false, (230577/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 17, 105, 71, 117, 59], ⟨36, true, (116163/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 51, 26, 53, 120, 39, 119], ⟨27, true, (32521/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [86, 9, 106, 107, 108, 54], ⟨356, true, (180403/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [87, 10, 107, 108, 15, 102], ⟨146, false, (364811/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [88, 11, 108, 109, 111, 65, 10], ⟨468, true, (69563/500000)⟩⟩]
def state57 : List Endpoint := [⟨468, true, (69563/500000)⟩, ⟨146, false, (364811/1000000)⟩, ⟨356, true, (180403/1000000)⟩, ⟨27, true, (32521/125000)⟩, ⟨36, true, (116163/1000000)⟩, ⟨689, false, (230577/500000)⟩, ⟨169, true, (269617/1000000)⟩, ⟨456, false, (38499/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [89, 12, 109, 110, 15, 25], ⟨156, false, (127073/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [83, 7, 109, 111, 34, 33], ⟨346, true, (35767/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [84, 8, 110, 112, 31, 29], ⟨368, true, (149221/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [90, 103, 110, 57, 45, 41], ⟨79, true, (2803/15625)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [91, 104, 111, 58, 32, 25], ⟨179, true, (154081/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [21, 60, 109, 61, 57, 45, 15], ⟨67, true, (194543/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [22, 61, 110, 62, 74, 45, 68], ⟨78, true, (157587/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [93, 2, 15, 111, 7, 53, 27], ⟨678, true, (197253/1000000)⟩⟩]
def state58 : List Endpoint := [⟨678, true, (197253/1000000)⟩, ⟨78, true, (157587/500000)⟩, ⟨67, true, (194543/1000000)⟩, ⟨179, true, (154081/1000000)⟩, ⟨79, true, (2803/15625)⟩, ⟨368, true, (149221/1000000)⟩, ⟨346, true, (35767/200000)⟩, ⟨156, false, (127073/250000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨678, true, (197253/1000000)⟩, ⟨78, true, (157587/500000)⟩, ⟨67, true, (194543/1000000)⟩, ⟨179, true, (154081/1000000)⟩, ⟨79, true, (2803/15625)⟩, ⟨368, true, (149221/1000000)⟩, ⟨346, true, (35767/200000)⟩, ⟨156, false, (127073/250000)⟩, ⟨468, true, (69563/500000)⟩, ⟨146, false, (364811/1000000)⟩, ⟨356, true, (180403/1000000)⟩, ⟨27, true, (32521/125000)⟩, ⟨36, true, (116163/1000000)⟩, ⟨689, false, (230577/500000)⟩, ⟨169, true, (269617/1000000)⟩, ⟨456, false, (38499/125000)⟩, ⟨479, true, (118033/1000000)⟩, ⟨456, true, (245917/1000000)⟩, ⟨16, true, (126869/1000000)⟩, ⟨167, true, (202791/1000000)⟩, ⟨146, true, (318599/1000000)⟩, ⟨467, true, (2341/12500)⟩, ⟨145, false, (427459/1000000)⟩, ⟨134, false, (131333/200000)⟩, ⟨459, false, (142561/500000)⟩, ⟨123, true, (3573/20000)⟩, ⟨689, true, (378457/1000000)⟩, ⟨145, true, (68667/200000)⟩, ⟨389, true, (232909/500000)⟩, ⟨359, true, (180647/500000)⟩, ⟨128, true, (256699/500000)⟩, ⟨239, true, (194481/500000)⟩, ⟨237, true, (4509/15625)⟩, ⟨45, true, (415387/1000000)⟩, ⟨347, true, (28091/100000)⟩, ⟨168, true, (45863/250000)⟩, ⟨29, true, (31163/125000)⟩, ⟨178, true, (214877/1000000)⟩, ⟨345, true, (207623/1000000)⟩, ⟨47, true, (90453/500000)⟩, ⟨46, true, (11381/62500)⟩, ⟨268, true, (128037/1000000)⟩, ⟨157, true, (54427/500000)⟩, ⟨269, true, (96693/500000)⟩, ⟨126, true, (201909/1000000)⟩, ⟨18, true, (46203/200000)⟩, ⟨148, true, (274811/1000000)⟩, ⟨248, true, (8777/50000)⟩, ⟨278, false, (130683/250000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 34, 35, 39, 43, 44, 45, 49, 52, 54, 55, 56, 57, 58, 60, 61, 63, 67, 68, 70, 74, 75, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 19, 73, 42, 76, 46, 8], ⟨478, true, (136143/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [14, 71, 72, 1, 19, 46, 91], ⟨17, true, (127663/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [15, 72, 73, 2, 37, 56], ⟨178, false, (313227/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 6,8, true⟩, [16, 73, 74, 3, 16], ⟨678, false, (137577/500000)⟩⟩, ⟨.polynomial 0, [15, 95, 88], ⟨25, true, (55771/125000)⟩⟩, ⟨.polynomial 115, [17, 45, 11], ⟨34, true, (238547/500000)⟩⟩, ⟨.polynomial 75, [18, 8, 85], ⟨37, true, (201853/500000)⟩⟩, ⟨.polynomial 76, [19, 96, 12], ⟨38, true, (22399/62500)⟩⟩]
def state59 : List Endpoint := [⟨38, true, (22399/62500)⟩, ⟨37, true, (201853/500000)⟩, ⟨34, true, (238547/500000)⟩, ⟨25, true, (55771/125000)⟩, ⟨678, false, (137577/500000)⟩, ⟨178, false, (313227/1000000)⟩, ⟨17, true, (127663/1000000)⟩, ⟨478, true, (136143/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 78, [99, 10, 81], ⟨56, true, (380543/1000000)⟩⟩, ⟨.polynomial 1, [10, 13, 79], ⟨89, true, (293783/500000)⟩⟩, ⟨.polynomial 2, [97, 95, 27], ⟨245, true, (431917/1000000)⟩⟩, ⟨.polynomial 116, [98, 55, 31], ⟨124, true, (153377/250000)⟩⟩, ⟨.polynomial 81, [99, 95, 33], ⟨247, true, (2333/6250)⟩⟩, ⟨.polynomial 117, [96, 54, 13], ⟨278, true, (41829/100000)⟩⟩, ⟨.polynomial 142, [55, 57, 40], ⟨289, true, (17497/25000)⟩⟩, ⟨.polynomial 82, [21, 95, 35], ⟨134, true, (295217/500000)⟩⟩]
def state60 : List Endpoint := [⟨134, true, (295217/500000)⟩, ⟨289, true, (17497/25000)⟩, ⟨278, true, (41829/100000)⟩, ⟨247, true, (2333/6250)⟩, ⟨124, true, (153377/250000)⟩, ⟨245, true, (431917/1000000)⟩, ⟨89, true, (293783/500000)⟩, ⟨56, true, (380543/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 3, [50, 93, 32], ⟨349, true, (491943/1000000)⟩⟩, ⟨.polynomial 83, [97, 96, 36], ⟨137, true, (388791/1000000)⟩⟩, ⟨.polynomial 84, [98, 23, 53], ⟨138, true, (425673/1000000)⟩⟩, ⟨.polynomial 85, [99, 97, 33], ⟨139, true, (455617/1000000)⟩⟩, ⟨.polynomial 86, [94, 36, 23], ⟨149, true, (182557/500000)⟩⟩, ⟨.polynomial 87, [42, 37, 92], ⟨469, true, (398313/1000000)⟩⟩, ⟨.polynomial 88, [64, 95, 41], ⟨156, true, (80929/200000)⟩⟩, ⟨.polynomial 132, [60, 26, 93], ⟨189, true, (230979/500000)⟩⟩]
def state61 : List Endpoint := [⟨189, true, (230979/500000)⟩, ⟨156, true, (80929/200000)⟩, ⟨469, true, (398313/1000000)⟩, ⟨149, true, (182557/500000)⟩, ⟨139, true, (455617/1000000)⟩, ⟨138, true, (425673/1000000)⟩, ⟨137, true, (388791/1000000)⟩, ⟨349, true, (491943/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 89, [24, 95, 94], ⟨689, true, (383253/1000000)⟩⟩, ⟨.polynomial 118, [57, 72, 113, 12, 73], ⟨234, true, (81659/500000)⟩⟩, ⟨.polynomial 93, [64, 7, 108, 107, 49], ⟨358, true, (1863/8000)⟩⟩, ⟨.polynomial 94, [11, 105, 10, 107, 79], ⟨346, true, (90991/500000)⟩⟩, ⟨.polynomial 119, [108, 56, 9, 106, 80], ⟨368, true, (2342/15625)⟩⟩, ⟨.polynomial 95, [23, 105, 62, 111, 80], ⟨48, true, (67811/250000)⟩⟩, ⟨.polynomial 15, [14, 106, 112, 57, 81], ⟨148, true, (17737/62500)⟩⟩, ⟨.polynomial 16, [113, 106, 14, 107, 82], ⟨489, true, (11111/62500)⟩⟩]
def state62 : List Endpoint := [⟨489, true, (11111/62500)⟩, ⟨148, true, (17737/62500)⟩, ⟨48, true, (67811/250000)⟩, ⟨368, true, (2342/15625)⟩, ⟨346, true, (90991/500000)⟩, ⟨358, true, (1863/8000)⟩, ⟨234, true, (81659/500000)⟩, ⟨689, true, (383253/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 120, [5, 107, 61, 108, 83], ⟨589, true, (9029/50000)⟩⟩, ⟨.polynomial 98, [125, 13, 123, 58, 94], ⟨13, true, (80053/500000)⟩⟩, ⟨.polynomial 20, [126, 13, 124, 22, 95], ⟨14, true, (24703/100000)⟩⟩, ⟨.polynomial 133, [127, 11, 125, 65, 96], ⟨18, true, (123103/500000)⟩⟩, ⟨.polynomial 99, [18, 5, 17, 110, 59], ⟨178, true, (22831/100000)⟩⟩, ⟨.polynomial 121, [77, 122, 28, 124, 52], ⟨26, true, (42473/250000)⟩⟩, ⟨.polynomial 122, [125, 48, 123, 10, 53], ⟨236, true, (6839/62500)⟩⟩, ⟨.polynomial 100, [126, 16, 124, 59, 54], ⟨126, true, (218387/1000000)⟩⟩]
def state63 : List Endpoint := [⟨126, true, (218387/1000000)⟩, ⟨236, true, (6839/62500)⟩, ⟨26, true, (42473/250000)⟩, ⟨178, true, (22831/100000)⟩, ⟨18, true, (123103/500000)⟩, ⟨14, true, (24703/100000)⟩, ⟨13, true, (80053/500000)⟩, ⟨589, true, (9029/50000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨126, true, (218387/1000000)⟩, ⟨236, true, (6839/62500)⟩, ⟨26, true, (42473/250000)⟩, ⟨178, true, (22831/100000)⟩, ⟨18, true, (123103/500000)⟩, ⟨14, true, (24703/100000)⟩, ⟨13, true, (80053/500000)⟩, ⟨589, true, (9029/50000)⟩, ⟨489, true, (11111/62500)⟩, ⟨148, true, (17737/62500)⟩, ⟨48, true, (67811/250000)⟩, ⟨368, true, (2342/15625)⟩, ⟨234, true, (81659/500000)⟩, ⟨689, true, (383253/1000000)⟩, ⟨189, true, (230979/500000)⟩, ⟨156, true, (80929/200000)⟩, ⟨469, true, (398313/1000000)⟩, ⟨139, true, (455617/1000000)⟩, ⟨138, true, (425673/1000000)⟩, ⟨137, true, (388791/1000000)⟩, ⟨134, true, (295217/500000)⟩, ⟨289, true, (17497/25000)⟩, ⟨278, true, (41829/100000)⟩, ⟨247, true, (2333/6250)⟩, ⟨124, true, (153377/250000)⟩, ⟨245, true, (431917/1000000)⟩, ⟨89, true, (293783/500000)⟩, ⟨56, true, (380543/1000000)⟩, ⟨38, true, (22399/62500)⟩, ⟨37, true, (201853/500000)⟩, ⟨25, true, (55771/125000)⟩, ⟨678, false, (137577/500000)⟩, ⟨178, false, (313227/1000000)⟩, ⟨17, true, (127663/1000000)⟩, ⟨478, true, (136143/1000000)⟩, ⟨78, true, (157587/500000)⟩, ⟨468, true, (69563/500000)⟩, ⟨146, false, (364811/1000000)⟩, ⟨356, true, (180403/1000000)⟩, ⟨27, true, (32521/125000)⟩, ⟨456, false, (38499/125000)⟩, ⟨167, true, (202791/1000000)⟩, ⟨146, true, (318599/1000000)⟩, ⟨467, true, (2341/12500)⟩, ⟨145, false, (427459/1000000)⟩, ⟨134, false, (131333/200000)⟩, ⟨459, false, (142561/500000)⟩, ⟨389, true, (232909/500000)⟩, ⟨239, true, (194481/500000)⟩, ⟨237, true, (4509/15625)⟩, ⟨347, true, (28091/100000)⟩, ⟨168, true, (45863/250000)⟩, ⟨29, true, (31163/125000)⟩, ⟨47, true, (90453/500000)⟩, ⟨37, false, (523489/1000000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨179, false, (396010859463/2000000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨138, false, (5922205991901/11000000000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨238, false, (38433709287/171875000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 41, 48, 49, 50, 51, 55, 59, 60, 61, 62, 63, 64, 68, 71, 72, 74, 75, 76, 79, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131, 132] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 123, [92, 77, 90, 16, 40], ⟨269, true, (102259/500000)⟩⟩, ⟨.polynomial 134, [86, 17, 84, 43, 56], ⟨346, true, (182843/1000000)⟩⟩, ⟨.polynomial 124, [31, 91, 97, 51, 76], ⟨357, true, (90843/500000)⟩⟩, ⟨.polynomial 125, [56, 92, 98, 26, 77], ⟨457, true, (36361/250000)⟩⟩, ⟨.polynomial 126, [99, 26, 39, 93, 78], ⟨578, true, (38499/200000)⟩⟩, ⟨.polynomial 135, [100, 24, 38, 2, 59], ⟨157, true, (56689/500000)⟩⟩, ⟨.polynomial 24, [25, 81, 88, 9, 66], ⟨378, true, (144921/500000)⟩⟩, ⟨.polynomial 24, [26, 82, 89, 10, 65], ⟨179, true, (78969/500000)⟩⟩]
def state64 : List Endpoint := [⟨179, true, (78969/500000)⟩, ⟨378, true, (144921/500000)⟩, ⟨157, true, (56689/500000)⟩, ⟨578, true, (38499/200000)⟩, ⟨457, true, (36361/250000)⟩, ⟨357, true, (90843/500000)⟩, ⟨346, true, (182843/1000000)⟩, ⟨269, true, (102259/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 143, [86, 83, 3, 84, 39], ⟨579, true, (19299/200000)⟩⟩, ⟨.polynomial 136, [50, 84, 12, 85, 69], ⟨678, true, (202481/1000000)⟩⟩, ⟨.polynomial 137, [62, 24, 104, 31, 80], ⟨129, true, (120401/500000)⟩⟩, ⟨.polynomial 28, [59, 86, 32, 93, 73], ⟨279, true, (184323/1000000)⟩⟩, ⟨.polynomial 29, [103, 87, 0, 20, 77], ⟨479, true, (11953/100000)⟩⟩, ⟨.polynomial 103, [92, 41, 32, 23, 63, 17, 58], ⟨78, true, (316673/1000000)⟩⟩, ⟨.polynomial 33, [99, 0, 98, 18, 33, 107, 85], ⟨167, true, (1643/8000)⟩⟩, ⟨.polynomial 34, [100, 41, 98, 19, 32, 108, 86], ⟨169, true, (278257/1000000)⟩⟩]
def state65 : List Endpoint := [⟨169, true, (278257/1000000)⟩, ⟨167, true, (1643/8000)⟩, ⟨78, true, (316673/1000000)⟩, ⟨479, true, (11953/100000)⟩, ⟨279, true, (184323/1000000)⟩, ⟨129, true, (120401/500000)⟩, ⟨678, true, (202481/1000000)⟩, ⟨579, true, (19299/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 138, [25, 17, 34, 108, 103, 16, 61], ⟨268, true, (17313/125000)⟩⟩, ⟨.polynomial 36, [53, 23, 110, 37, 27, 102, 80], ⟨46, true, (190219/1000000)⟩⟩, ⟨.polynomial 144, [114, 102, 51, 19, 57, 103, 85], ⟨36, true, (29631/250000)⟩⟩, ⟨.polynomial 145, [66, 44, 67, 100, 88, 65, 84], ⟨345, true, (213253/1000000)⟩⟩, ⟨.polynomial 39, [50, 99, 109, 25, 115, 44, 64], ⟨27, true, (284293/1000000)⟩⟩, ⟨.polynomial 105, [50, 30, 14, 26, 49, 100, 66], ⟨78, true, (334261/1000000)⟩⟩, ⟨.polynomial 40, [49, 101, 100, 27, 117, 64, 66], ⟨67, true, (205853/1000000)⟩⟩, ⟨.polynomial 106, [119, 39, 12, 5, 117, 115, 60], ⟨29, true, (250807/1000000)⟩⟩]
def state66 : List Endpoint := [⟨29, true, (250807/1000000)⟩, ⟨67, true, (205853/1000000)⟩, ⟨78, true, (334261/1000000)⟩, ⟨27, true, (284293/1000000)⟩, ⟨345, true, (213253/1000000)⟩, ⟨36, true, (29631/250000)⟩, ⟨46, true, (190219/1000000)⟩, ⟨268, true, (17313/125000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨29, true, (250807/1000000)⟩, ⟨67, true, (205853/1000000)⟩, ⟨78, true, (334261/1000000)⟩, ⟨27, true, (284293/1000000)⟩, ⟨345, true, (213253/1000000)⟩, ⟨36, true, (29631/250000)⟩, ⟨46, true, (190219/1000000)⟩, ⟨268, true, (17313/125000)⟩, ⟨169, true, (278257/1000000)⟩, ⟨167, true, (1643/8000)⟩, ⟨479, true, (11953/100000)⟩, ⟨129, true, (120401/500000)⟩, ⟨678, true, (202481/1000000)⟩, ⟨579, true, (19299/200000)⟩, ⟨179, true, (78969/500000)⟩, ⟨378, true, (144921/500000)⟩, ⟨157, true, (56689/500000)⟩, ⟨578, true, (38499/200000)⟩, ⟨457, true, (36361/250000)⟩, ⟨357, true, (90843/500000)⟩, ⟨346, true, (182843/1000000)⟩, ⟨269, true, (102259/500000)⟩, ⟨126, true, (218387/1000000)⟩, ⟨236, true, (6839/62500)⟩, ⟨26, true, (42473/250000)⟩, ⟨178, true, (22831/100000)⟩, ⟨18, true, (123103/500000)⟩, ⟨14, true, (24703/100000)⟩, ⟨13, true, (80053/500000)⟩, ⟨589, true, (9029/50000)⟩, ⟨489, true, (11111/62500)⟩, ⟨148, true, (17737/62500)⟩, ⟨48, true, (67811/250000)⟩, ⟨368, true, (2342/15625)⟩, ⟨234, true, (81659/500000)⟩, ⟨689, true, (383253/1000000)⟩, ⟨156, true, (80929/200000)⟩, ⟨469, true, (398313/1000000)⟩, ⟨137, true, (388791/1000000)⟩, ⟨247, true, (2333/6250)⟩, ⟨245, true, (431917/1000000)⟩, ⟨178, false, (313227/1000000)⟩, ⟨478, true, (136143/1000000)⟩, ⟨146, false, (364811/1000000)⟩, ⟨356, true, (180403/1000000)⟩, ⟨456, false, (38499/125000)⟩, ⟨146, true, (318599/1000000)⟩, ⟨467, true, (2341/12500)⟩, ⟨389, true, (232909/500000)⟩, ⟨237, true, (4509/15625)⟩, ⟨168, true, (45863/250000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨29, false, (74054639121/200000000000)⟩, ⟨28, false, (563252349533/1100000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 43, 47, 49, 56, 58, 61, 62, 64, 66, 67, 71, 73, 75, 79, 80, 81, 82, 83, 85, 86, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 44, [87, 10, 85, 39, 0, 71, 60], ⟨47, true, (46927/250000)⟩⟩, ⟨.polynomial 146, [5, 51, 74, 78, 80, 37, 44], ⟨358, true, (234101/1000000)⟩⟩, ⟨.polynomial 107, [75, 40, 0, 73, 81, 18, 43], ⟨345, true, (43721/200000)⟩⟩, ⟨.polynomial 45, [90, 38, 14, 87, 88, 10, 68], ⟨168, true, (23941/125000)⟩⟩, ⟨.polynomial 139, [44, 73, 86, 14, 87, 17, 49], ⟨279, true, (195649/1000000)⟩⟩, ⟨.polynomial 140, [39, 73, 44, 53, 54, 35, 64], ⟨347, true, (295257/1000000)⟩⟩, ⟨.polynomial 128, [51, 65, 88, 36, 89, 35, 41], ⟨245, false, (567279/1000000)⟩⟩, ⟨.polynomial 48, [12, 8, 83], ⟨37, true, (417377/1000000)⟩⟩]
def state67 : List Endpoint := [⟨37, true, (417377/1000000)⟩, ⟨245, false, (567279/1000000)⟩, ⟨347, true, (295257/1000000)⟩, ⟨279, true, (195649/1000000)⟩, ⟨168, true, (23941/125000)⟩, ⟨345, true, (43721/200000)⟩, ⟨358, true, (234101/1000000)⟩, ⟨47, true, (46927/250000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 50, [7, 94, 26], ⟨45, true, (53269/125000)⟩⟩, ⟨.polynomial 51, [95, 10, 79], ⟨56, true, (391853/1000000)⟩⟩, ⟨.polynomial 129, [96, 12, 27], ⟨58, true, (154939/250000)⟩⟩, ⟨.polynomial 53, [34, 93, 55], ⟨235, true, (382827/1000000)⟩⟩, ⟨.polynomial 147, [95, 33, 49], ⟨249, true, (695831/1000000)⟩⟩, ⟨.polynomial 131, [35, 20, 9], ⟨128, true, (548419/1000000)⟩⟩, ⟨.polynomial 58, [94, 21, 26], ⟨278, true, (86797/200000)⟩⟩, ⟨.polynomial 109, [35, 92, 61], ⟨134, true, (297221/500000)⟩⟩]
def state68 : List Endpoint := [⟨134, true, (297221/500000)⟩, ⟨278, true, (86797/200000)⟩, ⟨128, true, (548419/1000000)⟩, ⟨249, true, (695831/1000000)⟩, ⟨235, true, (382827/1000000)⟩, ⟨58, true, (154939/250000)⟩, ⟨56, true, (391853/1000000)⟩, ⟨45, true, (53269/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 59, [10, 90, 26], ⟨349, true, (507787/1000000)⟩⟩, ⟨.polynomial 110, [36, 91, 30], ⟨359, true, (371181/1000000)⟩⟩, ⟨.polynomial 60, [95, 94, 27], ⟨137, true, (3131/8000)⟩⟩, ⟨.polynomial 111, [96, 52, 15], ⟨138, true, (27151/62500)⟩⟩, ⟨.polynomial 61, [97, 95, 28], ⟨139, true, (464257/1000000)⟩⟩, ⟨.polynomial 63, [36, 95, 89], ⟨389, true, (237921/500000)⟩⟩, ⟨.polynomial 64, [40, 93, 38], ⟨145, true, (175911/500000)⟩⟩, ⟨.polynomial 65, [94, 33, 37], ⟨149, true, (92617/250000)⟩⟩]
def state69 : List Endpoint := [⟨149, true, (92617/250000)⟩, ⟨145, true, (175911/500000)⟩, ⟨389, true, (237921/500000)⟩, ⟨139, true, (464257/1000000)⟩, ⟨138, true, (27151/62500)⟩, ⟨137, true, (3131/8000)⟩, ⟨359, true, (371181/1000000)⟩, ⟨349, true, (507787/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 66, [71, 34, 93], ⟨469, true, (39981/100000)⟩⟩, ⟨.polynomial 67, [50, 39, 93], ⟨189, true, (29953/62500)⟩⟩, ⟨.polynomial 68, [38, 95, 94], ⟨689, true, (388481/1000000)⟩⟩, ⟨.polynomial 148, [15, 20], ⟨234, true, (170539/1000000)⟩⟩, ⟨.polynomial 72, [5], ⟨134, false, (324089/500000)⟩⟩, ⟨.polynomial 72, [13], ⟨145, false, (202779/500000)⟩⟩, ⟨.polynomial 73, [27], ⟨135, false, (156279/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [97, 38, 115, 55, 30, 70, 73], ⟨467, true, (4829/25000)⟩⟩]
def state70 : List Endpoint := [⟨467, true, (4829/25000)⟩, ⟨135, false, (156279/200000)⟩, ⟨145, false, (202779/500000)⟩, ⟨134, false, (324089/500000)⟩, ⟨234, true, (170539/1000000)⟩, ⟨689, true, (388481/1000000)⟩, ⟨189, true, (29953/62500)⟩, ⟨469, true, (39981/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨467, true, (4829/25000)⟩, ⟨135, false, (156279/200000)⟩, ⟨145, false, (202779/500000)⟩, ⟨134, false, (324089/500000)⟩, ⟨234, true, (170539/1000000)⟩, ⟨689, true, (388481/1000000)⟩, ⟨189, true, (29953/62500)⟩, ⟨469, true, (39981/100000)⟩, ⟨149, true, (92617/250000)⟩, ⟨145, true, (175911/500000)⟩, ⟨389, true, (237921/500000)⟩, ⟨139, true, (464257/1000000)⟩, ⟨138, true, (27151/62500)⟩, ⟨137, true, (3131/8000)⟩, ⟨359, true, (371181/1000000)⟩, ⟨349, true, (507787/1000000)⟩, ⟨134, true, (297221/500000)⟩, ⟨278, true, (86797/200000)⟩, ⟨128, true, (548419/1000000)⟩, ⟨249, true, (695831/1000000)⟩, ⟨58, true, (154939/250000)⟩, ⟨56, true, (391853/1000000)⟩, ⟨45, true, (53269/125000)⟩, ⟨37, true, (417377/1000000)⟩, ⟨347, true, (295257/1000000)⟩, ⟨279, true, (195649/1000000)⟩, ⟨168, true, (23941/125000)⟩, ⟨47, true, (46927/250000)⟩, ⟨27, true, (284293/1000000)⟩, ⟨36, true, (29631/250000)⟩, ⟨46, true, (190219/1000000)⟩, ⟨268, true, (17313/125000)⟩, ⟨378, true, (144921/500000)⟩, ⟨157, true, (56689/500000)⟩, ⟨457, true, (36361/250000)⟩, ⟨357, true, (90843/500000)⟩, ⟨346, true, (182843/1000000)⟩, ⟨269, true, (102259/500000)⟩, ⟨126, true, (218387/1000000)⟩, ⟨178, true, (22831/100000)⟩, ⟨18, true, (123103/500000)⟩, ⟨14, true, (24703/100000)⟩, ⟨13, true, (80053/500000)⟩, ⟨489, true, (11111/62500)⟩, ⟨148, true, (17737/62500)⟩, ⟨48, true, (67811/250000)⟩, ⟨368, true, (2342/15625)⟩, ⟨245, true, (431917/1000000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨189, false, (146742280799/250000000000)⟩, ⟨149, false, (472922185219/1000000000000)⟩, ⟨389, false, (15107725629/27500000000)⟩, ⟨137, false, (1434015881/3200000000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨249, false, (407053/500000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 31, 35, 37, 38, 39, 47, 48, 50, 51, 52, 53, 54, 57, 58, 59, 60, 62, 63, 64, 65, 72, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [61, 46, 79, 29, 41, 16, 44], ⟨146, true, (166057/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [60, 8, 38, 79, 83, 42, 81], ⟨16, true, (26339/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [58, 7, 39, 33, 49, 70, 69], ⟨456, true, (127363/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [59, 66, 28, 20, 22, 46], ⟨479, true, (30553/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [7, 3, 76, 40, 7], ⟨346, false, (27883/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [8, 4, 77, 41, 54, 7], ⟨456, false, (148179/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,7, true⟩, [9, 5, 78, 42, 19, 72], ⟨167, true, (53469/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, true⟩, [10, 6, 79, 43, 18, 15], ⟨169, true, (29103/100000)⟩⟩]
def state71 : List Endpoint := [⟨169, true, (29103/100000)⟩, ⟨167, true, (53469/250000)⟩, ⟨456, false, (148179/500000)⟩, ⟨346, false, (27883/125000)⟩, ⟨479, true, (30553/250000)⟩, ⟨456, true, (127363/500000)⟩, ⟨16, true, (26339/200000)⟩, ⟨146, true, (166057/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [11, 7, 80, 44, 62, 51, 60], ⟨689, false, (457981/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, true⟩, [10, 42, 22, 44, 58, 11], ⟨457, false, (93991/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [11, 43, 23, 45, 84, 78, 54], ⟨478, true, (137361/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,3, false⟩, [66, 4, 82, 83, 53, 34], ⟨36, true, (29961/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [67, 5, 83, 84, 85, 47], ⟨356, true, (18173/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [68, 6, 84, 85, 16, 79], ⟨146, false, (359847/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [69, 7, 85, 86, 88, 58, 3], ⟨468, true, (141801/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [65, 7, 85, 87, 31, 30], ⟨346, true, (4633/25000)⟩⟩]
def state72 : List Endpoint := [⟨346, true, (4633/25000)⟩, ⟨468, true, (141801/1000000)⟩, ⟨146, false, (359847/1000000)⟩, ⟨356, true, (18173/100000)⟩, ⟨36, true, (29961/250000)⟩, ⟨478, true, (137361/1000000)⟩, ⟨457, false, (93991/500000)⟩, ⟨689, false, (457981/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [66, 8, 86, 88, 28, 26], ⟨368, true, (153043/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [71, 80, 86, 49, 28, 23], ⟨179, true, (3993/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [20, 51, 84, 52, 48, 39, 16], ⟨67, true, (207713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [21, 52, 85, 53, 64, 39, 59], ⟨78, true, (67773/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,6, false⟩, [22, 53, 86, 54, 14, 6], ⟨467, false, (24469/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [74, 3, 17, 87, 6, 47, 26], ⟨678, true, (5079/25000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [13, 85, 86, 0, 20, 62, 102], ⟨17, true, (2062/15625)⟩⟩, ⟨.polynomial 115, [11, 53, 7], ⟨34, true, (495383/1000000)⟩⟩]
def state73 : List Endpoint := [⟨34, true, (495383/1000000)⟩, ⟨17, true, (2062/15625)⟩, ⟨678, true, (5079/25000)⟩, ⟨467, false, (24469/100000)⟩, ⟨78, true, (67773/200000)⟩, ⟨67, true, (207713/1000000)⟩, ⟨179, true, (3993/25000)⟩, ⟨368, true, (153043/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨34, true, (495383/1000000)⟩, ⟨17, true, (2062/15625)⟩, ⟨678, true, (5079/25000)⟩, ⟨467, false, (24469/100000)⟩, ⟨78, true, (67773/200000)⟩, ⟨67, true, (207713/1000000)⟩, ⟨179, true, (3993/25000)⟩, ⟨368, true, (153043/1000000)⟩, ⟨346, true, (4633/25000)⟩, ⟨146, false, (359847/1000000)⟩, ⟨356, true, (18173/100000)⟩, ⟨36, true, (29961/250000)⟩, ⟨457, false, (93991/500000)⟩, ⟨167, true, (53469/250000)⟩, ⟨456, false, (148179/500000)⟩, ⟨346, false, (27883/125000)⟩, ⟨479, true, (30553/250000)⟩, ⟨456, true, (127363/500000)⟩, ⟨146, true, (166057/500000)⟩, ⟨467, true, (4829/25000)⟩, ⟨134, false, (324089/500000)⟩, ⟨234, true, (170539/1000000)⟩, ⟨145, true, (175911/500000)⟩, ⟨389, true, (237921/500000)⟩, ⟨359, true, (371181/1000000)⟩, ⟨128, true, (548419/1000000)⟩, ⟨45, true, (53269/125000)⟩, ⟨347, true, (295257/1000000)⟩, ⟨168, true, (23941/125000)⟩, ⟨47, true, (46927/250000)⟩, ⟨27, true, (284293/1000000)⟩, ⟨268, true, (17313/125000)⟩, ⟨157, true, (56689/500000)⟩, ⟨126, true, (218387/1000000)⟩, ⟨178, true, (22831/100000)⟩, ⟨169, false, (72929/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (34571/62500)⟩, ⟨378, false, (90843/250000)⟩, ⟨289, false, (407053/500000)⟩, ⟨129, false, (73684708227/200000000000)⟩, ⟨127, false, (789947838007/2000000000000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨27, false, (1133945423/3200000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 17, 18, 19, 20, 21, 23, 24, 27, 28, 33, 34, 38, 42, 46, 48, 50, 51, 52, 55, 57, 62, 63, 72, 73, 74, 75, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 75, [11, 5, 52], ⟨37, true, (420557/1000000)⟩⟩, ⟨.polynomial 2, [59, 58, 18], ⟨245, true, (220363/500000)⟩⟩, ⟨.polynomial 116, [60, 35, 20], ⟨124, true, (643501/1000000)⟩⟩, ⟨.polynomial 81, [61, 58, 22], ⟨247, true, (9479/25000)⟩⟩, ⟨.polynomial 117, [59, 35, 6], ⟨278, true, (54333/125000)⟩⟩, ⟨.polynomial 82, [13, 58, 23], ⟨134, true, (305217/500000)⟩⟩, ⟨.polynomial 3, [33, 56, 22], ⟨349, true, (510469/1000000)⟩⟩, ⟨.polynomial 83, [60, 59, 20], ⟨137, true, (99969/250000)⟩⟩]
def state74 : List Endpoint := [⟨137, true, (99969/250000)⟩, ⟨349, true, (510469/1000000)⟩, ⟨134, true, (305217/500000)⟩, ⟨278, true, (54333/125000)⟩, ⟨247, true, (9479/25000)⟩, ⟨124, true, (643501/1000000)⟩, ⟨245, true, (220363/500000)⟩, ⟨37, true, (420557/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 84, [61, 15, 36], ⟨138, true, (437571/1000000)⟩⟩, ⟨.polynomial 86, [57, 25, 15], ⟨149, true, (93733/250000)⟩⟩, ⟨.polynomial 87, [29, 26, 56], ⟨469, true, (102093/250000)⟩⟩, ⟨.polynomial 88, [43, 58, 24], ⟨156, true, (210127/500000)⟩⟩, ⟨.polynomial 132, [46, 18, 57], ⟨189, true, (48103/100000)⟩⟩, ⟨.polynomial 94, [7, 64, 6, 66, 50], ⟨346, true, (188459/1000000)⟩⟩, ⟨.polynomial 119, [67, 37, 5, 65, 51], ⟨368, true, (76787/500000)⟩⟩, ⟨.polynomial 95, [15, 64, 41, 69, 51], ⟨48, true, (140037/500000)⟩⟩]
def state75 : List Endpoint := [⟨48, true, (140037/500000)⟩, ⟨368, true, (76787/500000)⟩, ⟨346, true, (188459/1000000)⟩, ⟨189, true, (48103/100000)⟩, ⟨156, true, (210127/500000)⟩, ⟨469, true, (102093/250000)⟩, ⟨149, true, (93733/250000)⟩, ⟨138, true, (437571/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 96, [37, 65, 14, 70, 52], ⟨248, true, (11611/62500)⟩⟩, ⟨.polynomial 15, [11, 66, 71, 39, 53], ⟨148, true, (5849/20000)⟩⟩, ⟨.polynomial 20, [80, 8, 78, 15, 58], ⟨14, true, (257079/1000000)⟩⟩, ⟨.polynomial 133, [81, 6, 79, 44, 59], ⟨18, true, (12993/50000)⟩⟩, ⟨.polynomial 122, [78, 30, 77, 6, 34], ⟨236, true, (14521/125000)⟩⟩, ⟨.polynomial 100, [79, 9, 78, 39, 35], ⟨126, true, (2361/10000)⟩⟩, ⟨.polynomial 134, [75, 11, 73, 40, 57], ⟨346, true, (37771/200000)⟩⟩, ⟨.polynomial 125, [52, 79, 84, 19, 67], ⟨457, true, (37193/250000)⟩⟩]
def state76 : List Endpoint := [⟨457, true, (37193/250000)⟩, ⟨346, true, (37771/200000)⟩, ⟨126, true, (2361/10000)⟩, ⟨236, true, (14521/125000)⟩, ⟨18, true, (12993/50000)⟩, ⟨14, true, (257079/1000000)⟩, ⟨148, true, (5849/20000)⟩, ⟨248, true, (11611/62500)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 126, [85, 19, 28, 80, 68], ⟨578, true, (203009/1000000)⟩⟩, ⟨.polynomial 23, [24, 70, 29, 75, 63], ⟨79, true, (194363/1000000)⟩⟩, ⟨.polynomial 149, [2, 72, 42, 73, 29], ⟨579, true, (102993/1000000)⟩⟩, ⟨.polynomial 31, [21, 86, 80, 11, 4, 7, 36], ⟨38, true, (14661/40000)⟩⟩, ⟨.polynomial 103, [76, 0, 20, 12, 55, 8, 48], ⟨78, true, (343743/1000000)⟩⟩, ⟨.polynomial 138, [11, 8, 20, 87, 83, 7, 49], ⟨268, true, (149071/1000000)⟩⟩, ⟨.polynomial 150, [45, 69, 81, 13, 23, 0, 19], ⟨238, false, (5401/25000)⟩⟩, ⟨.polynomial 144, [93, 83, 32, 10, 61, 84, 72], ⟨36, true, (2553/20000)⟩⟩]
def state77 : List Endpoint := [⟨36, true, (2553/20000)⟩, ⟨238, false, (5401/25000)⟩, ⟨268, true, (149071/1000000)⟩, ⟨78, true, (343743/1000000)⟩, ⟨38, true, (14661/40000)⟩, ⟨579, true, (102993/1000000)⟩, ⟨79, true, (194363/1000000)⟩, ⟨578, true, (203009/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨36, true, (2553/20000)⟩, ⟨238, false, (5401/25000)⟩, ⟨78, true, (343743/1000000)⟩, ⟨579, true, (102993/1000000)⟩, ⟨79, true, (194363/1000000)⟩, ⟨578, true, (203009/1000000)⟩, ⟨457, true, (37193/250000)⟩, ⟨346, true, (37771/200000)⟩, ⟨18, true, (12993/50000)⟩, ⟨14, true, (257079/1000000)⟩, ⟨148, true, (5849/20000)⟩, ⟨368, true, (76787/500000)⟩, ⟨189, true, (48103/100000)⟩, ⟨349, true, (510469/1000000)⟩, ⟨245, true, (220363/500000)⟩, ⟨457, false, (93991/500000)⟩, ⟨456, false, (148179/500000)⟩, ⟨146, true, (166057/500000)⟩, ⟨389, true, (237921/500000)⟩, ⟨359, true, (371181/1000000)⟩, ⟨45, true, (53269/125000)⟩, ⟨289, false, (407053/500000)⟩, ⟨89, false, (374283655579/500000000000)⟩, ⟨38, false, (948074585841/2200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 3, 5, 6, 7, 8, 9, 12, 13, 14, 17, 19, 25, 30, 44, 46, 50, 55, 56, 58, 71, 74, 75, 77, 80, 81, 83, 84, 85, 89, 90, 91, 92, 93] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 151, [14, 27, 30, 13, 31, 19, 16], ⟨239, true, (207487/500000)⟩⟩, ⟨.polynomial 152, [23, 16, 25, 21, 5, 27, 3], ⟨459, false, (241487/1000000)⟩⟩, ⟨.polynomial 145, [20, 16, 1, 28, 3, 0, 23], ⟨345, true, (240923/1000000)⟩⟩, ⟨.polynomial 153, [11, 6, 15, 37, 36, 8, 25], ⟨157, true, (3773/31250)⟩⟩, ⟨.polynomial 109, [11, 33, 21], ⟨134, true, (613969/1000000)⟩⟩, ⟨.polynomial 64, [11, 30, 1], ⟨145, true, (90627/250000)⟩⟩, ⟨.polynomial 72, [0], ⟨134, false, (159373/250000)⟩⟩, ⟨.polynomial 72, [2], ⟨145, false, (386031/1000000)⟩⟩]
def state78 : List Endpoint := [⟨145, false, (386031/1000000)⟩, ⟨134, false, (159373/250000)⟩, ⟨145, true, (90627/250000)⟩, ⟨134, true, (613969/1000000)⟩, ⟨157, true, (3773/31250)⟩, ⟨345, true, (240923/1000000)⟩, ⟨459, false, (241487/1000000)⟩, ⟨239, true, (207487/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 73, [5], ⟨135, false, (759077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [32, 20, 41, 9, 18, 4, 19], ⟨146, true, (13783/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [3, 0, 39, 17, 3], ⟨346, false, (199917/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,5, true⟩, [4, 1, 40, 18, 8, 2], ⟨356, false, (2029/10000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, false⟩, [4, 8, 37, 18, 1, 0, 41], ⟨367, false, (87931/1000000)⟩⟩]
def state79 : List Endpoint := [⟨367, false, (87931/1000000)⟩, ⟨356, false, (2029/10000)⟩, ⟨346, false, (199917/1000000)⟩, ⟨146, true, (13783/40000)⟩, ⟨135, false, (759077/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact false_of_endpoints (index := areaIndex (3,6,7))
    (l := 41) (u := 0) (low := (93/1000)) (high := (87931/1000000))
    hstate79 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(198269/400000),true⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨11,(240561/687500),true⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmmppmmmpl.bounds_hold p hc hcut0 hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmpll
