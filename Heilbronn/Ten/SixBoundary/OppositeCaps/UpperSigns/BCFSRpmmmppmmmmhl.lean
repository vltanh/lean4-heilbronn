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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmppmmmmh

/-! The scalar contradiction of the BC/FS route Rpmmmppmmmmhl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmmhl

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

def splitBox : Box := [((30973/250000),(71813/125000)), ((61817/500000),(263459/500000)), ((606021/1000000),(437127/500000)), ((212237/500000),(437127/500000)), ((606021/1000000),(437127/500000)), ((212237/500000),(650291/1000000)), ((289937/1000000),(727943/1000000)), ((30973/250000),(93617/200000)), ((7818/15625),(725639/1000000)), ((574187/1000000),(167967/200000)), ((773077/1000000),1), ((134689/1000000),(528219/1000000)), ((61817/500000),(101271/200000)), ((367867/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (3,7,9) true, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) false] ++ base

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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-28717708689/100000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3111787439/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-71380601/3125000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((56384949381/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((5776828707/250000000000))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((17765137323/200000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-23089603189/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-18186544917/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-23230632097/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((784609169/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((38375123479/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((29345763/1953125000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb19 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb12
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((335802630281/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (5,2,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (85343766907/125000000000)⟩, ⟨159, false, (10800033153/25000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨478, false, (1154756791/3125000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨145, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨359, false, (37531/50000)⟩, ⟨358, false, (393979/1000000)⟩, ⟨357, false, (186951/500000)⟩, ⟨135, false, (437127/500000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨259, false, (37531/50000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨124, false, (384150568017/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨239, false, (37531/50000)⟩, ⟨235, false, (37531/50000)⟩, ⟨14, false, (526399/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨34, false, (1673123273/2000000000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (68866036021/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (212237/500000)⟩, ⟨345, true, (62873/500000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (23089603189/100000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (161907223629/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (28717708689/100000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (85343766907/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((85343766907/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (10800033153/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((10800033153/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (82887169539/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((82887169539/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (169166070087/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((169166070087/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (1154756791/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((1154756791/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (287763/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((287763/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (287763/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((287763/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (72039100561/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((72039100561/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (37531/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((37531/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (393979/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((393979/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (186951/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((186951/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (437127/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((437127/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (407853882149/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((407853882149/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (216245605509/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((216245605509/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (438183/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((438183/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (259094770569/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((259094770569/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (39699921897/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((39699921897/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (37531/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((37531/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (94098434347/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((94098434347/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (438183/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((438183/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (288047921639/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((288047921639/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (384150568017/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((384150568017/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (335802630281/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((335802630281/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (37531/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((37531/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (37531/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((37531/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (526399/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((526399/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (109290863603/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((109290863603/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (437127/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((437127/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (1673123273/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((1673123273/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (131092602201/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((131092602201/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (56878160031/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((56878160031/100000000000))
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
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (68866036021/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-68866036021/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (212237/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-212237/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (62873/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-62873/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (23089603189/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-23089603189/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (212237/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-212237/500000))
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
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (161907223629/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-161907223629/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (28717708689/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-28717708689/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,7,8⟩
def clause : Clause := [[(-1,[12, 278]), (1,[27, 128]), (-1,[28, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,1,8,9⟩
def clause : Clause := [[(-1,[134, 489]), (-1,[348, 149]), (1,[349, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 4 0 5 6 8
def clause : Clause := [[(-1,[56, 248]), (1,[568, 24]), (-1,[68, 245]), (-1,[58, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (-1,[479, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨4,2,7,8,9⟩
def clause : Clause := [[(-1,[247, 489]), (-1,[248, 479]), (1,[249, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 4 9 2 5 7 8
def clause : Clause := [[(-1,[257, 489]), (1,[578, 249]), (-1,[278, 459]), (-1,[258, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (-1,[17, 245]), (1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 4 7 3 5 1 8
def clause : Clause := [[(-1,[135, 478]), (1,[158, 347]), (-1,[138, 457]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 1 7 3 4 8 9
def clause : Clause := [[(-1,[348, 179]), (-1,[489, 137]), (-1,[389, 147]), (1,[349, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C42.terms (by simpa [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.1
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C44.terms (by
      have h := p.upper_area.2
      norm_num [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 69, 43], ⟨125, true, (6514/15625)⟩⟩, ⟨.polynomial 1, [103, 93, 101, 98, 34], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [103, 70, 102, 76, 24], ⟨29, true, (58889/500000)⟩⟩, ⟨.polynomial 3, [103, 68, 101, 72, 20], ⟨27, true, (28453/200000)⟩⟩, ⟨.polynomial 4, [85, 78, 84, 79, 19], ⟨234, true, (51627/500000)⟩⟩, ⟨.polynomial 5, [83, 78, 82, 4, 28], ⟨126, true, (29127/250000)⟩⟩, ⟨.polynomial 6, [83, 76, 80, 79, 29], ⟨269, true, (26947/200000)⟩⟩, ⟨.polynomial 7, [104, 69, 101, 71, 37], ⟨358, true, (7443/62500)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (7443/62500)⟩, ⟨269, true, (26947/200000)⟩, ⟨126, true, (29127/250000)⟩, ⟨234, true, (51627/500000)⟩, ⟨27, true, (28453/200000)⟩, ⟨29, true, (58889/500000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨125, true, (6514/15625)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 61, 68, 67, 15], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 9, [4, 53, 83, 71, 22], ⟨248, true, (2861/25000)⟩⟩, ⟨.polynomial 10, [73, 54, 72, 57, 23], ⟨148, true, (176993/1000000)⟩⟩, ⟨.polynomial 11, [108, 83, 101, 95, 44], ⟨357, true, (131143/1000000)⟩⟩, ⟨.polynomial 12, [112, 59, 98, 90, 28], ⟨14, true, (126253/1000000)⟩⟩, ⟨.polynomial 12, [113, 60, 99, 91, 39], ⟨129, true, (31071/250000)⟩⟩, ⟨.polynomial 13, [12, 55, 100, 75, 21], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 14, [110, 55, 105, 70, 26], ⟨67, true, (591/6250)⟩⟩]
def state1 : List Endpoint := [⟨67, true, (591/6250)⟩, ⟨15, true, (21567/200000)⟩, ⟨129, true, (31071/250000)⟩, ⟨14, true, (126253/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (176993/1000000)⟩, ⟨248, true, (2861/25000)⟩, ⟨356, true, (131143/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [92, 51, 81, 61, 20], ⟨279, true, (28087/200000)⟩⟩, ⟨.polynomial 16, [111, 67, 106, 79, 27], ⟨48, true, (17787/125000)⟩⟩, ⟨.polynomial 17, [96, 103, 7, 117, 8, 106, 35], ⟨46, true, (6551/62500)⟩⟩, ⟨.polynomial 18, [66, 118, 5, 0, 93, 107, 41], ⟨69, true, (134733/1000000)⟩⟩, ⟨.polynomial 19, [10, 0, 64, 119, 94, 105, 35], ⟨46, true, (7553/62500)⟩⟩, ⟨.polynomial 20, [100, 106, 94, 3, 98, 110, 53], ⟨456, true, (121831/1000000)⟩⟩, ⟨.polynomial 21, [113, 12, 107, 101, 111, 99, 56], ⟨568, true, (63761/500000)⟩⟩, ⟨.polynomial 22, [82, 95, 78, 22, 81, 96, 48], ⟨167, true, (48871/500000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (48871/500000)⟩, ⟨568, true, (63761/500000)⟩, ⟨456, true, (121831/1000000)⟩, ⟨46, true, (7553/62500)⟩, ⟨69, true, (134733/1000000)⟩, ⟨46, true, (6551/62500)⟩, ⟨48, true, (17787/125000)⟩, ⟨279, true, (28087/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [83, 94, 77, 23, 80, 97, 49], ⟨169, true, (120787/1000000)⟩⟩, ⟨.polynomial 24, [60, 104, 69, 97, 70, 96, 43], ⟨478, true, (51851/500000)⟩⟩, ⟨.polynomial 25, [13, 14, 74, 123, 113, 90, 38], ⟨47, true, (5307/50000)⟩⟩, ⟨.polynomial 26, [101, 112, 120, 93, 24, 73, 61], ⟨689, true, (147017/1000000)⟩⟩, ⟨.polynomial 27, [89, 113, 13, 82, 26, 5, 57], ⟨168, true, (3149/31250)⟩⟩, ⟨.polynomial 28, [107, 64, 76, 94, 15, 3, 49], ⟨178, true, (74287/500000)⟩⟩, ⟨.polynomial 29, [91, 65, 87, 68, 22, 66, 32], ⟨379, true, (122533/1000000)⟩⟩, ⟨.polynomial 30, [27, 121, 103], ⟨25, true, (65653/200000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (65653/200000)⟩, ⟨379, true, (122533/1000000)⟩, ⟨178, true, (74287/500000)⟩, ⟨168, true, (3149/31250)⟩, ⟨689, true, (147017/1000000)⟩, ⟨47, true, (5307/50000)⟩, ⟨478, true, (51851/500000)⟩, ⟨169, true, (120787/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨25, true, (65653/200000)⟩, ⟨379, true, (122533/1000000)⟩, ⟨178, true, (74287/500000)⟩, ⟨168, true, (3149/31250)⟩, ⟨689, true, (147017/1000000)⟩, ⟨47, true, (5307/50000)⟩, ⟨478, true, (51851/500000)⟩, ⟨169, true, (120787/1000000)⟩, ⟨167, true, (48871/500000)⟩, ⟨456, true, (121831/1000000)⟩, ⟨46, true, (7553/62500)⟩, ⟨279, true, (28087/200000)⟩, ⟨67, true, (591/6250)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (126253/1000000)⟩, ⟨357, true, (131143/1000000)⟩, ⟨148, true, (176993/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨358, true, (7443/62500)⟩, ⟨269, true, (26947/200000)⟩, ⟨126, true, (29127/250000)⟩, ⟨27, true, (28453/200000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨159, false, (10800033153/25000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨478, false, (1154756791/3125000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨145, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨359, false, (37531/50000)⟩, ⟨135, false, (437127/500000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨124, false, (384150568017/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨239, false, (37531/50000)⟩, ⟨14, false, (526399/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (68866036021/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (212237/500000)⟩, ⟨345, true, (62873/500000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (23089603189/100000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 91, 93, 94, 95, 96, 97, 98, 99, 101, 104, 105, 106, 108, 109, 110, 113, 114, 115, 117, 118, 119, 122, 126, 128, 129, 130, 131, 132, 134] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [5, 91, 65], ⟨45, true, (14607/50000)⟩⟩, ⟨.polynomial 32, [92, 13, 57], ⟨56, true, (3507/12500)⟩⟩, ⟨.polynomial 33, [89, 82, 19], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 34, [86, 83, 12], ⟨245, true, (307831/1000000)⟩⟩, ⟨.polynomial 35, [80, 23, 8], ⟨289, true, (11711/31250)⟩⟩, ⟨.polynomial 36, [20, 6, 59], ⟨359, true, (86669/250000)⟩⟩, ⟨.polynomial 37, [76, 75, 14], ⟨137, true, (141871/500000)⟩⟩, ⟨.polynomial 38, [77, 75, 10], ⟨138, true, (17923/62500)⟩⟩]
def state4 : List Endpoint := [⟨138, true, (17923/62500)⟩, ⟨137, true, (141871/500000)⟩, ⟨359, true, (86669/250000)⟩, ⟨289, true, (11711/31250)⟩, ⟨245, true, (307831/1000000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨56, true, (3507/12500)⟩, ⟨45, true, (14607/50000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [78, 75, 15], ⟨139, true, (306787/1000000)⟩⟩, ⟨.polynomial 40, [15, 69, 61], ⟨489, true, (144851/500000)⟩⟩, ⟨.polynomial 41, [96, 50], ⟨234, true, (60941/500000)⟩⟩, ⟨.polynomial 42, [24], ⟨13, true, (21567/200000)⟩⟩, ⟨.polynomial 43, [78], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 44, [84], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [65, 97, 24, 110, 64, 59], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 98, 25, 111, 107, 100, 87], ⟨368, true, (118069/1000000)⟩⟩]
def state5 : List Endpoint := [⟨368, true, (118069/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (21567/200000)⟩, ⟨234, true, (60941/500000)⟩, ⟨489, true, (144851/500000)⟩, ⟨139, true, (306787/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 95, 107, 37, 110, 13], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [66, 93, 105, 113, 16, 13, 81], ⟨456, true, (160687/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 94, 106, 114, 23, 100, 24], ⟨467, true, (132763/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 36, 17, 112, 108, 10, 76], ⟨169, true, (161607/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [66, 4, 108, 113, 34, 93, 36], ⟨146, true, (185641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [67, 5, 109, 114, 111, 14, 23], ⟨167, true, (3373/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [67, 87, 113, 27, 111, 83, 79], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [8, 79, 35, 114, 115, 41, 7], ⟨378, true, (1433/10000)⟩⟩]
def state6 : List Endpoint := [⟨378, true, (1433/10000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (3373/25000)⟩, ⟨146, true, (185641/1000000)⟩, ⟨169, true, (161607/1000000)⟩, ⟨467, true, (132763/1000000)⟩, ⟨456, true, (160687/1000000)⟩, ⟨357, true, (34071/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [67, 91, 43, 111, 99, 0, 76], ⟨678, true, (125073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 7, 105, 108, 122, 39, 38], ⟨16, true, (49829/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [68, 8, 106, 109, 64, 54], ⟨156, false, (78/125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,5, false⟩, [68, 6, 47, 110, 77, 72, 40], ⟨56, false, (296713/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [66, 87, 106, 107, 17, 102, 101], ⟨347, true, (160449/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [66, 32, 105, 49, 40, 6, 81], ⟨679, true, (20839/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 90, 31, 1, 18, 44, 119], ⟨17, true, (49843/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [63, 90, 24, 14, 129, 31, 128], ⟨27, true, (42339/250000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (42339/250000)⟩, ⟨17, true, (49843/500000)⟩, ⟨679, true, (20839/200000)⟩, ⟨347, true, (160449/1000000)⟩, ⟨56, false, (296713/500000)⟩, ⟨156, false, (78/125)⟩, ⟨16, true, (49829/500000)⟩, ⟨678, true, (125073/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨27, true, (42339/250000)⟩, ⟨17, true, (49843/500000)⟩, ⟨679, true, (20839/200000)⟩, ⟨56, false, (296713/500000)⟩, ⟨156, false, (78/125)⟩, ⟨16, true, (49829/500000)⟩, ⟨678, true, (125073/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (3373/25000)⟩, ⟨169, true, (161607/1000000)⟩, ⟨467, true, (132763/1000000)⟩, ⟨456, true, (160687/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (60941/500000)⟩, ⟨489, true, (144851/500000)⟩, ⟨139, true, (306787/1000000)⟩, ⟨138, true, (17923/62500)⟩, ⟨359, true, (86669/250000)⟩, ⟨289, true, (11711/31250)⟩, ⟨56, true, (3507/12500)⟩, ⟨379, true, (122533/1000000)⟩, ⟨168, true, (3149/31250)⟩, ⟨46, true, (7553/62500)⟩, ⟨15, true, (21567/200000)⟩, ⟨148, true, (176993/1000000)⟩, ⟨358, true, (7443/62500)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨159, false, (10800033153/25000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨478, false, (1154756791/3125000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨145, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨359, false, (37531/50000)⟩, ⟨135, false, (437127/500000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨124, false, (384150568017/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨239, false, (37531/50000)⟩, ⟨14, false, (526399/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (68866036021/200000000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (212237/500000)⟩, ⟨345, true, (62873/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 26, 27, 30, 33, 35, 42, 45, 48, 50, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 102, 103, 104, 105, 106, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120, 121, 123, 125, 126, 127, 129, 130] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [38, 61, 23, 12, 76, 70, 17], ⟨478, true, (128713/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [38, 25, 14, 75, 96, 95, 94], ⟨26, true, (61507/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [38, 11, 75, 76, 77, 22], ⟨356, true, (28053/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [39, 12, 76, 77, 79, 30, 20], ⟨468, true, (8177/62500)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [40, 13, 77, 78, 32, 69, 64], ⟨568, true, (171/1000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,9, true⟩, [41, 14, 78, 79, 43, 35], ⟨569, false, (303253/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [41, 72, 74, 77, 31, 28, 11], ⟨67, true, (66157/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [41, 14, 74, 75, 22, 43], ⟨137, false, (149871/250000)⟩⟩]
def state8 : List Endpoint := [⟨137, false, (149871/250000)⟩, ⟨67, true, (66157/500000)⟩, ⟨569, false, (303253/500000)⟩, ⟨568, true, (171/1000)⟩, ⟨468, true, (8177/62500)⟩, ⟨356, true, (28053/200000)⟩, ⟨26, true, (61507/500000)⟩, ⟨478, true, (128713/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [40, 67, 75, 7, 91, 29], ⟨279, true, (18361/125000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [3, 11, 70, 72, 79, 5, 26], ⟨478, true, (64481/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [39, 69, 71, 72, 85, 29, 28], ⟨137, true, (68993/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [40, 70, 72, 73, 8, 24, 84], ⟨367, true, (25713/250000)⟩⟩, ⟨.polynomial 45, [104, 65], ⟨58, true, (400129/1000000)⟩⟩, ⟨.polynomial 46, [88, 50], ⟨158, true, (384071/1000000)⟩⟩, ⟨.polynomial 47, [2, 77], ⟨35, true, (351351/500000)⟩⟩, ⟨.polynomial 48, [95, 17], ⟨249, true, (140809/200000)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (140809/200000)⟩, ⟨35, true, (351351/500000)⟩, ⟨158, true, (384071/1000000)⟩, ⟨58, true, (400129/1000000)⟩, ⟨367, true, (25713/250000)⟩, ⟨137, true, (68993/200000)⟩, ⟨478, true, (64481/500000)⟩, ⟨279, true, (18361/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 49, [4, 79], ⟨135, true, (351351/500000)⟩⟩, ⟨.polynomial 50, [17, 107, 98], ⟨25, true, (88839/250000)⟩⟩, ⟨.polynomial 51, [109, 106, 31], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 52, [109, 12, 82], ⟨56, true, (159157/500000)⟩⟩, ⟨.polynomial 53, [107, 102, 17], ⟨235, true, (65253/200000)⟩⟩, ⟨.polynomial 54, [105, 103, 32], ⟨245, true, (346687/1000000)⟩⟩, ⟨.polynomial 55, [106, 102, 32], ⟨247, true, (318763/1000000)⟩⟩, ⟨.polynomial 56, [105, 102, 18], ⟨258, true, (357/1000)⟩⟩]
def state10 : List Endpoint := [⟨258, true, (357/1000)⟩, ⟨247, true, (318763/1000000)⟩, ⟨245, true, (346687/1000000)⟩, ⟨235, true, (65253/200000)⟩, ⟨56, true, (159157/500000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (88839/250000)⟩, ⟨135, true, (351351/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [105, 15, 85], ⟨259, true, (41611/125000)⟩⟩, ⟨.polynomial 58, [105, 104, 31], ⟨278, true, (311073/1000000)⟩⟩, ⟨.polynomial 59, [38, 49, 87], ⟨359, true, (351817/1000000)⟩⟩, ⟨.polynomial 60, [101, 40, 51], ⟨138, true, (311837/1000000)⟩⟩, ⟨.polynomial 61, [102, 101, 37], ⟨139, true, (347607/1000000)⟩⟩, ⟨.polynomial 62, [97, 96, 36], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 63, [20, 97, 89], ⟨489, true, (157481/500000)⟩⟩, ⟨.polynomial 64, [97, 94, 39], ⟨156, true, (8023/25000)⟩⟩]
def state11 : List Endpoint := [⟨156, true, (8023/25000)⟩, ⟨489, true, (157481/500000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (347607/1000000)⟩, ⟨138, true, (311837/1000000)⟩, ⟨359, true, (351817/1000000)⟩, ⟨278, true, (311073/1000000)⟩, ⟨259, true, (41611/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [127, 58, 126, 17, 89], ⟨13, true, (54623/500000)⟩⟩, ⟨.polynomial 6, [117, 8, 17, 115, 82], ⟨269, true, (35897/250000)⟩⟩, ⟨.polynomial 65, [112, 6, 110, 17, 49], ⟨358, true, (5801/40000)⟩⟩, ⟨.polynomial 8, [18, 108, 8, 109, 71], ⟨356, true, (14213/100000)⟩⟩, ⟨.polynomial 66, [52, 106, 14, 112, 50], ⟨248, true, (17801/125000)⟩⟩, ⟨.polynomial 67, [14, 6, 0, 104, 83], ⟨478, true, (64837/500000)⟩⟩, ⟨.polynomial 68, [115, 108, 114, 110, 52], ⟨148, true, (1069/5000)⟩⟩, ⟨.polynomial 11, [24, 120, 129, 18, 96], ⟨357, true, (69343/500000)⟩⟩]
def state12 : List Endpoint := [⟨357, true, (69343/500000)⟩, ⟨148, true, (1069/5000)⟩, ⟨478, true, (64837/500000)⟩, ⟨248, true, (17801/125000)⟩, ⟨356, true, (14213/100000)⟩, ⟨358, true, (5801/40000)⟩, ⟨269, true, (35897/250000)⟩, ⟨13, true, (54623/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨357, true, (69343/500000)⟩, ⟨148, true, (1069/5000)⟩, ⟨478, true, (64837/500000)⟩, ⟨248, true, (17801/125000)⟩, ⟨356, true, (14213/100000)⟩, ⟨358, true, (5801/40000)⟩, ⟨269, true, (35897/250000)⟩, ⟨13, true, (54623/500000)⟩, ⟨156, true, (8023/25000)⟩, ⟨489, true, (157481/500000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨139, true, (347607/1000000)⟩, ⟨138, true, (311837/1000000)⟩, ⟨359, true, (351817/1000000)⟩, ⟨278, true, (311073/1000000)⟩, ⟨258, true, (357/1000)⟩, ⟨247, true, (318763/1000000)⟩, ⟨245, true, (346687/1000000)⟩, ⟨56, true, (159157/500000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (88839/250000)⟩, ⟨135, true, (351351/500000)⟩, ⟨249, true, (140809/200000)⟩, ⟨35, true, (351351/500000)⟩, ⟨158, true, (384071/1000000)⟩, ⟨58, true, (400129/1000000)⟩, ⟨137, true, (68993/200000)⟩, ⟨137, false, (149871/250000)⟩, ⟨67, true, (66157/500000)⟩, ⟨569, false, (303253/500000)⟩, ⟨568, true, (171/1000)⟩, ⟨468, true, (8177/62500)⟩, ⟨26, true, (61507/500000)⟩, ⟨27, true, (42339/250000)⟩, ⟨17, true, (49843/500000)⟩, ⟨56, false, (296713/500000)⟩, ⟨156, false, (78/125)⟩, ⟨16, true, (49829/500000)⟩, ⟨678, true, (125073/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨379, true, (122533/1000000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨478, false, (1154756791/3125000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨145, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨359, false, (37531/50000)⟩, ⟨135, false, (437127/500000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨124, false, (384150568017/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨239, false, (37531/50000)⟩, ⟨14, false, (526399/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (212237/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 32, 33, 34, 35, 36, 38, 40, 41, 43, 44, 45, 46, 47, 53, 54, 55, 63, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 134, 135] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [21, 81, 5, 83, 45], ⟨345, true, (127659/1000000)⟩⟩, ⟨.polynomial 12, [100, 11, 97, 93, 58], ⟨14, true, (2043/15625)⟩⟩, ⟨.polynomial 12, [101, 12, 98, 94, 67], ⟨129, true, (128713/1000000)⟩⟩, ⟨.polynomial 13, [10, 79, 99, 24, 53], ⟨15, true, (27359/250000)⟩⟩, ⟨.polynomial 15, [20, 77, 18, 82, 51], ⟨279, true, (79257/500000)⟩⟩, ⟨.polynomial 17, [97, 100, 6, 37, 8, 42, 63], ⟨46, true, (25179/200000)⟩⟩, ⟨.polynomial 18, [16, 38, 3, 0, 28, 43, 68], ⟨69, true, (161099/1000000)⟩⟩, ⟨.polynomial 19, [10, 0, 16, 39, 29, 102, 63], ⟨46, true, (72551/500000)⟩⟩]
def state13 : List Endpoint := [⟨46, true, (72551/500000)⟩, ⟨69, true, (161099/1000000)⟩, ⟨46, true, (25179/200000)⟩, ⟨279, true, (79257/500000)⟩, ⟨15, true, (27359/250000)⟩, ⟨129, true, (128713/1000000)⟩, ⟨14, true, (2043/15625)⟩, ⟨345, true, (127659/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 70, [84, 106, 19, 26, 21, 45, 61], ⟨69, true, (2207/12500)⟩⟩, ⟨.polynomial 71, [30, 41, 5, 103, 16, 99, 77], ⟨126, true, (122137/1000000)⟩⟩, ⟨.polynomial 72, [91, 104, 15, 101, 96, 100, 51], ⟨268, true, (20121/200000)⟩⟩, ⟨.polynomial 25, [9, 11, 90, 34, 45, 10, 64], ⟨47, true, (3439/31250)⟩⟩, ⟨.polynomial 73, [15, 96, 21, 106, 34, 52, 68], ⟨346, true, (143389/1000000)⟩⟩, ⟨.polynomial 74, [102, 22, 27, 93, 28, 91, 73], ⟨578, true, (104319/1000000)⟩⟩, ⟨.polynomial 75, [95, 40, 19, 93, 100, 91, 55], ⟨178, true, (177183/1000000)⟩⟩, ⟨.polynomial 27, [36, 110, 11, 55, 22, 45, 83], ⟨168, true, (55449/500000)⟩⟩]
def state14 : List Endpoint := [⟨168, true, (55449/500000)⟩, ⟨178, true, (177183/1000000)⟩, ⟨578, true, (104319/1000000)⟩, ⟨346, true, (143389/1000000)⟩, ⟨47, true, (3439/31250)⟩, ⟨268, true, (20121/200000)⟩, ⟨126, true, (122137/1000000)⟩, ⟨69, true, (2207/12500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [15, 0, 99, 56, 37, 47, 58], ⟨568, true, (38567/200000)⟩⟩, ⟨.polynomial 77, [40, 56, 13, 60, 24, 91, 70], ⟨79, true, (6093/50000)⟩⟩, ⟨.polynomial 29, [39, 91, 30, 92, 23, 57, 63], ⟨379, true, (13449/100000)⟩⟩, ⟨.polynomial 78, [51, 114, 8], ⟨28, true, (316619/1000000)⟩⟩, ⟨.polynomial 79, [118, 12, 7], ⟨34, true, (381491/1000000)⟩⟩, ⟨.polynomial 80, [119, 12, 105], ⟨39, true, (1133/3125)⟩⟩, ⟨.polynomial 31, [10, 119, 104], ⟨45, true, (18503/62500)⟩⟩, ⟨.polynomial 81, [11, 5, 101], ⟨49, true, (81227/250000)⟩⟩]
def state15 : List Endpoint := [⟨49, true, (81227/250000)⟩, ⟨45, true, (18503/62500)⟩, ⟨39, true, (1133/3125)⟩, ⟨34, true, (381491/1000000)⟩, ⟨28, true, (316619/1000000)⟩, ⟨379, true, (13449/100000)⟩, ⟨79, true, (6093/50000)⟩, ⟨568, true, (38567/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 33, [118, 114, 28], ⟨235, true, (32813/100000)⟩⟩, ⟨.polynomial 82, [115, 14, 8], ⟨258, true, (9661/25000)⟩⟩, ⟨.polynomial 83, [115, 21, 100], ⟨259, true, (172257/500000)⟩⟩, ⟨.polynomial 84, [115, 16, 65], ⟨278, true, (159339/500000)⟩⟩, ⟨.polynomial 36, [28, 9, 102], ⟨359, true, (11443/31250)⟩⟩, ⟨.polynomial 38, [114, 69, 13], ⟨138, true, (321967/1000000)⟩⟩, ⟨.polynomial 40, [32, 108, 103], ⟨489, true, (157837/500000)⟩⟩, ⟨.polynomial 85, [17, 105, 104], ⟨589, true, (290319/1000000)⟩⟩]
def state16 : List Endpoint := [⟨589, true, (290319/1000000)⟩, ⟨489, true, (157837/500000)⟩, ⟨138, true, (321967/1000000)⟩, ⟨359, true, (11443/31250)⟩, ⟨278, true, (159339/500000)⟩, ⟨259, true, (172257/500000)⟩, ⟨258, true, (9661/25000)⟩, ⟨235, true, (32813/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 42, [28], ⟨13, true, (27359/250000)⟩⟩, ⟨.polynomial 44, [32], ⟨135, false, (872341/1000000)⟩⟩, ⟨.polynomial 44, [55], ⟨345, false, (148649/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [107, 126, 27, 67, 54, 128, 121], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [107, 125, 133, 69, 59, 11], ⟨357, true, (69469/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [108, 126, 134, 70, 62, 11], ⟨578, true, (21203/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [108, 27, 133, 70, 15, 55, 119], ⟨456, true, (85197/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [109, 28, 134, 71, 37, 131, 40], ⟨146, true, (196739/1000000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (196739/1000000)⟩, ⟨456, true, (85197/500000)⟩, ⟨578, true, (21203/200000)⟩, ⟨357, true, (69469/500000)⟩, ⟨368, true, (15181/125000)⟩, ⟨345, false, (148649/500000)⟩, ⟨135, false, (872341/1000000)⟩, ⟨13, true, (27359/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [110, 29, 135, 72, 28, 56, 42], ⟨467, true, (148419/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [111, 30, 136, 73, 17, 63, 10], ⟨469, true, (47601/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [110, 46, 60, 140, 138, 53, 118], ⟨169, true, (185701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [110, 7, 138, 141, 77, 69, 28], ⟨167, true, (77309/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [110, 126, 141, 32, 140, 54, 120], ⟨179, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,4, false⟩, [80, 120, 73, 142, 24, 44, 32], ⟨347, true, (169903/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 3,8, false⟩, [81, 121, 74, 143, 65, 51, 10], ⟨378, true, (38831/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [111, 131, 53, 141, 19, 0, 120], ⟨678, true, (132883/1000000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (132883/1000000)⟩, ⟨378, true, (38831/250000)⟩, ⟨347, true, (169903/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (77309/500000)⟩, ⟨169, true, (185701/1000000)⟩, ⟨469, true, (47601/125000)⟩, ⟨467, true, (148419/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨678, true, (132883/1000000)⟩, ⟨347, true, (169903/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (77309/500000)⟩, ⟨169, true, (185701/1000000)⟩, ⟨469, true, (47601/125000)⟩, ⟨467, true, (148419/1000000)⟩, ⟨146, true, (196739/1000000)⟩, ⟨456, true, (85197/500000)⟩, ⟨578, true, (21203/200000)⟩, ⟨357, true, (69469/500000)⟩, ⟨368, true, (15181/125000)⟩, ⟨345, false, (148649/500000)⟩, ⟨135, false, (872341/1000000)⟩, ⟨13, true, (27359/250000)⟩, ⟨589, true, (290319/1000000)⟩, ⟨489, true, (157837/500000)⟩, ⟨138, true, (321967/1000000)⟩, ⟨359, true, (11443/31250)⟩, ⟨259, true, (172257/500000)⟩, ⟨39, true, (1133/3125)⟩, ⟨28, true, (316619/1000000)⟩, ⟨379, true, (13449/100000)⟩, ⟨168, true, (55449/500000)⟩, ⟨346, true, (143389/1000000)⟩, ⟨268, true, (20121/200000)⟩, ⟨126, true, (122137/1000000)⟩, ⟨69, true, (2207/12500)⟩, ⟨46, true, (72551/500000)⟩, ⟨279, true, (79257/500000)⟩, ⟨15, true, (27359/250000)⟩, ⟨14, true, (2043/15625)⟩, ⟨345, true, (127659/1000000)⟩, ⟨148, true, (1069/5000)⟩, ⟨248, true, (17801/125000)⟩, ⟨356, true, (14213/100000)⟩, ⟨358, true, (5801/40000)⟩, ⟨156, true, (8023/25000)⟩, ⟨139, true, (347607/1000000)⟩, ⟨56, true, (159157/500000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (88839/250000)⟩, ⟨135, true, (351351/500000)⟩, ⟨249, true, (140809/200000)⟩, ⟨35, true, (351351/500000)⟩, ⟨158, true, (384071/1000000)⟩, ⟨137, true, (68993/200000)⟩, ⟨137, false, (149871/250000)⟩, ⟨569, false, (303253/500000)⟩, ⟨156, false, (78/125)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨478, false, (1154756791/3125000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨145, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨359, false, (37531/50000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (212237/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 26, 28, 29, 32, 35, 37, 38, 39, 40, 43, 44, 46, 47, 49, 51, 52, 53, 56, 59, 66, 67, 68, 69, 70, 71, 72, 74, 75, 77, 84, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 111, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 147, 148] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [68, 8, 92, 93, 100, 31, 30], ⟨16, true, (100503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [69, 9, 93, 94, 44, 20], ⟨269, true, (72599/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [66, 25, 27, 28, 31, 4, 77], ⟨679, true, (108943/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [63, 83, 25, 4, 17, 34, 101], ⟨17, true, (50549/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [17, 41, 91, 39, 16, 60], ⟨456, false, (205907/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [18, 84, 51, 15, 106, 46, 105], ⟨27, true, (49187/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 4,8, true⟩, [65, 82, 28, 16, 94, 89, 22], ⟨478, true, (16777/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [65, 30, 18, 94, 108, 107, 28], ⟨26, true, (25817/200000)⟩⟩]
def state19 : List Endpoint := [⟨26, true, (25817/200000)⟩, ⟨478, true, (16777/125000)⟩, ⟨27, true, (49187/250000)⟩, ⟨456, false, (205907/500000)⟩, ⟨17, true, (50549/500000)⟩, ⟨679, true, (108943/1000000)⟩, ⟨269, true, (72599/500000)⟩, ⟨16, true, (100503/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [65, 12, 94, 95, 50, 26], ⟨356, true, (72033/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [66, 13, 95, 96, 97, 42, 25], ⟨468, true, (69647/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [67, 14, 96, 97, 46, 55, 25], ⟨568, true, (196827/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 90, 92, 95, 39, 50, 10], ⟨67, true, (71453/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [65, 87, 92, 5, 36, 23, 98], ⟨367, true, (20767/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [62, 16, 90, 92, 45, 102, 37], ⟨347, true, (1089/6250)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 4,8, true⟩, [62, 11, 90, 91, 97, 4, 30], ⟨478, true, (67121/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [66, 90, 91, 24, 59, 55, 35], ⟨37, true, (7349/20000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (7349/20000)⟩, ⟨478, true, (67121/500000)⟩, ⟨347, true, (1089/6250)⟩, ⟨367, true, (20767/200000)⟩, ⟨67, true, (71453/500000)⟩, ⟨568, true, (196827/1000000)⟩, ⟨468, true, (69647/500000)⟩, ⟨356, true, (72033/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [67, 91, 92, 25, 58, 33, 54], ⟨137, true, (377809/1000000)⟩⟩, ⟨.polynomial 47, [4, 94], ⟨35, true, (140737/200000)⟩⟩, ⟨.polynomial 48, [108, 15], ⟨249, true, (708793/1000000)⟩⟩, ⟨.polynomial 49, [6, 96], ⟨135, true, (140737/200000)⟩⟩, ⟨.polynomial 50, [14, 119, 111], ⟨25, true, (95687/250000)⟩⟩, ⟨.polynomial 52, [120, 9, 98], ⟨56, true, (164453/500000)⟩⟩, ⟨.polynomial 53, [118, 114, 13], ⟨235, true, (165033/500000)⟩⟩, ⟨.polynomial 86, [119, 21, 109], ⟨239, true, (165599/500000)⟩⟩]
def state21 : List Endpoint := [⟨239, true, (165599/500000)⟩, ⟨235, true, (165033/500000)⟩, ⟨56, true, (164453/500000)⟩, ⟨25, true, (95687/250000)⟩, ⟨135, true, (140737/200000)⟩, ⟨249, true, (708793/1000000)⟩, ⟨35, true, (140737/200000)⟩, ⟨137, true, (377809/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨239, true, (165599/500000)⟩, ⟨235, true, (165033/500000)⟩, ⟨56, true, (164453/500000)⟩, ⟨25, true, (95687/250000)⟩, ⟨135, true, (140737/200000)⟩, ⟨249, true, (708793/1000000)⟩, ⟨35, true, (140737/200000)⟩, ⟨137, true, (377809/1000000)⟩, ⟨37, true, (7349/20000)⟩, ⟨478, true, (67121/500000)⟩, ⟨347, true, (1089/6250)⟩, ⟨568, true, (196827/1000000)⟩, ⟨468, true, (69647/500000)⟩, ⟨356, true, (72033/500000)⟩, ⟨26, true, (25817/200000)⟩, ⟨27, true, (49187/250000)⟩, ⟨456, false, (205907/500000)⟩, ⟨17, true, (50549/500000)⟩, ⟨679, true, (108943/1000000)⟩, ⟨16, true, (100503/1000000)⟩, ⟨678, true, (132883/1000000)⟩, ⟨179, true, (15181/125000)⟩, ⟨167, true, (77309/500000)⟩, ⟨169, true, (185701/1000000)⟩, ⟨469, true, (47601/125000)⟩, ⟨467, true, (148419/1000000)⟩, ⟨146, true, (196739/1000000)⟩, ⟨456, true, (85197/500000)⟩, ⟨357, true, (69469/500000)⟩, ⟨368, true, (15181/125000)⟩, ⟨345, false, (148649/500000)⟩, ⟨135, false, (872341/1000000)⟩, ⟨379, true, (13449/100000)⟩, ⟨168, true, (55449/500000)⟩, ⟨346, true, (143389/1000000)⟩, ⟨268, true, (20121/200000)⟩, ⟨69, true, (2207/12500)⟩, ⟨15, true, (27359/250000)⟩, ⟨345, true, (127659/1000000)⟩, ⟨248, true, (17801/125000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨478, false, (1154756791/3125000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 46, 47, 48, 49, 51, 54, 56, 58, 71, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 54, [81, 80, 27], ⟨245, true, (178197/500000)⟩⟩, ⟨.polynomial 55, [82, 79, 26], ⟨247, true, (334419/1000000)⟩⟩, ⟨.polynomial 56, [82, 37, 13], ⟨258, true, (12201/31250)⟩⟩, ⟨.polynomial 58, [81, 38, 23], ⟨278, true, (40811/125000)⟩⟩, ⟨.polynomial 87, [38, 80, 30], ⟨134, true, (54141/125000)⟩⟩, ⟨.polynomial 59, [33, 37, 70], ⟨359, true, (91607/250000)⟩⟩, ⟨.polynomial 60, [82, 35, 39], ⟨138, true, (162673/500000)⟩⟩, ⟨.polynomial 61, [83, 82, 30], ⟨139, true, (371701/1000000)⟩⟩]
def state22 : List Endpoint := [⟨139, true, (371701/1000000)⟩, ⟨138, true, (162673/500000)⟩, ⟨359, true, (91607/250000)⟩, ⟨134, true, (54141/125000)⟩, ⟨278, true, (40811/125000)⟩, ⟨258, true, (12201/31250)⟩, ⟨247, true, (334419/1000000)⟩, ⟨245, true, (178197/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 62, [78, 77, 29], ⟨149, true, (38431/125000)⟩⟩, ⟨.polynomial 63, [18, 78, 73], ⟨489, true, (160121/500000)⟩⟩, ⟨.polynomial 64, [78, 76, 32], ⟨156, true, (170309/500000)⟩⟩, ⟨.polynomial 88, [77, 76, 29], ⟨569, true, (294943/1000000)⟩⟩, ⟨.polynomial 1, [101, 49, 100, 18, 74], ⟨13, true, (54797/500000)⟩⟩, ⟨.polynomial 4, [96, 18, 13, 52, 64], ⟨234, true, (32259/250000)⟩⟩, ⟨.polynomial 89, [20, 90, 1, 27, 45], ⟨36, true, (46559/500000)⟩⟩, ⟨.polynomial 65, [53, 8, 92, 19, 56], ⟨358, true, (148371/1000000)⟩⟩]
def state23 : List Endpoint := [⟨358, true, (148371/1000000)⟩, ⟨36, true, (46559/500000)⟩, ⟨234, true, (32259/250000)⟩, ⟨13, true, (54797/500000)⟩, ⟨569, true, (294943/1000000)⟩, ⟨156, true, (170309/500000)⟩, ⟨489, true, (160121/500000)⟩, ⟨149, true, (38431/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 8, [20, 91, 10, 92, 63], ⟨356, true, (18029/125000)⟩⟩, ⟨.polynomial 66, [3, 89, 16, 94, 47], ⟨248, true, (3037/20000)⟩⟩, ⟨.polynomial 67, [16, 8, 0, 87, 73], ⟨478, true, (138317/1000000)⟩⟩, ⟨.polynomial 68, [14, 91, 96, 93, 49], ⟨148, true, (111383/500000)⟩⟩, ⟨.polynomial 11, [26, 99, 107, 21, 82], ⟨357, true, (139331/1000000)⟩⟩, ⟨.polynomial 69, [25, 93, 5, 95, 64], ⟨345, true, (25779/200000)⟩⟩, ⟨.polynomial 12, [110, 13, 108, 104, 74], ⟨14, true, (65679/500000)⟩⟩, ⟨.polynomial 13, [10, 90, 109, 27, 70], ⟨15, true, (21923/200000)⟩⟩]
def state24 : List Endpoint := [⟨15, true, (21923/200000)⟩, ⟨14, true, (65679/500000)⟩, ⟨345, true, (25779/200000)⟩, ⟨357, true, (139331/1000000)⟩, ⟨148, true, (111383/500000)⟩, ⟨478, true, (138317/1000000)⟩, ⟨248, true, (3037/20000)⟩, ⟨356, true, (18029/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 90, [105, 12, 104, 48, 40], ⟨269, true, (38151/250000)⟩⟩, ⟨.polynomial 15, [23, 89, 21, 94, 70], ⟨279, true, (83167/500000)⟩⟩, ⟨.polynomial 19, [8, 62, 16, 40, 31, 111, 77], ⟨46, true, (7649/50000)⟩⟩, ⟨.polynomial 70, [94, 12, 19, 29, 21, 46, 58], ⟨69, true, (192289/1000000)⟩⟩, ⟨.polynomial 91, [5, 107, 98, 31, 45, 27, 82], ⟨47, true, (6961/62500)⟩⟩, ⟨.polynomial 72, [101, 113, 13, 110, 106, 109, 59], ⟨268, true, (104597/1000000)⟩⟩, ⟨.polynomial 73, [12, 105, 20, 114, 35, 59, 81], ⟨346, true, (148323/1000000)⟩⟩, ⟨.polynomial 74, [110, 21, 27, 102, 28, 100, 86], ⟨578, true, (110063/1000000)⟩⟩]
def state25 : List Endpoint := [⟨578, true, (110063/1000000)⟩, ⟨346, true, (148323/1000000)⟩, ⟨268, true, (104597/1000000)⟩, ⟨47, true, (6961/62500)⟩, ⟨69, true, (192289/1000000)⟩, ⟨46, true, (7649/50000)⟩, ⟨279, true, (83167/500000)⟩, ⟨269, true, (38151/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 75, [104, 39, 16, 102, 109, 100, 62], ⟨178, true, (19369/100000)⟩⟩, ⟨.polynomial 27, [37, 118, 9, 62, 20, 44, 92], ⟨168, true, (28689/250000)⟩⟩, ⟨.polynomial 76, [12, 0, 108, 63, 38, 46, 75], ⟨568, true, (203459/1000000)⟩⟩, ⟨.polynomial 92, [15, 110, 28, 59, 112, 58, 76], ⟨689, true, (224523/1000000)⟩⟩, ⟨.polynomial 77, [42, 57, 12, 68, 23, 101, 67], ⟨79, true, (2531/20000)⟩⟩, ⟨.polynomial 29, [41, 101, 30, 102, 21, 58, 80], ⟨379, true, (137197/1000000)⟩⟩, ⟨.polynomial 78, [52, 123, 8], ⟨28, true, (163341/500000)⟩⟩, ⟨.polynomial 93, [24, 124, 68], ⟨38, true, (153783/500000)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (153783/500000)⟩, ⟨28, true, (163341/500000)⟩, ⟨379, true, (137197/1000000)⟩, ⟨79, true, (2531/20000)⟩, ⟨689, true, (224523/1000000)⟩, ⟨568, true, (203459/1000000)⟩, ⟨168, true, (28689/250000)⟩, ⟨178, true, (19369/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨38, true, (153783/500000)⟩, ⟨28, true, (163341/500000)⟩, ⟨379, true, (137197/1000000)⟩, ⟨79, true, (2531/20000)⟩, ⟨689, true, (224523/1000000)⟩, ⟨568, true, (203459/1000000)⟩, ⟨168, true, (28689/250000)⟩, ⟨178, true, (19369/100000)⟩, ⟨578, true, (110063/1000000)⟩, ⟨346, true, (148323/1000000)⟩, ⟨268, true, (104597/1000000)⟩, ⟨47, true, (6961/62500)⟩, ⟨69, true, (192289/1000000)⟩, ⟨46, true, (7649/50000)⟩, ⟨279, true, (83167/500000)⟩, ⟨269, true, (38151/250000)⟩, ⟨15, true, (21923/200000)⟩, ⟨14, true, (65679/500000)⟩, ⟨345, true, (25779/200000)⟩, ⟨357, true, (139331/1000000)⟩, ⟨148, true, (111383/500000)⟩, ⟨478, true, (138317/1000000)⟩, ⟨248, true, (3037/20000)⟩, ⟨356, true, (18029/125000)⟩, ⟨36, true, (46559/500000)⟩, ⟨156, true, (170309/500000)⟩, ⟨139, true, (371701/1000000)⟩, ⟨247, true, (334419/1000000)⟩, ⟨245, true, (178197/500000)⟩, ⟨56, true, (164453/500000)⟩, ⟨25, true, (95687/250000)⟩, ⟨135, true, (140737/200000)⟩, ⟨249, true, (708793/1000000)⟩, ⟨35, true, (140737/200000)⟩, ⟨137, true, (377809/1000000)⟩, ⟨37, true, (7349/20000)⟩, ⟨347, true, (1089/6250)⟩, ⟨26, true, (25817/200000)⟩, ⟨27, true, (49187/250000)⟩, ⟨17, true, (50549/500000)⟩, ⟨146, true, (196739/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 32, 38, 39, 42, 43, 44, 45, 46, 47, 48, 50, 54, 55, 57, 66, 69, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [24, 12, 76], ⟨39, true, (378407/1000000)⟩⟩, ⟨.polynomial 31, [12, 89, 75], ⟨45, true, (9293/31250)⟩⟩, ⟨.polynomial 81, [13, 5, 72], ⟨49, true, (165463/500000)⟩⟩, ⟨.polynomial 33, [88, 84, 26], ⟨235, true, (41279/125000)⟩⟩, ⟨.polynomial 94, [89, 19, 80], ⟨239, true, (84651/250000)⟩⟩, ⟨.polynomial 82, [86, 15, 10], ⟨258, true, (12533/31250)⟩⟩, ⟨.polynomial 95, [15, 83, 46], ⟨134, true, (219031/500000)⟩⟩, ⟨.polynomial 36, [26, 9, 73], ⟨359, true, (46191/125000)⟩⟩]
def state27 : List Endpoint := [⟨359, true, (46191/125000)⟩, ⟨134, true, (219031/500000)⟩, ⟨258, true, (12533/31250)⟩, ⟨239, true, (84651/250000)⟩, ⟨235, true, (41279/125000)⟩, ⟨49, true, (165463/500000)⟩, ⟨45, true, (9293/31250)⟩, ⟨39, true, (378407/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 38, [85, 49, 14], ⟨138, true, (82301/250000)⟩⟩, ⟨.polynomial 40, [30, 79, 74], ⟨489, true, (324317/1000000)⟩⟩, ⟨.polynomial 42, [26], ⟨13, true, (21923/200000)⟩⟩, ⟨.polynomial 43, [4], ⟨145, false, (280969/500000)⟩⟩, ⟨.polynomial 44, [30], ⟨135, false, (174221/200000)⟩⟩, ⟨.polynomial 44, [44], ⟨345, false, (59263/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [78, 96, 27, 51, 14, 98, 92], ⟨368, true, (121919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [78, 95, 103, 53, 48, 11], ⟨357, true, (69677/500000)⟩⟩]
def state28 : List Endpoint := [⟨357, true, (69677/500000)⟩, ⟨368, true, (121919/1000000)⟩, ⟨345, false, (59263/200000)⟩, ⟨135, false, (174221/200000)⟩, ⟨145, false, (280969/500000)⟩, ⟨13, true, (21923/200000)⟩, ⟨489, true, (324317/1000000)⟩, ⟨138, true, (82301/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [78, 26, 102, 53, 14, 44, 89], ⟨456, true, (3473/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 27, 103, 54, 34, 100, 37], ⟨146, true, (200029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 28, 104, 55, 29, 45, 39], ⟨467, true, (153959/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [81, 29, 105, 56, 16, 51, 9], ⟨469, true, (388397/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [82, 30, 106, 57, 23, 34, 85], ⟨679, true, (2779/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [81, 44, 50, 45, 108, 47, 89], ⟨169, true, (197851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [82, 6, 110, 57, 109, 48, 90], ⟨179, true, (122647/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [82, 8, 109, 47, 62, 57, 30], ⟨167, true, (2562/15625)⟩⟩]
def state29 : List Endpoint := [⟨167, true, (2562/15625)⟩, ⟨179, true, (122647/1000000)⟩, ⟨169, true, (197851/1000000)⟩, ⟨679, true, (2779/25000)⟩, ⟨469, true, (388397/1000000)⟩, ⟨467, true, (153959/1000000)⟩, ⟨146, true, (200029/1000000)⟩, ⟨456, true, (3473/20000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [82, 7, 105, 106, 113, 41, 40], ⟨16, true, (25153/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [83, 8, 106, 107, 80, 13], ⟨156, false, (622119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [82, 96, 40, 53, 48, 16], ⟨478, true, (4371/31250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [77, 97, 29, 63, 16, 44, 114], ⟨17, true, (20269/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 53, 105, 51, 14, 16], ⟨456, false, (199041/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 98, 63, 13, 119, 59, 118], ⟨27, true, (218667/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [79, 36, 15, 107, 120, 119, 31], ⟨26, true, (130709/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [79, 9, 107, 108, 62, 23], ⟨356, true, (2893/20000)⟩⟩]
def state30 : List Endpoint := [⟨356, true, (2893/20000)⟩, ⟨26, true, (130709/1000000)⟩, ⟨27, true, (218667/1000000)⟩, ⟨456, false, (199041/500000)⟩, ⟨17, true, (20269/200000)⟩, ⟨478, true, (4371/31250)⟩, ⟨156, false, (622119/1000000)⟩, ⟨16, true, (25153/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [80, 10, 108, 109, 110, 52, 22], ⟨468, true, (141667/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [80, 10, 103, 104, 0, 39, 37], ⟨678, true, (34557/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [80, 99, 104, 7, 43, 19, 110], ⟨367, true, (52289/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [9, 11, 102, 104, 53, 28, 44], ⟨347, true, (5563/31250)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [81, 43, 44, 105, 65, 11, 122], ⟨67, true, (149137/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [81, 102, 103, 45, 70, 37, 36], ⟨37, true, (186471/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [82, 103, 104, 46, 69, 29, 64], ⟨137, true, (48383/125000)⟩⟩, ⟨.polynomial 47, [4, 106], ⟨35, true, (176107/250000)⟩⟩]
def state31 : List Endpoint := [⟨35, true, (176107/250000)⟩, ⟨137, true, (48383/125000)⟩, ⟨37, true, (186471/500000)⟩, ⟨67, true, (149137/1000000)⟩, ⟨347, true, (5563/31250)⟩, ⟨367, true, (52289/500000)⟩, ⟨678, true, (34557/250000)⟩, ⟨468, true, (141667/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨35, true, (176107/250000)⟩, ⟨137, true, (48383/125000)⟩, ⟨37, true, (186471/500000)⟩, ⟨67, true, (149137/1000000)⟩, ⟨347, true, (5563/31250)⟩, ⟨367, true, (52289/500000)⟩, ⟨678, true, (34557/250000)⟩, ⟨468, true, (141667/1000000)⟩, ⟨356, true, (2893/20000)⟩, ⟨26, true, (130709/1000000)⟩, ⟨27, true, (218667/1000000)⟩, ⟨456, false, (199041/500000)⟩, ⟨17, true, (20269/200000)⟩, ⟨478, true, (4371/31250)⟩, ⟨16, true, (25153/250000)⟩, ⟨167, true, (2562/15625)⟩, ⟨179, true, (122647/1000000)⟩, ⟨169, true, (197851/1000000)⟩, ⟨679, true, (2779/25000)⟩, ⟨469, true, (388397/1000000)⟩, ⟨467, true, (153959/1000000)⟩, ⟨146, true, (200029/1000000)⟩, ⟨456, true, (3473/20000)⟩, ⟨357, true, (69677/500000)⟩, ⟨368, true, (121919/1000000)⟩, ⟨345, false, (59263/200000)⟩, ⟨135, false, (174221/200000)⟩, ⟨258, true, (12533/31250)⟩, ⟨239, true, (84651/250000)⟩, ⟨379, true, (137197/1000000)⟩, ⟨568, true, (203459/1000000)⟩, ⟨168, true, (28689/250000)⟩, ⟨346, true, (148323/1000000)⟩, ⟨268, true, (104597/1000000)⟩, ⟨69, true, (192289/1000000)⟩, ⟨15, true, (21923/200000)⟩, ⟨345, true, (25779/200000)⟩, ⟨248, true, (3037/20000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 34, 35, 42, 45, 46, 49, 50, 52, 56, 58, 62, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 48, [75, 18], ⟨249, true, (71101/100000)⟩⟩, ⟨.polynomial 49, [6, 64], ⟨135, true, (176107/250000)⟩⟩, ⟨.polynomial 50, [12, 86, 78], ⟨25, true, (404667/1000000)⟩⟩, ⟨.polynomial 52, [87, 6, 66], ⟨56, true, (335137/1000000)⟩⟩, ⟨.polynomial 53, [85, 81, 12], ⟨235, true, (6613/20000)⟩⟩, ⟨.polynomial 96, [86, 80, 10], ⟨237, true, (145289/500000)⟩⟩, ⟨.polynomial 54, [84, 83, 28], ⟨245, true, (7193/20000)⟩⟩, ⟨.polynomial 55, [85, 82, 27], ⟨247, true, (339959/1000000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (339959/1000000)⟩, ⟨245, true, (7193/20000)⟩, ⟨237, true, (145289/500000)⟩, ⟨235, true, (6613/20000)⟩, ⟨56, true, (335137/1000000)⟩, ⟨25, true, (404667/1000000)⟩, ⟨135, true, (176107/250000)⟩, ⟨249, true, (71101/100000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 58, [83, 41, 14], ⟨278, true, (13433/40000)⟩⟩, ⟨.polynomial 87, [41, 82, 30], ⟨134, true, (55169/125000)⟩⟩, ⟨.polynomial 59, [33, 39, 72], ⟨359, true, (369551/1000000)⟩⟩, ⟨.polynomial 60, [84, 35, 42], ⟨138, true, (13187/40000)⟩⟩, ⟨.polynomial 61, [85, 84, 29], ⟨139, true, (383851/1000000)⟩⟩, ⟨.polynomial 62, [80, 79, 29], ⟨149, true, (308647/1000000)⟩⟩, ⟨.polynomial 63, [27, 80, 75], ⟨489, true, (20367/62500)⟩⟩, ⟨.polynomial 64, [80, 78, 30], ⟨156, true, (21873/62500)⟩⟩]
def state33 : List Endpoint := [⟨156, true, (21873/62500)⟩, ⟨489, true, (20367/62500)⟩, ⟨149, true, (308647/1000000)⟩, ⟨139, true, (383851/1000000)⟩, ⟨138, true, (13187/40000)⟩, ⟨359, true, (369551/1000000)⟩, ⟨134, true, (55169/125000)⟩, ⟨278, true, (13433/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 88, [79, 78, 34], ⟨569, true, (7429/25000)⟩⟩, ⟨.polynomial 1, [103, 52, 102, 17, 76], ⟨13, true, (54859/500000)⟩⟩, ⟨.polynomial 4, [98, 17, 46, 55, 66], ⟨234, true, (134123/1000000)⟩⟩, ⟨.polynomial 89, [19, 92, 1, 27, 45], ⟨36, true, (5839/62500)⟩⟩, ⟨.polynomial 65, [56, 8, 94, 18, 59], ⟨358, true, (149799/1000000)⟩⟩, ⟨.polynomial 8, [19, 93, 10, 94, 65], ⟨356, true, (144753/1000000)⟩⟩, ⟨.polynomial 66, [3, 91, 15, 96, 47], ⟨248, true, (154973/1000000)⟩⟩, ⟨.polynomial 67, [15, 8, 0, 89, 75], ⟨478, true, (142857/1000000)⟩⟩]
def state34 : List Endpoint := [⟨478, true, (142857/1000000)⟩, ⟨248, true, (154973/1000000)⟩, ⟨356, true, (144753/1000000)⟩, ⟨358, true, (149799/1000000)⟩, ⟨36, true, (5839/62500)⟩, ⟨234, true, (134123/1000000)⟩, ⟨13, true, (54859/500000)⟩, ⟨569, true, (7429/25000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 68, [14, 93, 98, 95, 49], ⟨148, true, (113043/500000)⟩⟩, ⟨.polynomial 11, [25, 101, 109, 20, 84], ⟨357, true, (13951/100000)⟩⟩, ⟨.polynomial 69, [24, 95, 5, 97, 67], ⟨345, true, (129459/1000000)⟩⟩, ⟨.polynomial 12, [112, 13, 110, 106, 76], ⟨14, true, (131573/1000000)⟩⟩, ⟨.polynomial 13, [10, 92, 111, 26, 72], ⟨15, true, (27433/250000)⟩⟩, ⟨.polynomial 90, [107, 12, 106, 48, 40], ⟨269, true, (160159/1000000)⟩⟩, ⟨.polynomial 97, [24, 96, 22, 59, 77], ⟨279, true, (170327/1000000)⟩⟩, ⟨.polynomial 19, [8, 65, 16, 40, 30, 113, 79], ⟨46, true, (158059/1000000)⟩⟩]
def state35 : List Endpoint := [⟨46, true, (158059/1000000)⟩, ⟨279, true, (170327/1000000)⟩, ⟨269, true, (160159/1000000)⟩, ⟨15, true, (27433/250000)⟩, ⟨14, true, (131573/1000000)⟩, ⟨345, true, (129459/1000000)⟩, ⟨357, true, (13951/100000)⟩, ⟨148, true, (113043/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 70, [96, 12, 19, 28, 21, 46, 58], ⟨69, true, (100167/500000)⟩⟩, ⟨.polynomial 91, [5, 109, 100, 30, 45, 26, 84], ⟨47, true, (22933/200000)⟩⟩, ⟨.polynomial 71, [32, 43, 5, 115, 16, 111, 90], ⟨126, true, (64331/500000)⟩⟩, ⟨.polynomial 72, [104, 116, 14, 113, 109, 112, 60], ⟨268, true, (6587/62500)⟩⟩, ⟨.polynomial 73, [13, 108, 21, 117, 35, 60, 84], ⟨346, true, (74971/500000)⟩⟩, ⟨.polynomial 74, [113, 22, 28, 105, 64, 103, 89], ⟨578, true, (112779/1000000)⟩⟩, ⟨.polynomial 75, [107, 39, 17, 105, 112, 103, 63], ⟨178, true, (39537/200000)⟩⟩, ⟨.polynomial 27, [37, 121, 10, 63, 21, 69, 95], ⟨168, true, (115771/1000000)⟩⟩]
def state36 : List Endpoint := [⟨168, true, (115771/1000000)⟩, ⟨178, true, (39537/200000)⟩, ⟨578, true, (112779/1000000)⟩, ⟨346, true, (74971/500000)⟩, ⟨268, true, (6587/62500)⟩, ⟨126, true, (64331/500000)⟩, ⟨47, true, (22933/200000)⟩, ⟨69, true, (100167/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨168, true, (115771/1000000)⟩, ⟨178, true, (39537/200000)⟩, ⟨578, true, (112779/1000000)⟩, ⟨346, true, (74971/500000)⟩, ⟨268, true, (6587/62500)⟩, ⟨126, true, (64331/500000)⟩, ⟨47, true, (22933/200000)⟩, ⟨69, true, (100167/500000)⟩, ⟨46, true, (158059/1000000)⟩, ⟨279, true, (170327/1000000)⟩, ⟨269, true, (160159/1000000)⟩, ⟨15, true, (27433/250000)⟩, ⟨14, true, (131573/1000000)⟩, ⟨345, true, (129459/1000000)⟩, ⟨357, true, (13951/100000)⟩, ⟨148, true, (113043/500000)⟩, ⟨478, true, (142857/1000000)⟩, ⟨248, true, (154973/1000000)⟩, ⟨356, true, (144753/1000000)⟩, ⟨358, true, (149799/1000000)⟩, ⟨36, true, (5839/62500)⟩, ⟨13, true, (54859/500000)⟩, ⟨156, true, (21873/62500)⟩, ⟨139, true, (383851/1000000)⟩, ⟨138, true, (13187/40000)⟩, ⟨247, true, (339959/1000000)⟩, ⟨245, true, (7193/20000)⟩, ⟨56, true, (335137/1000000)⟩, ⟨25, true, (404667/1000000)⟩, ⟨135, true, (176107/250000)⟩, ⟨249, true, (71101/100000)⟩, ⟨35, true, (176107/250000)⟩, ⟨137, true, (48383/125000)⟩, ⟨37, true, (186471/500000)⟩, ⟨347, true, (5563/31250)⟩, ⟨468, true, (141667/1000000)⟩, ⟨26, true, (130709/1000000)⟩, ⟨27, true, (218667/1000000)⟩, ⟨17, true, (20269/200000)⟩, ⟨179, true, (122647/1000000)⟩, ⟨169, true, (197851/1000000)⟩, ⟨469, true, (388397/1000000)⟩, ⟨146, true, (200029/1000000)⟩, ⟨368, true, (121919/1000000)⟩, ⟨135, false, (174221/200000)⟩, ⟨379, true, (137197/1000000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 27, 28, 32, 33, 36, 37, 38, 39, 40, 41, 42, 44, 47, 49, 50, 52, 56, 57, 59, 61, 64, 66, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 76, [13, 0, 79, 43, 29, 35, 47], ⟨568, true, (25797/125000)⟩⟩, ⟨.polynomial 92, [16, 81, 25, 42, 83, 41, 48], ⟨689, true, (9291/40000)⟩⟩, ⟨.polynomial 77, [33, 41, 13, 47, 23, 72, 46], ⟨79, true, (5127/40000)⟩⟩, ⟨.polynomial 29, [32, 72, 27, 73, 22, 42, 52], ⟨379, true, (8637/62500)⟩⟩, ⟨.polynomial 78, [40, 94, 8], ⟨28, true, (329101/1000000)⟩⟩, ⟨.polynomial 93, [25, 95, 48], ⟨38, true, (308343/1000000)⟩⟩, ⟨.polynomial 80, [26, 13, 86], ⟨39, true, (193379/500000)⟩⟩, ⟨.polynomial 31, [13, 99, 85], ⟨45, true, (60133/200000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (60133/200000)⟩, ⟨39, true, (193379/500000)⟩, ⟨38, true, (308343/1000000)⟩, ⟨28, true, (329101/1000000)⟩, ⟨379, true, (8637/62500)⟩, ⟨79, true, (5127/40000)⟩, ⟨689, true, (9291/40000)⟩, ⟨568, true, (25797/125000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 81, [14, 5, 82], ⟨49, true, (2099/6250)⟩⟩, ⟨.polynomial 33, [98, 94, 27], ⟨235, true, (330753/1000000)⟩⟩, ⟨.polynomial 94, [99, 20, 90], ⟨239, true, (346159/1000000)⟩⟩, ⟨.polynomial 82, [96, 15, 10], ⟨258, true, (12649/31250)⟩⟩, ⟨.polynomial 95, [15, 93, 54], ⟨134, true, (442971/1000000)⟩⟩, ⟨.polynomial 36, [27, 9, 83], ⟨359, true, (185351/500000)⟩⟩, ⟨.polynomial 38, [95, 57, 14], ⟨138, true, (33069/100000)⟩⟩, ⟨.polynomial 40, [31, 89, 84], ⟨489, true, (328857/1000000)⟩⟩]
def state38 : List Endpoint := [⟨489, true, (328857/1000000)⟩, ⟨138, true, (33069/100000)⟩, ⟨359, true, (185351/500000)⟩, ⟨134, true, (442971/1000000)⟩, ⟨258, true, (12649/31250)⟩, ⟨239, true, (346159/1000000)⟩, ⟨235, true, (330753/1000000)⟩, ⟨49, true, (2099/6250)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 42, [27], ⟨13, true, (27433/250000)⟩⟩, ⟨.polynomial 43, [4], ⟨145, false, (557029/1000000)⟩⟩, ⟨.polynomial 44, [31], ⟨135, false, (870541/1000000)⟩⟩, ⟨.polynomial 44, [48], ⟨345, false, (73893/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [88, 106, 28, 56, 14, 108, 102], ⟨368, true, (15253/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [88, 105, 113, 58, 52, 11], ⟨357, true, (34881/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [88, 26, 112, 58, 14, 48, 99], ⟨456, true, (87539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [89, 27, 113, 59, 35, 110, 38], ⟨146, true, (6287/31250)⟩⟩]
def state39 : List Endpoint := [⟨146, true, (6287/31250)⟩, ⟨456, true, (87539/500000)⟩, ⟨357, true, (34881/250000)⟩, ⟨368, true, (15253/125000)⟩, ⟨345, false, (73893/250000)⟩, ⟨135, false, (870541/1000000)⟩, ⟨145, false, (557029/1000000)⟩, ⟨13, true, (27433/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [90, 28, 114, 60, 30, 49, 40], ⟨467, true, (7899/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [91, 29, 115, 61, 16, 55, 9], ⟨469, true, (78527/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [90, 44, 53, 46, 117, 49, 98], ⟨169, true, (102247/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [91, 5, 119, 60, 118, 50, 99], ⟨179, true, (123939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [91, 7, 118, 48, 66, 60, 29], ⟨167, true, (166441/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [91, 6, 114, 115, 122, 41, 40], ⟨16, true, (50329/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [92, 7, 115, 116, 89, 12], ⟨156, false, (621439/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [91, 105, 40, 56, 48, 15], ⟨478, true, (28803/200000)⟩⟩]
def state40 : List Endpoint := [⟨478, true, (28803/200000)⟩, ⟨156, false, (621439/1000000)⟩, ⟨16, true, (50329/500000)⟩, ⟨167, true, (166441/1000000)⟩, ⟨179, true, (123939/1000000)⟩, ⟨169, true, (102247/500000)⟩, ⟨469, true, (78527/200000)⟩, ⟨467, true, (7899/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [90, 32, 36, 37, 41, 4, 101], ⟨679, true, (56113/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [87, 107, 29, 67, 16, 45, 124], ⟨17, true, (50721/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [15, 56, 115, 52, 14, 16], ⟨456, false, (392413/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [16, 108, 67, 13, 129, 63, 128], ⟨27, true, (115787/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [89, 36, 15, 117, 130, 129, 31], ⟨26, true, (131099/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [89, 10, 117, 118, 66, 23], ⟨356, true, (36227/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [90, 11, 118, 119, 120, 53, 22], ⟨468, true, (142727/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [90, 11, 113, 114, 0, 39, 37], ⟨678, true, (140401/1000000)⟩⟩]
def state41 : List Endpoint := [⟨678, true, (140401/1000000)⟩, ⟨468, true, (142727/1000000)⟩, ⟨356, true, (36227/250000)⟩, ⟨26, true, (131099/1000000)⟩, ⟨27, true, (115787/500000)⟩, ⟨456, false, (392413/1000000)⟩, ⟨17, true, (50721/500000)⟩, ⟨679, true, (56113/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨678, true, (140401/1000000)⟩, ⟨468, true, (142727/1000000)⟩, ⟨356, true, (36227/250000)⟩, ⟨26, true, (131099/1000000)⟩, ⟨27, true, (115787/500000)⟩, ⟨456, false, (392413/1000000)⟩, ⟨17, true, (50721/500000)⟩, ⟨679, true, (56113/500000)⟩, ⟨478, true, (28803/200000)⟩, ⟨156, false, (621439/1000000)⟩, ⟨16, true, (50329/500000)⟩, ⟨167, true, (166441/1000000)⟩, ⟨179, true, (123939/1000000)⟩, ⟨169, true, (102247/500000)⟩, ⟨469, true, (78527/200000)⟩, ⟨467, true, (7899/50000)⟩, ⟨146, true, (6287/31250)⟩, ⟨456, true, (87539/500000)⟩, ⟨357, true, (34881/250000)⟩, ⟨368, true, (15253/125000)⟩, ⟨345, false, (73893/250000)⟩, ⟨135, false, (870541/1000000)⟩, ⟨138, true, (33069/100000)⟩, ⟨134, true, (442971/1000000)⟩, ⟨258, true, (12649/31250)⟩, ⟨239, true, (346159/1000000)⟩, ⟨39, true, (193379/500000)⟩, ⟨38, true, (308343/1000000)⟩, ⟨379, true, (8637/62500)⟩, ⟨568, true, (25797/125000)⟩, ⟨168, true, (115771/1000000)⟩, ⟨178, true, (39537/200000)⟩, ⟨578, true, (112779/1000000)⟩, ⟨346, true, (74971/500000)⟩, ⟨268, true, (6587/62500)⟩, ⟨69, true, (100167/500000)⟩, ⟨15, true, (27433/250000)⟩, ⟨345, true, (129459/1000000)⟩, ⟨248, true, (154973/1000000)⟩, ⟨139, true, (383851/1000000)⟩, ⟨56, true, (335137/1000000)⟩, ⟨135, true, (176107/250000)⟩, ⟨35, true, (176107/250000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (212237/500000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 27, 28, 29, 33, 34, 36, 39, 40, 41, 42, 43, 44, 47, 51, 53, 57, 63, 67, 69, 71, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [47, 66, 71, 8, 33, 19, 77], ⟨367, true, (20963/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [10, 12, 69, 71, 38, 24, 34], ⟨347, true, (89721/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [48, 33, 34, 72, 42, 12, 89], ⟨67, true, (151791/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [48, 69, 70, 35, 45, 30, 29], ⟨37, true, (23453/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [49, 70, 71, 36, 45, 26, 43], ⟨137, true, (390379/1000000)⟩⟩, ⟨.polynomial 47, [4, 73], ⟨35, true, (140933/200000)⟩⟩, ⟨.polynomial 48, [86, 13], ⟨249, true, (178019/250000)⟩⟩, ⟨.polynomial 49, [6, 75], ⟨135, true, (140933/200000)⟩⟩]
def state42 : List Endpoint := [⟨135, true, (140933/200000)⟩, ⟨249, true, (178019/250000)⟩, ⟨35, true, (140933/200000)⟩, ⟨137, true, (390379/1000000)⟩, ⟨37, true, (23453/62500)⟩, ⟨67, true, (151791/1000000)⟩, ⟨347, true, (89721/500000)⟩, ⟨367, true, (20963/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [12, 97, 89], ⟨25, true, (208787/500000)⟩⟩, ⟨.polynomial 52, [98, 6, 77], ⟨56, true, (337791/1000000)⟩⟩, ⟨.polynomial 53, [96, 92, 12], ⟨235, true, (82727/250000)⟩⟩, ⟨.polynomial 96, [97, 91, 10], ⟨237, true, (58163/200000)⟩⟩, ⟨.polynomial 54, [95, 94, 29], ⟨245, true, (180539/500000)⟩⟩, ⟨.polynomial 55, [96, 93, 28], ⟨247, true, (17199/50000)⟩⟩, ⟨.polynomial 58, [94, 48, 14], ⟨278, true, (338793/1000000)⟩⟩, ⟨.polynomial 87, [48, 93, 31], ⟨134, true, (222063/500000)⟩⟩]
def state43 : List Endpoint := [⟨134, true, (222063/500000)⟩, ⟨278, true, (338793/1000000)⟩, ⟨247, true, (17199/50000)⟩, ⟨245, true, (180539/500000)⟩, ⟨237, true, (58163/200000)⟩, ⟨235, true, (82727/250000)⟩, ⟨56, true, (337791/1000000)⟩, ⟨25, true, (208787/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 59, [34, 44, 83], ⟨359, true, (92679/250000)⟩⟩, ⟨.polynomial 60, [95, 36, 47], ⟨138, true, (66159/200000)⟩⟩, ⟨.polynomial 61, [96, 95, 31], ⟨139, true, (195247/500000)⟩⟩, ⟨.polynomial 62, [91, 90, 31], ⟨149, true, (309939/1000000)⟩⟩, ⟨.polynomial 63, [28, 91, 86], ⟨489, true, (66003/200000)⟩⟩, ⟨.polynomial 64, [91, 89, 32], ⟨156, true, (352441/1000000)⟩⟩, ⟨.polynomial 88, [90, 89, 29], ⟨569, true, (149113/500000)⟩⟩, ⟨.polynomial 1, [114, 59, 113, 17, 87], ⟨13, true, (54883/500000)⟩⟩]
def state44 : List Endpoint := [⟨13, true, (54883/500000)⟩, ⟨569, true, (149113/500000)⟩, ⟨156, true, (352441/1000000)⟩, ⟨489, true, (66003/200000)⟩, ⟨149, true, (309939/1000000)⟩, ⟨139, true, (195247/500000)⟩, ⟨138, true, (66159/200000)⟩, ⟨359, true, (92679/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 4, [109, 17, 49, 62, 77], ⟨234, true, (68389/500000)⟩⟩, ⟨.polynomial 89, [19, 103, 1, 27, 46], ⟨36, true, (1871/20000)⟩⟩, ⟨.polynomial 65, [63, 8, 105, 18, 70], ⟨358, true, (9393/62500)⟩⟩, ⟨.polynomial 8, [19, 104, 10, 105, 76], ⟨356, true, (72471/500000)⟩⟩, ⟨.polynomial 66, [3, 102, 15, 107, 48], ⟨248, true, (156647/1000000)⟩⟩, ⟨.polynomial 67, [15, 8, 0, 100, 86], ⟨478, true, (36539/250000)⟩⟩, ⟨.polynomial 68, [14, 104, 109, 106, 50], ⟨148, true, (227527/1000000)⟩⟩, ⟨.polynomial 11, [25, 112, 120, 20, 95], ⟨357, true, (139577/1000000)⟩⟩]
def state45 : List Endpoint := [⟨357, true, (139577/1000000)⟩, ⟨148, true, (227527/1000000)⟩, ⟨478, true, (36539/250000)⟩, ⟨248, true, (156647/1000000)⟩, ⟨356, true, (72471/500000)⟩, ⟨358, true, (9393/62500)⟩, ⟨36, true, (1871/20000)⟩, ⟨234, true, (68389/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 69, [24, 106, 5, 108, 78], ⟨345, true, (129651/1000000)⟩⟩, ⟨.polynomial 12, [123, 13, 121, 117, 87], ⟨14, true, (26361/200000)⟩⟩, ⟨.polynomial 13, [10, 103, 122, 26, 83], ⟨15, true, (109771/1000000)⟩⟩, ⟨.polynomial 98, [118, 13, 117, 51, 40], ⟨126, true, (65603/500000)⟩⟩, ⟨.polynomial 90, [119, 13, 118, 50, 41], ⟨269, true, (16373/100000)⟩⟩, ⟨.polynomial 97, [25, 108, 23, 65, 89], ⟨279, true, (34489/200000)⟩⟩, ⟨.polynomial 19, [9, 73, 17, 41, 31, 125, 91], ⟨46, true, (80371/500000)⟩⟩, ⟨.polynomial 70, [108, 13, 20, 29, 22, 49, 60], ⟨69, true, (204379/1000000)⟩⟩]
def state46 : List Endpoint := [⟨69, true, (204379/1000000)⟩, ⟨46, true, (80371/500000)⟩, ⟨279, true, (34489/200000)⟩, ⟨269, true, (16373/100000)⟩, ⟨126, true, (65603/500000)⟩, ⟨15, true, (109771/1000000)⟩, ⟨14, true, (26361/200000)⟩, ⟨345, true, (129651/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨69, true, (204379/1000000)⟩, ⟨46, true, (80371/500000)⟩, ⟨279, true, (34489/200000)⟩, ⟨269, true, (16373/100000)⟩, ⟨126, true, (65603/500000)⟩, ⟨15, true, (109771/1000000)⟩, ⟨14, true, (26361/200000)⟩, ⟨345, true, (129651/1000000)⟩, ⟨357, true, (139577/1000000)⟩, ⟨148, true, (227527/1000000)⟩, ⟨478, true, (36539/250000)⟩, ⟨248, true, (156647/1000000)⟩, ⟨356, true, (72471/500000)⟩, ⟨358, true, (9393/62500)⟩, ⟨36, true, (1871/20000)⟩, ⟨13, true, (54883/500000)⟩, ⟨156, true, (352441/1000000)⟩, ⟨489, true, (66003/200000)⟩, ⟨139, true, (195247/500000)⟩, ⟨138, true, (66159/200000)⟩, ⟨278, true, (338793/1000000)⟩, ⟨247, true, (17199/50000)⟩, ⟨245, true, (180539/500000)⟩, ⟨56, true, (337791/1000000)⟩, ⟨25, true, (208787/500000)⟩, ⟨135, true, (140933/200000)⟩, ⟨249, true, (178019/250000)⟩, ⟨35, true, (140933/200000)⟩, ⟨137, true, (390379/1000000)⟩, ⟨37, true, (23453/62500)⟩, ⟨347, true, (89721/500000)⟩, ⟨468, true, (142727/1000000)⟩, ⟨26, true, (131099/1000000)⟩, ⟨27, true, (115787/500000)⟩, ⟨17, true, (50721/500000)⟩, ⟨179, true, (123939/1000000)⟩, ⟨169, true, (102247/500000)⟩, ⟨469, true, (78527/200000)⟩, ⟨146, true, (6287/31250)⟩, ⟨368, true, (15253/125000)⟩, ⟨345, false, (73893/250000)⟩, ⟨135, false, (870541/1000000)⟩, ⟨258, true, (12649/31250)⟩, ⟨379, true, (8637/62500)⟩, ⟨568, true, (25797/125000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 22, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 38, 41, 43, 44, 46, 52, 53, 54, 56, 59, 60, 61, 64, 68, 69, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 91, [6, 83, 74, 24, 34, 22, 58], ⟨47, true, (116527/1000000)⟩⟩, ⟨.polynomial 72, [77, 88, 14, 86, 82, 85, 41], ⟨268, true, (105811/1000000)⟩⟩, ⟨.polynomial 73, [13, 81, 19, 89, 28, 41, 57], ⟨346, true, (150793/1000000)⟩⟩, ⟨.polynomial 74, [86, 20, 23, 78, 45, 76, 62], ⟨578, true, (113927/1000000)⟩⟩, ⟨.polynomial 75, [80, 32, 17, 78, 85, 76, 44], ⟨178, true, (199379/1000000)⟩⟩, ⟨.polynomial 27, [30, 93, 10, 44, 20, 49, 68], ⟨168, true, (3631/31250)⟩⟩, ⟨.polynomial 76, [13, 0, 84, 45, 31, 37, 52], ⟨568, true, (41521/200000)⟩⟩, ⟨.polynomial 92, [16, 86, 26, 44, 88, 43, 53], ⟨689, true, (117933/500000)⟩⟩]
def state47 : List Endpoint := [⟨689, true, (117933/500000)⟩, ⟨568, true, (41521/200000)⟩, ⟨168, true, (3631/31250)⟩, ⟨178, true, (199379/1000000)⟩, ⟨578, true, (113927/1000000)⟩, ⟨346, true, (150793/1000000)⟩, ⟨268, true, (105811/1000000)⟩, ⟨47, true, (116527/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 77, [35, 43, 13, 51, 23, 77, 49], ⟨79, true, (64737/500000)⟩⟩, ⟨.polynomial 29, [34, 77, 28, 78, 22, 44, 57], ⟨379, true, (138651/1000000)⟩⟩, ⟨.polynomial 78, [42, 98, 8], ⟨28, true, (32991/100000)⟩⟩, ⟨.polynomial 93, [25, 99, 50], ⟨38, true, (154287/500000)⟩⟩, ⟨.polynomial 80, [26, 12, 91], ⟨39, true, (390929/1000000)⟩⟩, ⟨.polynomial 31, [12, 103, 90], ⟨45, true, (302527/1000000)⟩⟩, ⟨.polynomial 81, [13, 5, 87], ⟨49, true, (339001/1000000)⟩⟩, ⟨.polynomial 33, [102, 99, 27], ⟨235, true, (165471/500000)⟩⟩]
def state48 : List Endpoint := [⟨235, true, (165471/500000)⟩, ⟨49, true, (339001/1000000)⟩, ⟨45, true, (302527/1000000)⟩, ⟨39, true, (390929/1000000)⟩, ⟨38, true, (154287/500000)⟩, ⟨28, true, (32991/100000)⟩, ⟨379, true, (138651/1000000)⟩, ⟨79, true, (64737/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 94, [103, 19, 95], ⟨239, true, (34973/100000)⟩⟩, ⟨.polynomial 99, [102, 21, 55], ⟨124, true, (42539/100000)⟩⟩, ⟨.polynomial 82, [102, 16, 11], ⟨258, true, (25401/62500)⟩⟩, ⟨.polynomial 95, [16, 99, 57], ⟨134, true, (444977/1000000)⟩⟩, ⟨.polynomial 36, [28, 10, 89], ⟨359, true, (92807/250000)⟩⟩, ⟨.polynomial 38, [101, 60, 15], ⟨138, true, (20701/62500)⟩⟩, ⟨.polynomial 40, [32, 95, 90], ⟨489, true, (83039/250000)⟩⟩, ⟨.polynomial 42, [28], ⟨13, true, (109771/1000000)⟩⟩]
def state49 : List Endpoint := [⟨13, true, (109771/1000000)⟩, ⟨489, true, (83039/250000)⟩, ⟨138, true, (20701/62500)⟩, ⟨359, true, (92807/250000)⟩, ⟨134, true, (444977/1000000)⟩, ⟨258, true, (25401/62500)⟩, ⟨124, true, (42539/100000)⟩, ⟨239, true, (34973/100000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 43, [4], ⟨145, false, (555023/1000000)⟩⟩, ⟨.polynomial 44, [32], ⟨135, false, (870349/1000000)⟩⟩, ⟨.polynomial 44, [51], ⟨345, false, (59067/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [94, 112, 28, 59, 15, 113, 108], ⟨368, true, (24411/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [94, 111, 118, 61, 55, 12], ⟨357, true, (139581/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [94, 27, 117, 61, 15, 51, 105], ⟨456, true, (175811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [95, 28, 118, 62, 36, 12, 39], ⟨146, true, (201871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [96, 29, 119, 63, 30, 52, 41], ⟨467, true, (80273/500000)⟩⟩]
def state50 : List Endpoint := [⟨467, true, (80273/500000)⟩, ⟨146, true, (201871/1000000)⟩, ⟨456, true, (175811/1000000)⟩, ⟨357, true, (139581/1000000)⟩, ⟨368, true, (24411/200000)⟩, ⟨345, false, (59067/200000)⟩, ⟨135, false, (870349/1000000)⟩, ⟨145, false, (555023/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [97, 30, 120, 64, 17, 58, 9], ⟨469, true, (395549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [96, 45, 56, 47, 122, 51, 104], ⟨169, true, (25993/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [97, 5, 124, 63, 123, 52, 105], ⟨179, true, (62323/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [97, 7, 123, 49, 69, 63, 30], ⟨167, true, (167381/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [97, 6, 120, 121, 127, 42, 41], ⟨16, true, (20139/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [98, 7, 121, 122, 95, 12], ⟨156, false, (621161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [97, 111, 40, 59, 49, 15], ⟨478, true, (146997/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [96, 33, 37, 43, 41, 4, 107], ⟨679, true, (112803/1000000)⟩⟩]
def state51 : List Endpoint := [⟨679, true, (112803/1000000)⟩, ⟨478, true, (146997/1000000)⟩, ⟨156, false, (621161/1000000)⟩, ⟨16, true, (20139/200000)⟩, ⟨167, true, (167381/1000000)⟩, ⟨179, true, (62323/500000)⟩, ⟨169, true, (25993/125000)⟩, ⟨469, true, (395549/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨679, true, (112803/1000000)⟩, ⟨478, true, (146997/1000000)⟩, ⟨156, false, (621161/1000000)⟩, ⟨16, true, (20139/200000)⟩, ⟨167, true, (167381/1000000)⟩, ⟨179, true, (62323/500000)⟩, ⟨169, true, (25993/125000)⟩, ⟨469, true, (395549/1000000)⟩, ⟨467, true, (80273/500000)⟩, ⟨146, true, (201871/1000000)⟩, ⟨456, true, (175811/1000000)⟩, ⟨357, true, (139581/1000000)⟩, ⟨368, true, (24411/200000)⟩, ⟨345, false, (59067/200000)⟩, ⟨135, false, (870349/1000000)⟩, ⟨145, false, (555023/1000000)⟩, ⟨13, true, (109771/1000000)⟩, ⟨489, true, (83039/250000)⟩, ⟨138, true, (20701/62500)⟩, ⟨359, true, (92807/250000)⟩, ⟨134, true, (444977/1000000)⟩, ⟨258, true, (25401/62500)⟩, ⟨239, true, (34973/100000)⟩, ⟨49, true, (339001/1000000)⟩, ⟨45, true, (302527/1000000)⟩, ⟨39, true, (390929/1000000)⟩, ⟨38, true, (154287/500000)⟩, ⟨28, true, (32991/100000)⟩, ⟨379, true, (138651/1000000)⟩, ⟨689, true, (117933/500000)⟩, ⟨568, true, (41521/200000)⟩, ⟨168, true, (3631/31250)⟩, ⟨178, true, (199379/1000000)⟩, ⟨578, true, (113927/1000000)⟩, ⟨346, true, (150793/1000000)⟩, ⟨268, true, (105811/1000000)⟩, ⟨69, true, (204379/1000000)⟩, ⟨46, true, (80371/500000)⟩, ⟨126, true, (65603/500000)⟩, ⟨15, true, (109771/1000000)⟩, ⟨14, true, (26361/200000)⟩, ⟨345, true, (129651/1000000)⟩, ⟨148, true, (227527/1000000)⟩, ⟨248, true, (156647/1000000)⟩, ⟨356, true, (72471/500000)⟩, ⟨156, true, (352441/1000000)⟩, ⟨139, true, (195247/500000)⟩, ⟨56, true, (337791/1000000)⟩, ⟨25, true, (208787/500000)⟩, ⟨135, true, (140933/200000)⟩, ⟨35, true, (140933/200000)⟩, ⟨137, true, (390379/1000000)⟩, ⟨347, true, (89721/500000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 44, 45, 46, 47, 49, 51, 52, 56, 58, 63, 64, 65, 67, 68, 70, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [61, 81, 28, 52, 16, 40, 97], ⟨17, true, (25377/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [15, 46, 89, 45, 51, 17], ⟨36, true, (11697/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 47, 90, 46, 15, 17], ⟨456, false, (390559/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 83, 54, 14, 103, 51, 102], ⟨27, true, (238581/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [64, 35, 16, 92, 104, 103, 31], ⟨26, true, (13123/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [64, 11, 92, 93, 54, 24], ⟨356, true, (145011/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [65, 12, 93, 94, 95, 48, 23], ⟨468, true, (28673/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [65, 12, 88, 89, 0, 38, 36], ⟨678, true, (28283/200000)⟩⟩]
def state52 : List Endpoint := [⟨678, true, (28283/200000)⟩, ⟨468, true, (28673/200000)⟩, ⟨356, true, (145011/1000000)⟩, ⟨26, true, (13123/100000)⟩, ⟨27, true, (238581/1000000)⟩, ⟨456, false, (390559/1000000)⟩, ⟨36, true, (11697/125000)⟩, ⟨17, true, (25377/250000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [65, 84, 89, 9, 42, 20, 95], ⟨367, true, (13117/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [11, 13, 87, 89, 50, 29, 43], ⟨347, true, (90013/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [66, 42, 43, 90, 57, 13, 106], ⟨67, true, (7647/50000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [66, 87, 88, 44, 61, 37, 36], ⟨37, true, (376269/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [67, 88, 89, 45, 61, 30, 58], ⟨137, true, (48997/125000)⟩⟩, ⟨.polynomial 47, [4, 91], ⟨35, true, (352393/500000)⟩⟩, ⟨.polynomial 48, [104, 14], ⟨249, true, (712653/1000000)⟩⟩, ⟨.polynomial 49, [6, 93], ⟨135, true, (352393/500000)⟩⟩]
def state53 : List Endpoint := [⟨135, true, (352393/500000)⟩, ⟨249, true, (712653/1000000)⟩, ⟨35, true, (352393/500000)⟩, ⟨137, true, (48997/125000)⟩, ⟨37, true, (376269/1000000)⟩, ⟨67, true, (7647/50000)⟩, ⟨347, true, (90013/500000)⟩, ⟨367, true, (13117/125000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 50, [12, 114, 107], ⟨25, true, (424581/1000000)⟩⟩, ⟨.polynomial 100, [15, 54, 51], ⟨34, true, (405111/1000000)⟩⟩, ⟨.polynomial 52, [116, 7, 96], ⟨56, true, (16947/50000)⟩⟩, ⟨.polynomial 53, [114, 111, 13], ⟨235, true, (331011/1000000)⟩⟩, ⟨.polynomial 96, [115, 110, 11], ⟨237, true, (36367/125000)⟩⟩, ⟨.polynomial 54, [114, 113, 31], ⟨245, true, (361811/1000000)⟩⟩, ⟨.polynomial 101, [115, 60, 31], ⟨124, true, (426077/1000000)⟩⟩, ⟨.polynomial 55, [116, 113, 31], ⟨247, true, (173273/500000)⟩⟩]
def state54 : List Endpoint := [⟨247, true, (173273/500000)⟩, ⟨124, true, (426077/1000000)⟩, ⟨245, true, (361811/1000000)⟩, ⟨237, true, (36367/125000)⟩, ⟨235, true, (331011/1000000)⟩, ⟨56, true, (16947/50000)⟩, ⟨34, true, (405111/1000000)⟩, ⟨25, true, (424581/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 58, [114, 59, 16], ⟨278, true, (170113/500000)⟩⟩, ⟨.polynomial 87, [59, 113, 34], ⟨134, true, (13927/31250)⟩⟩, ⟨.polynomial 102, [16, 54, 107], ⟨349, true, (411677/1000000)⟩⟩, ⟨.polynomial 59, [38, 55, 104], ⟨359, true, (11601/31250)⟩⟩, ⟨.polynomial 60, [116, 40, 59], ⟨138, true, (331247/1000000)⟩⟩, ⟨.polynomial 61, [117, 116, 35], ⟨139, true, (49243/125000)⟩⟩, ⟨.polynomial 62, [112, 111, 35], ⟨149, true, (155323/500000)⟩⟩, ⟨.polynomial 63, [32, 112, 107], ⟨489, true, (332997/1000000)⟩⟩]
def state55 : List Endpoint := [⟨489, true, (332997/1000000)⟩, ⟨149, true, (155323/500000)⟩, ⟨139, true, (49243/125000)⟩, ⟨138, true, (331247/1000000)⟩, ⟨359, true, (11601/31250)⟩, ⟨349, true, (411677/1000000)⟩, ⟨134, true, (13927/31250)⟩, ⟨278, true, (170113/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨489, true, (332997/1000000)⟩, ⟨149, true, (155323/500000)⟩, ⟨139, true, (49243/125000)⟩, ⟨138, true, (331247/1000000)⟩, ⟨359, true, (11601/31250)⟩, ⟨349, true, (411677/1000000)⟩, ⟨134, true, (13927/31250)⟩, ⟨278, true, (170113/500000)⟩, ⟨247, true, (173273/500000)⟩, ⟨124, true, (426077/1000000)⟩, ⟨245, true, (361811/1000000)⟩, ⟨237, true, (36367/125000)⟩, ⟨235, true, (331011/1000000)⟩, ⟨56, true, (16947/50000)⟩, ⟨34, true, (405111/1000000)⟩, ⟨25, true, (424581/1000000)⟩, ⟨135, true, (352393/500000)⟩, ⟨249, true, (712653/1000000)⟩, ⟨35, true, (352393/500000)⟩, ⟨137, true, (48997/125000)⟩, ⟨37, true, (376269/1000000)⟩, ⟨468, true, (28673/200000)⟩, ⟨356, true, (145011/1000000)⟩, ⟨26, true, (13123/100000)⟩, ⟨27, true, (238581/1000000)⟩, ⟨456, false, (390559/1000000)⟩, ⟨17, true, (25377/250000)⟩, ⟨679, true, (112803/1000000)⟩, ⟨16, true, (20139/200000)⟩, ⟨167, true, (167381/1000000)⟩, ⟨179, true, (62323/500000)⟩, ⟨169, true, (25993/125000)⟩, ⟨469, true, (395549/1000000)⟩, ⟨146, true, (201871/1000000)⟩, ⟨368, true, (24411/200000)⟩, ⟨345, false, (59067/200000)⟩, ⟨135, false, (870349/1000000)⟩, ⟨258, true, (25401/62500)⟩, ⟨239, true, (34973/100000)⟩, ⟨49, true, (339001/1000000)⟩, ⟨45, true, (302527/1000000)⟩, ⟨379, true, (138651/1000000)⟩, ⟨568, true, (41521/200000)⟩, ⟨69, true, (204379/1000000)⟩, ⟨15, true, (109771/1000000)⟩, ⟨345, true, (129651/1000000)⟩, ⟨248, true, (156647/1000000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 27, 28, 29, 31, 32, 35, 36, 37, 38, 39, 41, 44, 45, 46, 53, 54, 55, 56, 60, 62, 68, 71, 73, 75, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 64, [74, 72, 29], ⟨156, true, (353381/1000000)⟩⟩, ⟨.polynomial 88, [73, 72, 28], ⟨569, true, (298803/1000000)⟩⟩, ⟨.polynomial 1, [96, 46, 95, 20, 70], ⟨13, true, (27447/250000)⟩⟩, ⟨.polynomial 4, [91, 20, 41, 49, 60], ⟨234, true, (138139/1000000)⟩⟩, ⟨.polynomial 89, [22, 86, 1, 26, 40], ⟨36, true, (93601/1000000)⟩⟩, ⟨.polynomial 65, [50, 8, 88, 21, 53], ⟨358, true, (150473/1000000)⟩⟩, ⟨.polynomial 103, [89, 8, 11, 9, 54], ⟨389, true, (239949/1000000)⟩⟩, ⟨.polynomial 8, [23, 88, 11, 89, 60], ⟨356, true, (36257/250000)⟩⟩]
def state56 : List Endpoint := [⟨356, true, (36257/250000)⟩, ⟨389, true, (239949/1000000)⟩, ⟨358, true, (150473/1000000)⟩, ⟨36, true, (93601/1000000)⟩, ⟨234, true, (138139/1000000)⟩, ⟨13, true, (27447/250000)⟩, ⟨569, true, (298803/1000000)⟩, ⟨156, true, (353381/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 104, [22, 86, 48, 91, 43], ⟨48, true, (13927/62500)⟩⟩, ⟨.polynomial 66, [5, 87, 19, 92, 44], ⟨248, true, (19679/125000)⟩⟩, ⟨.polynomial 67, [18, 10, 0, 85, 71], ⟨478, true, (29677/200000)⟩⟩, ⟨.polynomial 68, [17, 89, 94, 91, 46], ⟨148, true, (114097/500000)⟩⟩, ⟨.polynomial 11, [30, 97, 104, 24, 80], ⟨357, true, (139607/1000000)⟩⟩, ⟨.polynomial 69, [29, 91, 7, 93, 63], ⟨345, true, (129727/1000000)⟩⟩, ⟨.polynomial 12, [107, 15, 105, 23, 72], ⟨14, true, (6611/50000)⟩⟩, ⟨.polynomial 13, [12, 88, 106, 31, 68], ⟨15, true, (10979/100000)⟩⟩]
def state57 : List Endpoint := [⟨15, true, (10979/100000)⟩, ⟨14, true, (6611/50000)⟩, ⟨345, true, (129727/1000000)⟩, ⟨357, true, (139607/1000000)⟩, ⟨148, true, (114097/500000)⟩, ⟨478, true, (29677/200000)⟩, ⟨248, true, (19679/125000)⟩, ⟨48, true, (13927/62500)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 98, [103, 15, 102, 49, 41], ⟨126, true, (16527/125000)⟩⟩, ⟨.polynomial 90, [104, 15, 103, 49, 42], ⟨269, true, (165339/1000000)⟩⟩, ⟨.polynomial 97, [29, 93, 26, 59, 74], ⟨279, true, (173659/1000000)⟩⟩, ⟨.polynomial 19, [9, 62, 19, 42, 36, 109, 76], ⟨46, true, (32441/200000)⟩⟩, ⟨.polynomial 70, [93, 15, 22, 33, 24, 48, 56], ⟨69, true, (51591/250000)⟩⟩, ⟨.polynomial 91, [6, 106, 97, 36, 47, 31, 81], ⟨47, true, (4703/40000)⟩⟩, ⟨.polynomial 72, [100, 111, 16, 109, 105, 108, 57], ⟨268, true, (52977/500000)⟩⟩, ⟨.polynomial 105, [14, 25, 23, 20, 62, 26, 71], ⟨89, true, (82051/250000)⟩⟩]
def state58 : List Endpoint := [⟨89, true, (82051/250000)⟩, ⟨268, true, (52977/500000)⟩, ⟨47, true, (4703/40000)⟩, ⟨69, true, (51591/250000)⟩, ⟨46, true, (32441/200000)⟩, ⟨279, true, (173659/1000000)⟩, ⟨269, true, (165339/1000000)⟩, ⟨126, true, (16527/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 73, [14, 105, 24, 113, 41, 58, 81], ⟨346, true, (75649/500000)⟩⟩, ⟨.polynomial 106, [41, 14, 28, 104, 19, 101, 75], ⟨347, true, (9011/50000)⟩⟩, ⟨.polynomial 74, [111, 26, 33, 103, 63, 101, 87], ⟨578, true, (114571/1000000)⟩⟩, ⟨.polynomial 107, [110, 57, 27, 46, 20, 103, 82], ⟨178, true, (12599/62500)⟩⟩, ⟨.polynomial 27, [44, 118, 12, 62, 25, 70, 93], ⟨168, true, (116371/1000000)⟩⟩, ⟨.polynomial 76, [15, 0, 109, 63, 45, 50, 77], ⟨568, true, (208309/1000000)⟩⟩, ⟨.polynomial 92, [18, 111, 33, 62, 113, 61, 78], ⟨689, true, (118991/500000)⟩⟩, ⟨.polynomial 77, [49, 61, 15, 72, 28, 102, 67], ⟨79, true, (32539/250000)⟩⟩]
def state59 : List Endpoint := [⟨79, true, (32539/250000)⟩, ⟨689, true, (118991/500000)⟩, ⟨568, true, (208309/1000000)⟩, ⟨168, true, (116371/1000000)⟩, ⟨178, true, (12599/62500)⟩, ⟨578, true, (114571/1000000)⟩, ⟨347, true, (9011/50000)⟩, ⟨346, true, (75649/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨79, true, (32539/250000)⟩, ⟨689, true, (118991/500000)⟩, ⟨568, true, (208309/1000000)⟩, ⟨168, true, (116371/1000000)⟩, ⟨178, true, (12599/62500)⟩, ⟨578, true, (114571/1000000)⟩, ⟨347, true, (9011/50000)⟩, ⟨346, true, (75649/500000)⟩, ⟨89, true, (82051/250000)⟩, ⟨268, true, (52977/500000)⟩, ⟨47, true, (4703/40000)⟩, ⟨69, true, (51591/250000)⟩, ⟨46, true, (32441/200000)⟩, ⟨279, true, (173659/1000000)⟩, ⟨269, true, (165339/1000000)⟩, ⟨126, true, (16527/125000)⟩, ⟨15, true, (10979/100000)⟩, ⟨14, true, (6611/50000)⟩, ⟨345, true, (129727/1000000)⟩, ⟨357, true, (139607/1000000)⟩, ⟨148, true, (114097/500000)⟩, ⟨478, true, (29677/200000)⟩, ⟨248, true, (19679/125000)⟩, ⟨356, true, (36257/250000)⟩, ⟨358, true, (150473/1000000)⟩, ⟨36, true, (93601/1000000)⟩, ⟨156, true, (353381/1000000)⟩, ⟨139, true, (49243/125000)⟩, ⟨138, true, (331247/1000000)⟩, ⟨247, true, (173273/500000)⟩, ⟨245, true, (361811/1000000)⟩, ⟨56, true, (16947/50000)⟩, ⟨25, true, (424581/1000000)⟩, ⟨135, true, (352393/500000)⟩, ⟨249, true, (712653/1000000)⟩, ⟨35, true, (352393/500000)⟩, ⟨137, true, (48997/125000)⟩, ⟨37, true, (376269/1000000)⟩, ⟨26, true, (13123/100000)⟩, ⟨27, true, (238581/1000000)⟩, ⟨17, true, (25377/250000)⟩, ⟨179, true, (62323/500000)⟩, ⟨146, true, (201871/1000000)⟩, ⟨368, true, (24411/200000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨128, false, (39699921897/62500000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 31, 34, 35, 40, 42, 45, 47, 48, 49, 50, 51, 52, 55, 56, 58, 62, 65, 66, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 29, [33, 67, 28, 68, 24, 41, 47], ⟨379, true, (138871/1000000)⟩⟩, ⟨.polynomial 78, [39, 88, 10], ⟨28, true, (41273/125000)⟩⟩, ⟨.polynomial 93, [27, 89, 45], ⟨38, true, (19291/62500)⟩⟩, ⟨.polynomial 80, [28, 14, 81], ⟨39, true, (78593/200000)⟩⟩, ⟨.polynomial 31, [14, 93, 80], ⟨45, true, (12143/40000)⟩⟩, ⟨.polynomial 81, [15, 5, 77], ⟨49, true, (340731/1000000)⟩⟩, ⟨.polynomial 33, [92, 89, 29], ⟨235, true, (82757/250000)⟩⟩, ⟨.polynomial 94, [93, 21, 85], ⟨239, true, (351339/1000000)⟩⟩]
def state60 : List Endpoint := [⟨239, true, (351339/1000000)⟩, ⟨235, true, (82757/250000)⟩, ⟨49, true, (340731/1000000)⟩, ⟨45, true, (12143/40000)⟩, ⟨39, true, (78593/200000)⟩, ⟨38, true, (19291/62500)⟩, ⟨28, true, (41273/125000)⟩, ⟨379, true, (138871/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 99, [92, 23, 50], ⟨124, true, (427087/1000000)⟩⟩, ⟨.polynomial 82, [92, 18, 11], ⟨258, true, (407263/1000000)⟩⟩, ⟨.polynomial 95, [17, 89, 52], ⟨134, true, (446169/1000000)⟩⟩, ⟨.polynomial 36, [30, 10, 79], ⟨359, true, (185739/500000)⟩⟩, ⟨.polynomial 38, [91, 55, 15], ⟨138, true, (165713/500000)⟩⟩, ⟨.polynomial 40, [34, 85, 80], ⟨489, true, (66877/200000)⟩⟩, ⟨.polynomial 42, [30], ⟨13, true, (10979/100000)⟩⟩, ⟨.polynomial 43, [4], ⟨145, false, (553831/1000000)⟩⟩]
def state61 : List Endpoint := [⟨145, false, (553831/1000000)⟩, ⟨13, true, (10979/100000)⟩, ⟨489, true, (66877/200000)⟩, ⟨138, true, (165713/500000)⟩, ⟨359, true, (185739/500000)⟩, ⟨134, true, (446169/1000000)⟩, ⟨258, true, (407263/1000000)⟩, ⟨124, true, (427087/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 44, [34], ⟨135, false, (870273/1000000)⟩⟩, ⟨.polynomial 44, [50], ⟨345, false, (147607/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [84, 102, 30, 56, 15, 103, 98], ⟨368, true, (61033/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [84, 101, 108, 58, 54, 12], ⟨357, true, (139609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [84, 29, 107, 58, 15, 50, 95], ⟨456, true, (176179/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [85, 30, 108, 59, 38, 12, 41], ⟨146, true, (12661/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [86, 31, 109, 60, 32, 51, 43], ⟨467, true, (162121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [87, 32, 110, 61, 17, 57, 9], ⟨469, true, (49677/125000)⟩⟩]
def state62 : List Endpoint := [⟨469, true, (49677/125000)⟩, ⟨467, true, (162121/1000000)⟩, ⟨146, true, (12661/62500)⟩, ⟨456, true, (176179/1000000)⟩, ⟨357, true, (139609/1000000)⟩, ⟨368, true, (61033/500000)⟩, ⟨345, false, (147607/500000)⟩, ⟨135, false, (870273/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [86, 47, 55, 49, 112, 51, 94], ⟨169, true, (209673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [87, 5, 114, 62, 113, 52, 95], ⟨179, true, (125013/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [87, 7, 113, 51, 66, 62, 30], ⟨167, true, (168083/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [87, 6, 110, 111, 117, 44, 43], ⟨16, true, (20151/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 5,1, true⟩, [88, 7, 111, 112, 85, 12], ⟨156, false, (155249/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [87, 101, 42, 58, 51, 15], ⟨478, true, (74467/500000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [86, 33, 39, 45, 43, 4, 97], ⟨679, true, (28279/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [83, 103, 30, 37, 16, 48, 119], ⟨17, true, (101591/1000000)⟩⟩]
def state63 : List Endpoint := [⟨17, true, (101591/1000000)⟩, ⟨679, true, (28279/250000)⟩, ⟨478, true, (74467/500000)⟩, ⟨156, false, (155249/250000)⟩, ⟨16, true, (20151/200000)⟩, ⟨167, true, (168083/1000000)⟩, ⟨179, true, (125013/1000000)⟩, ⟨169, true, (209673/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [15, 58, 111, 55, 67, 17], ⟨36, true, (93611/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [16, 59, 112, 56, 15, 17], ⟨456, false, (194817/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [17, 105, 70, 14, 125, 66, 124], ⟨27, true, (121173/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [86, 38, 16, 114, 126, 125, 33], ⟨26, true, (65637/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [86, 11, 114, 115, 69, 24], ⟨356, true, (145061/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [87, 12, 115, 116, 117, 57, 23], ⟨468, true, (35939/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [87, 12, 110, 111, 0, 41, 39], ⟨678, true, (14197/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [87, 106, 111, 9, 46, 20, 117], ⟨367, true, (105007/1000000)⟩⟩]
def state64 : List Endpoint := [⟨367, true, (105007/1000000)⟩, ⟨678, true, (14197/100000)⟩, ⟨468, true, (35939/250000)⟩, ⟨356, true, (145061/1000000)⟩, ⟨26, true, (65637/500000)⟩, ⟨27, true, (121173/500000)⟩, ⟨456, false, (194817/500000)⟩, ⟨36, true, (93611/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨367, true, (105007/1000000)⟩, ⟨678, true, (14197/100000)⟩, ⟨468, true, (35939/250000)⟩, ⟨356, true, (145061/1000000)⟩, ⟨26, true, (65637/500000)⟩, ⟨27, true, (121173/500000)⟩, ⟨456, false, (194817/500000)⟩, ⟨36, true, (93611/1000000)⟩, ⟨17, true, (101591/1000000)⟩, ⟨679, true, (28279/250000)⟩, ⟨478, true, (74467/500000)⟩, ⟨156, false, (155249/250000)⟩, ⟨16, true, (20151/200000)⟩, ⟨167, true, (168083/1000000)⟩, ⟨179, true, (125013/1000000)⟩, ⟨169, true, (209673/1000000)⟩, ⟨469, true, (49677/125000)⟩, ⟨467, true, (162121/1000000)⟩, ⟨146, true, (12661/62500)⟩, ⟨456, true, (176179/1000000)⟩, ⟨357, true, (139609/1000000)⟩, ⟨368, true, (61033/500000)⟩, ⟨345, false, (147607/500000)⟩, ⟨135, false, (870273/1000000)⟩, ⟨138, true, (165713/500000)⟩, ⟨134, true, (446169/1000000)⟩, ⟨258, true, (407263/1000000)⟩, ⟨239, true, (351339/1000000)⟩, ⟨49, true, (340731/1000000)⟩, ⟨45, true, (12143/40000)⟩, ⟨39, true, (78593/200000)⟩, ⟨38, true, (19291/62500)⟩, ⟨379, true, (138871/1000000)⟩, ⟨568, true, (208309/1000000)⟩, ⟨168, true, (116371/1000000)⟩, ⟨178, true, (12599/62500)⟩, ⟨578, true, (114571/1000000)⟩, ⟨346, true, (75649/500000)⟩, ⟨89, true, (82051/250000)⟩, ⟨268, true, (52977/500000)⟩, ⟨69, true, (51591/250000)⟩, ⟨46, true, (32441/200000)⟩, ⟨126, true, (16527/125000)⟩, ⟨15, true, (10979/100000)⟩, ⟨345, true, (129727/1000000)⟩, ⟨248, true, (19679/125000)⟩, ⟨139, true, (49243/125000)⟩, ⟨56, true, (16947/50000)⟩, ⟨135, true, (352393/500000)⟩, ⟨35, true, (352393/500000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 29, 30, 32, 34, 35, 36, 37, 39, 42, 43, 44, 45, 47, 48, 49, 51, 52, 55, 56, 58, 62, 67, 71, 73, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [11, 13, 74, 76, 44, 25, 37], ⟨347, true, (180347/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [54, 36, 37, 77, 48, 13, 93], ⟨67, true, (30777/200000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [54, 74, 75, 38, 51, 33, 32], ⟨37, true, (188381/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [55, 75, 76, 39, 51, 27, 49], ⟨137, true, (392773/1000000)⟩⟩, ⟨.polynomial 47, [4, 78], ⟨35, true, (704857/1000000)⟩⟩, ⟨.polynomial 48, [91, 14], ⟨249, true, (356483/500000)⟩⟩, ⟨.polynomial 49, [6, 80], ⟨135, true, (704857/1000000)⟩⟩, ⟨.polynomial 50, [12, 101, 94], ⟨25, true, (214173/500000)⟩⟩]
def state65 : List Endpoint := [⟨25, true, (214173/500000)⟩, ⟨135, true, (704857/1000000)⟩, ⟨249, true, (356483/500000)⟩, ⟨35, true, (704857/1000000)⟩, ⟨137, true, (392773/1000000)⟩, ⟨37, true, (188381/500000)⟩, ⟨67, true, (30777/200000)⟩, ⟨347, true, (180347/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 108, [12, 100, 47], ⟨28, true, (82557/250000)⟩⟩, ⟨.polynomial 100, [16, 50, 46], ⟨34, true, (203557/500000)⟩⟩, ⟨.polynomial 52, [104, 8, 84], ⟨56, true, (67977/200000)⟩⟩, ⟨.polynomial 96, [102, 97, 11], ⟨237, true, (291007/1000000)⟩⟩, ⟨.polynomial 54, [101, 100, 31], ⟨245, true, (362179/1000000)⟩⟩, ⟨.polynomial 101, [102, 55, 31], ⟨124, true, (26737/62500)⟩⟩, ⟨.polynomial 55, [103, 100, 31], ⟨247, true, (348121/1000000)⟩⟩, ⟨.polynomial 58, [101, 54, 16], ⟨278, true, (85231/250000)⟩⟩]
def state66 : List Endpoint := [⟨278, true, (85231/250000)⟩, ⟨247, true, (348121/1000000)⟩, ⟨124, true, (26737/62500)⟩, ⟨245, true, (362179/1000000)⟩, ⟨237, true, (291007/1000000)⟩, ⟨56, true, (67977/200000)⟩, ⟨34, true, (203557/500000)⟩, ⟨28, true, (82557/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 87, [53, 100, 34], ⟨134, true, (223437/500000)⟩⟩, ⟨.polynomial 102, [16, 49, 94], ⟨349, true, (206109/500000)⟩⟩, ⟨.polynomial 59, [38, 50, 91], ⟨359, true, (9287/25000)⟩⟩, ⟨.polynomial 60, [103, 40, 53], ⟨138, true, (331437/1000000)⟩⟩, ⟨.polynomial 61, [104, 103, 35], ⟨139, true, (395673/1000000)⟩⟩, ⟨.polynomial 62, [99, 98, 35], ⟨149, true, (311013/1000000)⟩⟩, ⟨.polynomial 63, [32, 99, 94], ⟨489, true, (167467/500000)⟩⟩, ⟨.polynomial 64, [99, 97, 36], ⟨156, true, (354083/1000000)⟩⟩]
def state67 : List Endpoint := [⟨156, true, (354083/1000000)⟩, ⟨489, true, (167467/500000)⟩, ⟨149, true, (311013/1000000)⟩, ⟨139, true, (395673/1000000)⟩, ⟨138, true, (331437/1000000)⟩, ⟨359, true, (9287/25000)⟩, ⟨349, true, (206109/500000)⟩, ⟨134, true, (223437/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 88, [98, 97, 33], ⟨569, true, (74779/250000)⟩⟩, ⟨.polynomial 1, [121, 68, 120, 20, 95], ⟨13, true, (549/5000)⟩⟩, ⟨.polynomial 109, [121, 64, 17, 119, 94], ⟨18, true, (14597/125000)⟩⟩, ⟨.polynomial 4, [117, 21, 54, 72, 87], ⟨234, true, (5551/40000)⟩⟩, ⟨.polynomial 89, [23, 112, 2, 31, 51], ⟨36, true, (749/8000)⟩⟩, ⟨.polynomial 65, [73, 9, 114, 22, 80], ⟨358, true, (18819/125000)⟩⟩, ⟨.polynomial 103, [115, 9, 12, 10, 81], ⟨389, true, (240529/1000000)⟩⟩, ⟨.polynomial 110, [24, 31, 51, 115, 81], ⟨356, true, (72561/500000)⟩⟩]
def state68 : List Endpoint := [⟨356, true, (72561/500000)⟩, ⟨389, true, (240529/1000000)⟩, ⟨358, true, (18819/125000)⟩, ⟨36, true, (749/8000)⟩, ⟨234, true, (5551/40000)⟩, ⟨18, true, (14597/125000)⟩, ⟨13, true, (549/5000)⟩, ⟨569, true, (74779/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨356, true, (72561/500000)⟩, ⟨389, true, (240529/1000000)⟩, ⟨358, true, (18819/125000)⟩, ⟨36, true, (749/8000)⟩, ⟨234, true, (5551/40000)⟩, ⟨18, true, (14597/125000)⟩, ⟨13, true, (549/5000)⟩, ⟨569, true, (74779/250000)⟩, ⟨156, true, (354083/1000000)⟩, ⟨489, true, (167467/500000)⟩, ⟨149, true, (311013/1000000)⟩, ⟨139, true, (395673/1000000)⟩, ⟨138, true, (331437/1000000)⟩, ⟨359, true, (9287/25000)⟩, ⟨134, true, (223437/500000)⟩, ⟨278, true, (85231/250000)⟩, ⟨247, true, (348121/1000000)⟩, ⟨124, true, (26737/62500)⟩, ⟨245, true, (362179/1000000)⟩, ⟨237, true, (291007/1000000)⟩, ⟨56, true, (67977/200000)⟩, ⟨34, true, (203557/500000)⟩, ⟨25, true, (214173/500000)⟩, ⟨135, true, (704857/1000000)⟩, ⟨249, true, (356483/500000)⟩, ⟨35, true, (704857/1000000)⟩, ⟨137, true, (392773/1000000)⟩, ⟨37, true, (188381/500000)⟩, ⟨367, true, (105007/1000000)⟩, ⟨468, true, (35939/250000)⟩, ⟨26, true, (65637/500000)⟩, ⟨27, true, (121173/500000)⟩, ⟨456, false, (194817/500000)⟩, ⟨17, true, (101591/1000000)⟩, ⟨16, true, (20151/200000)⟩, ⟨179, true, (125013/1000000)⟩, ⟨169, true, (209673/1000000)⟩, ⟨469, true, (49677/125000)⟩, ⟨146, true, (12661/62500)⟩, ⟨368, true, (61033/500000)⟩, ⟨345, false, (147607/500000)⟩, ⟨135, false, (870273/1000000)⟩, ⟨258, true, (407263/1000000)⟩, ⟨49, true, (340731/1000000)⟩, ⟨45, true, (12143/40000)⟩, ⟨379, true, (138871/1000000)⟩, ⟨568, true, (208309/1000000)⟩, ⟨69, true, (51591/250000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 32, 34, 36, 37, 38, 40, 44, 46, 47, 48, 50, 53, 54, 55, 58, 60, 61, 64, 65, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 104, [21, 78, 44, 83, 40], ⟨48, true, (44777/200000)⟩⟩, ⟨.polynomial 66, [5, 79, 19, 84, 41], ⟨248, true, (157813/1000000)⟩⟩, ⟨.polynomial 67, [18, 11, 0, 77, 63], ⟨478, true, (149793/1000000)⟩⟩, ⟨.polynomial 68, [17, 81, 86, 83, 43], ⟨148, true, (57167/250000)⟩⟩, ⟨.polynomial 69, [27, 82, 6, 84, 55], ⟨345, true, (129761/1000000)⟩⟩, ⟨.polynomial 12, [98, 15, 96, 22, 64], ⟨14, true, (66297/500000)⟩⟩, ⟨.polynomial 13, [12, 79, 97, 29, 60], ⟨15, true, (109801/1000000)⟩⟩, ⟨.polynomial 98, [94, 15, 93, 45, 39], ⟨126, true, (66433/500000)⟩⟩]
def state69 : List Endpoint := [⟨126, true, (66433/500000)⟩, ⟨15, true, (109801/1000000)⟩, ⟨14, true, (66297/500000)⟩, ⟨345, true, (129761/1000000)⟩, ⟨148, true, (57167/250000)⟩, ⟨478, true, (149793/1000000)⟩, ⟨248, true, (157813/1000000)⟩, ⟨48, true, (44777/200000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 90, [95, 15, 94, 45, 40], ⟨269, true, (41563/250000)⟩⟩, ⟨.polynomial 97, [28, 84, 25, 54, 66], ⟨279, true, (43589/250000)⟩⟩, ⟨.polynomial 19, [8, 57, 19, 40, 34, 100, 68], ⟨46, true, (10187/62500)⟩⟩, ⟨.polynomial 70, [84, 14, 22, 31, 24, 45, 52], ⟨69, true, (103771/500000)⟩⟩, ⟨.polynomial 91, [6, 97, 88, 34, 45, 30, 72], ⟨47, true, (3693/31250)⟩⟩, ⟨.polynomial 72, [91, 102, 15, 100, 96, 99, 53], ⟨268, true, (53011/500000)⟩⟩, ⟨.polynomial 105, [13, 25, 23, 20, 57, 26, 63], ⟨89, true, (330501/1000000)⟩⟩, ⟨.polynomial 73, [13, 96, 24, 104, 39, 54, 73], ⟨346, true, (37899/250000)⟩⟩]
def state70 : List Endpoint := [⟨346, true, (37899/250000)⟩, ⟨89, true, (330501/1000000)⟩, ⟨268, true, (53011/500000)⟩, ⟨47, true, (3693/31250)⟩, ⟨69, true, (103771/500000)⟩, ⟨46, true, (10187/62500)⟩, ⟨279, true, (43589/250000)⟩, ⟨269, true, (41563/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 106, [39, 13, 28, 95, 18, 92, 67], ⟨347, true, (9073/50000)⟩⟩, ⟨.polynomial 74, [102, 26, 32, 94, 59, 92, 78], ⟨578, true, (5747/50000)⟩⟩, ⟨.polynomial 107, [101, 53, 27, 44, 19, 94, 74], ⟨178, true, (4059/20000)⟩⟩, ⟨.polynomial 27, [42, 109, 12, 58, 25, 65, 84], ⟨168, true, (116473/1000000)⟩⟩, ⟨.polynomial 76, [15, 0, 100, 59, 43, 49, 69], ⟨568, true, (104367/500000)⟩⟩, ⟨.polynomial 92, [17, 102, 33, 58, 104, 57, 70], ⟨689, true, (59807/250000)⟩⟩, ⟨.polynomial 77, [47, 57, 15, 67, 28, 93, 63], ⟨79, true, (65253/500000)⟩⟩, ⟨.polynomial 29, [46, 93, 35, 94, 25, 58, 74], ⟨379, true, (138979/1000000)⟩⟩]
def state71 : List Endpoint := [⟨379, true, (138979/1000000)⟩, ⟨79, true, (65253/500000)⟩, ⟨689, true, (59807/250000)⟩, ⟨568, true, (104367/500000)⟩, ⟨168, true, (116473/1000000)⟩, ⟨178, true, (4059/20000)⟩, ⟨578, true, (5747/50000)⟩, ⟨347, true, (9073/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 78, [54, 114, 10], ⟨28, true, (41287/125000)⟩⟩, ⟨.polynomial 93, [28, 115, 64], ⟨38, true, (308691/1000000)⟩⟩, ⟨.polynomial 80, [29, 14, 107], ⟨39, true, (394167/1000000)⟩⟩, ⟨.polynomial 31, [14, 119, 106], ⟨45, true, (19011/62500)⟩⟩, ⟨.polynomial 81, [15, 5, 103], ⟨49, true, (170841/500000)⟩⟩, ⟨.polynomial 33, [118, 115, 29], ⟨235, true, (165561/500000)⟩⟩, ⟨.polynomial 94, [119, 21, 111], ⟨239, true, (88063/250000)⟩⟩, ⟨.polynomial 99, [118, 23, 69], ⟨124, true, (214221/500000)⟩⟩]
def state72 : List Endpoint := [⟨124, true, (214221/500000)⟩, ⟨239, true, (88063/250000)⟩, ⟨235, true, (165561/500000)⟩, ⟨49, true, (170841/500000)⟩, ⟨45, true, (19011/62500)⟩, ⟨39, true, (394167/1000000)⟩, ⟨38, true, (308691/1000000)⟩, ⟨28, true, (41287/125000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 82, [118, 18, 11], ⟨258, true, (101939/250000)⟩⟩, ⟨.polynomial 95, [17, 115, 71], ⟨134, true, (111793/250000)⟩⟩, ⟨.polynomial 111, [17, 10, 109], ⟨349, true, (413439/1000000)⟩⟩, ⟨.polynomial 38, [117, 74, 15], ⟨138, true, (331539/1000000)⟩⟩, ⟨.polynomial 40, [33, 111, 106], ⟨489, true, (335793/1000000)⟩⟩, ⟨.polynomial 43, [3], ⟨145, false, (138207/250000)⟩⟩, ⟨.polynomial 44, [33], ⟨135, false, (870239/1000000)⟩⟩, ⟨.polynomial 44, [62], ⟨345, false, (295143/1000000)⟩⟩]
def state73 : List Endpoint := [⟨345, false, (295143/1000000)⟩, ⟨135, false, (870239/1000000)⟩, ⟨145, false, (138207/250000)⟩, ⟨489, true, (335793/1000000)⟩, ⟨138, true, (331539/1000000)⟩, ⟨349, true, (413439/1000000)⟩, ⟨134, true, (111793/250000)⟩, ⟨258, true, (101939/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨345, false, (295143/1000000)⟩, ⟨135, false, (870239/1000000)⟩, ⟨145, false, (138207/250000)⟩, ⟨489, true, (335793/1000000)⟩, ⟨138, true, (331539/1000000)⟩, ⟨349, true, (413439/1000000)⟩, ⟨258, true, (101939/250000)⟩, ⟨124, true, (214221/500000)⟩, ⟨239, true, (88063/250000)⟩, ⟨235, true, (165561/500000)⟩, ⟨49, true, (170841/500000)⟩, ⟨45, true, (19011/62500)⟩, ⟨39, true, (394167/1000000)⟩, ⟨38, true, (308691/1000000)⟩, ⟨28, true, (41287/125000)⟩, ⟨379, true, (138979/1000000)⟩, ⟨79, true, (65253/500000)⟩, ⟨689, true, (59807/250000)⟩, ⟨568, true, (104367/500000)⟩, ⟨168, true, (116473/1000000)⟩, ⟨178, true, (4059/20000)⟩, ⟨578, true, (5747/50000)⟩, ⟨346, true, (37899/250000)⟩, ⟨89, true, (330501/1000000)⟩, ⟨268, true, (53011/500000)⟩, ⟨47, true, (3693/31250)⟩, ⟨69, true, (103771/500000)⟩, ⟨46, true, (10187/62500)⟩, ⟨279, true, (43589/250000)⟩, ⟨126, true, (66433/500000)⟩, ⟨15, true, (109801/1000000)⟩, ⟨14, true, (66297/500000)⟩, ⟨345, true, (129761/1000000)⟩, ⟨148, true, (57167/250000)⟩, ⟨478, true, (149793/1000000)⟩, ⟨248, true, (157813/1000000)⟩, ⟨356, true, (72561/500000)⟩, ⟨36, true, (749/8000)⟩, ⟨18, true, (14597/125000)⟩, ⟨156, true, (354083/1000000)⟩, ⟨139, true, (395673/1000000)⟩, ⟨247, true, (348121/1000000)⟩, ⟨245, true, (362179/1000000)⟩, ⟨56, true, (67977/200000)⟩, ⟨25, true, (214173/500000)⟩, ⟨135, true, (704857/1000000)⟩, ⟨249, true, (356483/500000)⟩, ⟨35, true, (704857/1000000)⟩, ⟨137, true, (392773/1000000)⟩, ⟨37, true, (188381/500000)⟩, ⟨367, true, (105007/1000000)⟩, ⟨26, true, (65637/500000)⟩, ⟨27, true, (121173/500000)⟩, ⟨17, true, (101591/1000000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 43, 45, 48, 51, 56, 58, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [75, 93, 27, 51, 13, 94, 89], ⟨368, true, (122071/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [75, 92, 99, 53, 48, 10], ⟨357, true, (139631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [75, 26, 98, 53, 13, 44, 86], ⟨456, true, (22047/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [76, 27, 99, 54, 34, 10, 36], ⟨146, true, (203141/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [77, 28, 100, 55, 29, 45, 38], ⟨467, true, (16307/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [78, 29, 101, 56, 15, 51, 8], ⟨469, true, (398561/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [79, 30, 102, 57, 22, 34, 82], ⟨679, true, (113293/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 43, 50, 44, 104, 47, 86], ⟨169, true, (21067/100000)⟩⟩]
def state74 : List Endpoint := [⟨169, true, (21067/100000)⟩, ⟨679, true, (113293/1000000)⟩, ⟨469, true, (398561/1000000)⟩, ⟨467, true, (16307/100000)⟩, ⟨146, true, (203141/1000000)⟩, ⟨456, true, (22047/125000)⟩, ⟨357, true, (139631/1000000)⟩, ⟨368, true, (122071/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [79, 6, 106, 57, 105, 48, 87], ⟨179, true, (125197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [79, 8, 105, 46, 62, 57, 29], ⟨167, true, (2633/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [79, 7, 102, 103, 109, 41, 40], ⟨16, true, (100809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [78, 92, 39, 52, 46, 14], ⟨478, true, (75067/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 51, 100, 48, 12, 14], ⟨456, false, (194451/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 93, 61, 11, 113, 57, 112], ⟨27, true, (122177/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [68, 4, 64, 102, 59, 12], ⟨356, true, (1161/8000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [76, 34, 14, 103, 115, 114, 29], ⟨26, true, (32823/250000)⟩⟩]
def state75 : List Endpoint := [⟨26, true, (32823/250000)⟩, ⟨356, true, (1161/8000)⟩, ⟨27, true, (122177/500000)⟩, ⟨456, false, (194451/500000)⟩, ⟨478, true, (75067/500000)⟩, ⟨16, true, (100809/1000000)⟩, ⟨167, true, (2633/15625)⟩, ⟨179, true, (125197/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [76, 8, 103, 104, 105, 49, 19], ⟨468, true, (144009/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [76, 8, 98, 99, 0, 36, 34], ⟨678, true, (142299/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [76, 94, 99, 6, 49, 56, 115], ⟨17, true, (101709/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [77, 95, 100, 7, 41, 18, 106], ⟨367, true, (13131/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [77, 40, 41, 100, 63, 9, 116], ⟨67, true, (38633/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [77, 97, 98, 42, 68, 34, 33], ⟨37, true, (94261/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [78, 98, 99, 43, 67, 26, 62], ⟨137, true, (196593/500000)⟩⟩, ⟨.polynomial 47, [3, 101], ⟨35, true, (352449/500000)⟩⟩]
def state76 : List Endpoint := [⟨35, true, (352449/500000)⟩, ⟨137, true, (196593/500000)⟩, ⟨37, true, (94261/250000)⟩, ⟨67, true, (38633/250000)⟩, ⟨367, true, (13131/125000)⟩, ⟨17, true, (101709/1000000)⟩, ⟨678, true, (142299/1000000)⟩, ⟨468, true, (144009/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨35, true, (352449/500000)⟩, ⟨137, true, (196593/500000)⟩, ⟨37, true, (94261/250000)⟩, ⟨67, true, (38633/250000)⟩, ⟨367, true, (13131/125000)⟩, ⟨17, true, (101709/1000000)⟩, ⟨678, true, (142299/1000000)⟩, ⟨468, true, (144009/1000000)⟩, ⟨26, true, (32823/250000)⟩, ⟨356, true, (1161/8000)⟩, ⟨27, true, (122177/500000)⟩, ⟨456, false, (194451/500000)⟩, ⟨478, true, (75067/500000)⟩, ⟨16, true, (100809/1000000)⟩, ⟨167, true, (2633/15625)⟩, ⟨179, true, (125197/1000000)⟩, ⟨169, true, (21067/100000)⟩, ⟨679, true, (113293/1000000)⟩, ⟨469, true, (398561/1000000)⟩, ⟨467, true, (16307/100000)⟩, ⟨146, true, (203141/1000000)⟩, ⟨456, true, (22047/125000)⟩, ⟨357, true, (139631/1000000)⟩, ⟨368, true, (122071/1000000)⟩, ⟨345, false, (295143/1000000)⟩, ⟨135, false, (870239/1000000)⟩, ⟨349, true, (413439/1000000)⟩, ⟨258, true, (101939/250000)⟩, ⟨239, true, (88063/250000)⟩, ⟨379, true, (138979/1000000)⟩, ⟨568, true, (104367/500000)⟩, ⟨168, true, (116473/1000000)⟩, ⟨346, true, (37899/250000)⟩, ⟨89, true, (330501/1000000)⟩, ⟨268, true, (53011/500000)⟩, ⟨69, true, (103771/500000)⟩, ⟨126, true, (66433/500000)⟩, ⟨15, true, (109801/1000000)⟩, ⟨345, true, (129761/1000000)⟩, ⟨248, true, (157813/1000000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨29, false, (131092602201/250000000000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 32, 39, 42, 43, 46, 47, 48, 50, 53, 54, 56, 59, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 48, [76, 17], ⟨249, true, (713143/1000000)⟩⟩, ⟨.polynomial 49, [5, 65], ⟨135, true, (352449/500000)⟩⟩, ⟨.polynomial 50, [12, 86, 79], ⟨25, true, (215177/500000)⟩⟩, ⟨.polynomial 108, [11, 85, 37], ⟨28, true, (165157/500000)⟩⟩, ⟨.polynomial 52, [88, 7, 68], ⟨56, true, (85133/250000)⟩⟩, ⟨.polynomial 96, [86, 81, 9], ⟨237, true, (36381/125000)⟩⟩, ⟨.polynomial 54, [85, 84, 27], ⟨245, true, (45297/125000)⟩⟩, ⟨.polynomial 101, [86, 43, 27], ⟨124, true, (429007/1000000)⟩⟩]
def state77 : List Endpoint := [⟨124, true, (429007/1000000)⟩, ⟨245, true, (45297/125000)⟩, ⟨237, true, (36381/125000)⟩, ⟨56, true, (85133/250000)⟩, ⟨28, true, (165157/500000)⟩, ⟨25, true, (215177/500000)⟩, ⟨135, true, (352449/500000)⟩, ⟨249, true, (713143/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 55, [87, 84, 27], ⟨247, true, (34907/100000)⟩⟩, ⟨.polynomial 58, [85, 43, 15], ⟨278, true, (341321/1000000)⟩⟩, ⟨.polynomial 87, [42, 84, 30], ⟨134, true, (447737/1000000)⟩⟩, ⟨.polynomial 59, [33, 40, 74], ⟨359, true, (37161/100000)⟩⟩, ⟨.polynomial 60, [86, 35, 43], ⟨138, true, (41443/125000)⟩⟩, ⟨.polynomial 61, [87, 86, 29], ⟨139, true, (39667/100000)⟩⟩, ⟨.polynomial 62, [82, 81, 29], ⟨149, true, (311197/1000000)⟩⟩, ⟨.polynomial 63, [27, 82, 77], ⟨489, true, (168067/500000)⟩⟩]
def state78 : List Endpoint := [⟨489, true, (168067/500000)⟩, ⟨149, true, (311197/1000000)⟩, ⟨139, true, (39667/100000)⟩, ⟨138, true, (41443/125000)⟩, ⟨359, true, (37161/100000)⟩, ⟨134, true, (447737/1000000)⟩, ⟨278, true, (341321/1000000)⟩, ⟨247, true, (34907/100000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 64, [82, 80, 30], ⟨156, true, (22157/62500)⟩⟩, ⟨.polynomial 88, [81, 80, 34], ⟨569, true, (299293/1000000)⟩⟩, ⟨.polynomial 1, [104, 55, 103, 18, 78], ⟨13, true, (109807/1000000)⟩⟩, ⟨.polynomial 109, [104, 52, 15, 102, 77], ⟨18, true, (117199/1000000)⟩⟩, ⟨.polynomial 4, [100, 19, 48, 59, 70], ⟨234, true, (139111/1000000)⟩⟩, ⟨.polynomial 89, [21, 95, 2, 30, 46], ⟨36, true, (46821/500000)⟩⟩, ⟨.polynomial 65, [60, 9, 97, 20, 63], ⟨358, true, (2353/15625)⟩⟩, ⟨.polynomial 103, [98, 9, 49, 10, 64], ⟨389, true, (754/3125)⟩⟩]
def state79 : List Endpoint := [⟨389, true, (754/3125)⟩, ⟨358, true, (2353/15625)⟩, ⟨36, true, (46821/500000)⟩, ⟨234, true, (139111/1000000)⟩, ⟨18, true, (117199/1000000)⟩, ⟨13, true, (109807/1000000)⟩, ⟨569, true, (299293/1000000)⟩, ⟨156, true, (22157/62500)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 110, [22, 28, 46, 98, 64], ⟨356, true, (145181/1000000)⟩⟩, ⟨.polynomial 66, [4, 95, 18, 100, 49], ⟨248, true, (158019/1000000)⟩⟩, ⟨.polynomial 67, [17, 10, 0, 93, 79], ⟨478, true, (2354/15625)⟩⟩, ⟨.polynomial 68, [16, 97, 102, 99, 51], ⟨148, true, (45799/200000)⟩⟩, ⟨.polynomial 69, [26, 98, 5, 100, 71], ⟨345, true, (129779/1000000)⟩⟩, ⟨.polynomial 12, [114, 14, 112, 21, 80], ⟨14, true, (26569/200000)⟩⟩, ⟨.polynomial 13, [11, 95, 113, 28, 76], ⟨15, true, (6863/62500)⟩⟩, ⟨.polynomial 98, [110, 14, 109, 51, 42], ⟨126, true, (66677/500000)⟩⟩]
def state80 : List Endpoint := [⟨126, true, (66677/500000)⟩, ⟨15, true, (6863/62500)⟩, ⟨14, true, (26569/200000)⟩, ⟨345, true, (129779/1000000)⟩, ⟨148, true, (45799/200000)⟩, ⟨478, true, (2354/15625)⟩, ⟨248, true, (158019/1000000)⟩, ⟨356, true, (145181/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 90, [111, 14, 110, 50, 43], ⟨269, true, (166881/1000000)⟩⟩, ⟨.polynomial 97, [27, 100, 24, 62, 82], ⟨279, true, (43689/250000)⟩⟩, ⟨.polynomial 19, [8, 69, 18, 42, 33, 116, 84], ⟨46, true, (81729/500000)⟩⟩, ⟨.polynomial 70, [100, 13, 21, 30, 23, 48, 60], ⟨69, true, (8331/40000)⟩⟩, ⟨.polynomial 91, [6, 113, 104, 33, 41, 29, 88], ⟨47, true, (59269/500000)⟩⟩, ⟨.polynomial 72, [107, 118, 14, 116, 112, 115, 61], ⟨268, true, (5303/50000)⟩⟩, ⟨.polynomial 73, [12, 111, 22, 119, 37, 61, 88], ⟨346, true, (75887/500000)⟩⟩, ⟨.polynomial 106, [37, 12, 26, 110, 16, 107, 82], ⟨347, true, (91109/500000)⟩⟩]
def state81 : List Endpoint := [⟨347, true, (91109/500000)⟩, ⟨346, true, (75887/500000)⟩, ⟨268, true, (5303/50000)⟩, ⟨47, true, (59269/500000)⟩, ⟨69, true, (8331/40000)⟩, ⟨46, true, (81729/500000)⟩, ⟨279, true, (43689/250000)⟩, ⟨269, true, (166881/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨347, true, (91109/500000)⟩, ⟨346, true, (75887/500000)⟩, ⟨268, true, (5303/50000)⟩, ⟨47, true, (59269/500000)⟩, ⟨69, true, (8331/40000)⟩, ⟨46, true, (81729/500000)⟩, ⟨279, true, (43689/250000)⟩, ⟨269, true, (166881/1000000)⟩, ⟨126, true, (66677/500000)⟩, ⟨15, true, (6863/62500)⟩, ⟨14, true, (26569/200000)⟩, ⟨345, true, (129779/1000000)⟩, ⟨148, true, (45799/200000)⟩, ⟨478, true, (2354/15625)⟩, ⟨248, true, (158019/1000000)⟩, ⟨356, true, (145181/1000000)⟩, ⟨389, true, (754/3125)⟩, ⟨358, true, (2353/15625)⟩, ⟨36, true, (46821/500000)⟩, ⟨18, true, (117199/1000000)⟩, ⟨13, true, (109807/1000000)⟩, ⟨156, true, (22157/62500)⟩, ⟨489, true, (168067/500000)⟩, ⟨139, true, (39667/100000)⟩, ⟨138, true, (41443/125000)⟩, ⟨278, true, (341321/1000000)⟩, ⟨247, true, (34907/100000)⟩, ⟨245, true, (45297/125000)⟩, ⟨56, true, (85133/250000)⟩, ⟨25, true, (215177/500000)⟩, ⟨135, true, (352449/500000)⟩, ⟨249, true, (713143/1000000)⟩, ⟨35, true, (352449/500000)⟩, ⟨137, true, (196593/500000)⟩, ⟨37, true, (94261/250000)⟩, ⟨367, true, (13131/125000)⟩, ⟨17, true, (101709/1000000)⟩, ⟨468, true, (144009/1000000)⟩, ⟨26, true, (32823/250000)⟩, ⟨27, true, (122177/500000)⟩, ⟨179, true, (125197/1000000)⟩, ⟨169, true, (21067/100000)⟩, ⟨469, true, (398561/1000000)⟩, ⟨146, true, (203141/1000000)⟩, ⟨368, true, (122071/1000000)⟩, ⟨135, false, (870239/1000000)⟩, ⟨258, true, (101939/250000)⟩, ⟨379, true, (138979/1000000)⟩, ⟨568, true, (104367/500000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 27, 30, 31, 33, 35, 37, 38, 39, 40, 41, 42, 44, 45, 47, 48, 50, 55, 56, 58, 60, 63, 65, 67, 69, 70, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 74, [85, 22, 25, 77, 46, 75, 62], ⟨578, true, (57581/500000)⟩⟩, ⟨.polynomial 107, [84, 41, 23, 34, 17, 77, 58], ⟨178, true, (40761/200000)⟩⟩, ⟨.polynomial 27, [32, 92, 11, 46, 22, 50, 68], ⟨168, true, (58267/500000)⟩⟩, ⟨.polynomial 76, [14, 0, 83, 47, 33, 40, 53], ⟨568, true, (41801/200000)⟩⟩, ⟨.polynomial 92, [16, 85, 28, 46, 87, 45, 54], ⟨689, true, (47997/200000)⟩⟩, ⟨.polynomial 77, [37, 45, 14, 52, 25, 76, 50], ⟨79, true, (130681/1000000)⟩⟩, ⟨.polynomial 29, [36, 76, 30, 77, 23, 46, 58], ⟨379, true, (27807/200000)⟩⟩, ⟨.polynomial 78, [45, 97, 9], ⟨28, true, (20647/62500)⟩⟩]
def state82 : List Endpoint := [⟨28, true, (20647/62500)⟩, ⟨379, true, (27807/200000)⟩, ⟨79, true, (130681/1000000)⟩, ⟨689, true, (47997/200000)⟩, ⟨568, true, (41801/200000)⟩, ⟨168, true, (58267/500000)⟩, ⟨178, true, (40761/200000)⟩, ⟨578, true, (57581/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 93, [26, 98, 52], ⟨38, true, (308713/1000000)⟩⟩, ⟨.polynomial 80, [27, 13, 90], ⟨39, true, (394917/1000000)⟩⟩, ⟨.polynomial 31, [13, 102, 89], ⟨45, true, (152269/500000)⟩⟩, ⟨.polynomial 81, [14, 5, 86], ⟨49, true, (342219/1000000)⟩⟩, ⟨.polynomial 33, [101, 98, 27], ⟨235, true, (331181/1000000)⟩⟩, ⟨.polynomial 94, [102, 20, 94], ⟨239, true, (352881/1000000)⟩⟩, ⟨.polynomial 99, [101, 22, 57], ⟨124, true, (85899/200000)⟩⟩, ⟨.polynomial 82, [101, 17, 11], ⟨258, true, (81613/200000)⟩⟩]
def state83 : List Endpoint := [⟨258, true, (81613/200000)⟩, ⟨124, true, (85899/200000)⟩, ⟨239, true, (352881/1000000)⟩, ⟨235, true, (331181/1000000)⟩, ⟨49, true, (342219/1000000)⟩, ⟨45, true, (152269/500000)⟩, ⟨39, true, (394917/1000000)⟩, ⟨38, true, (308713/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 95, [17, 98, 59], ⟨134, true, (89583/200000)⟩⟩, ⟨.polynomial 111, [17, 10, 92], ⟨349, true, (414253/1000000)⟩⟩, ⟨.polynomial 38, [100, 62, 15], ⟨138, true, (66321/200000)⟩⟩, ⟨.polynomial 40, [32, 94, 89], ⟨489, true, (21041/62500)⟩⟩, ⟨.polynomial 43, [3], ⟨145, false, (110417/200000)⟩⟩, ⟨.polynomial 44, [32], ⟨135, false, (870221/1000000)⟩⟩, ⟨.polynomial 44, [52], ⟨345, false, (147551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [92, 110, 28, 61, 14, 111, 106], ⟨368, true, (61037/500000)⟩⟩]
def state84 : List Endpoint := [⟨368, true, (61037/500000)⟩, ⟨345, false, (147551/500000)⟩, ⟨135, false, (870221/1000000)⟩, ⟨145, false, (110417/200000)⟩, ⟨489, true, (21041/62500)⟩, ⟨138, true, (66321/200000)⟩, ⟨349, true, (414253/1000000)⟩, ⟨134, true, (89583/200000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [92, 109, 116, 63, 56, 11], ⟨357, true, (27929/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [92, 27, 115, 63, 14, 52, 103], ⟨456, true, (17649/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [93, 28, 116, 64, 36, 11, 38], ⟨146, true, (203543/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [94, 29, 117, 65, 30, 53, 40], ⟨467, true, (32729/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [95, 30, 118, 66, 16, 59, 8], ⟨469, true, (399251/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [96, 31, 119, 67, 23, 35, 99], ⟨679, true, (56697/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [96, 45, 58, 48, 121, 53, 103], ⟨169, true, (105641/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [97, 6, 123, 65, 122, 54, 104], ⟨179, true, (125303/1000000)⟩⟩]
def state85 : List Endpoint := [⟨179, true, (125303/1000000)⟩, ⟨169, true, (105641/500000)⟩, ⟨679, true, (56697/500000)⟩, ⟨469, true, (399251/1000000)⟩, ⟨467, true, (32729/200000)⟩, ⟨146, true, (203543/1000000)⟩, ⟨456, true, (17649/100000)⟩, ⟨357, true, (27929/200000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def kept86 : List Endpoint := [⟨179, true, (125303/1000000)⟩, ⟨169, true, (105641/500000)⟩, ⟨679, true, (56697/500000)⟩, ⟨469, true, (399251/1000000)⟩, ⟨467, true, (32729/200000)⟩, ⟨146, true, (203543/1000000)⟩, ⟨456, true, (17649/100000)⟩, ⟨357, true, (27929/200000)⟩, ⟨368, true, (61037/500000)⟩, ⟨345, false, (147551/500000)⟩, ⟨135, false, (870221/1000000)⟩, ⟨145, false, (110417/200000)⟩, ⟨489, true, (21041/62500)⟩, ⟨138, true, (66321/200000)⟩, ⟨349, true, (414253/1000000)⟩, ⟨258, true, (81613/200000)⟩, ⟨239, true, (352881/1000000)⟩, ⟨39, true, (394917/1000000)⟩, ⟨38, true, (308713/1000000)⟩, ⟨28, true, (20647/62500)⟩, ⟨379, true, (27807/200000)⟩, ⟨689, true, (47997/200000)⟩, ⟨568, true, (41801/200000)⟩, ⟨168, true, (58267/500000)⟩, ⟨178, true, (40761/200000)⟩, ⟨578, true, (57581/500000)⟩, ⟨346, true, (75887/500000)⟩, ⟨268, true, (5303/50000)⟩, ⟨69, true, (8331/40000)⟩, ⟨279, true, (43689/250000)⟩, ⟨126, true, (66677/500000)⟩, ⟨15, true, (6863/62500)⟩, ⟨14, true, (26569/200000)⟩, ⟨345, true, (129779/1000000)⟩, ⟨148, true, (45799/200000)⟩, ⟨248, true, (158019/1000000)⟩, ⟨356, true, (145181/1000000)⟩, ⟨36, true, (46821/500000)⟩, ⟨18, true, (117199/1000000)⟩, ⟨156, true, (22157/62500)⟩, ⟨139, true, (39667/100000)⟩, ⟨247, true, (34907/100000)⟩, ⟨56, true, (85133/250000)⟩, ⟨25, true, (215177/500000)⟩, ⟨135, true, (352449/500000)⟩, ⟨35, true, (352449/500000)⟩, ⟨137, true, (196593/500000)⟩, ⟨367, true, (13131/125000)⟩, ⟨17, true, (101709/1000000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (85343766907/125000000000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨149, false, (287763/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨245, false, (335802630281/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked86 : references state85 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 36, 38, 40, 41, 42, 43, 44, 46, 47, 50, 51, 53, 55, 58, 60, 61, 62, 64, 65, 67, 68, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept86 := by decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 8, 90, 37, 48, 46, 24], ⟨167, true, (16881/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [65, 7, 87, 88, 94, 33, 32], ⟨16, true, (25211/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [64, 77, 31, 43, 18, 59], ⟨379, false, (366789/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [65, 78, 32, 44, 38, 15], ⟨478, true, (9429/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 43, 86, 40, 13, 15], ⟨456, false, (194197/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [15, 79, 51, 12, 99, 48, 98], ⟨27, true, (15339/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [55, 5, 53, 88, 50, 13], ⟨356, true, (145183/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [63, 30, 15, 89, 101, 100, 26], ⟨26, true, (131301/1000000)⟩⟩]
def state86 : List Endpoint := [⟨26, true, (131301/1000000)⟩, ⟨356, true, (145183/1000000)⟩, ⟨27, true, (15339/62500)⟩, ⟨456, false, (194197/500000)⟩, ⟨478, true, (9429/62500)⟩, ⟨379, false, (366789/1000000)⟩, ⟨16, true, (25211/250000)⟩, ⟨167, true, (16881/100000)⟩] ++ kept86
theorem checked86 : replayWithCorners facts clauses kept86 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [63, 9, 89, 90, 91, 42, 20], ⟨468, true, (14417/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [63, 9, 84, 85, 0, 32, 30], ⟨678, true, (142499/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [63, 80, 85, 6, 42, 48, 101], ⟨17, true, (50901/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [64, 81, 86, 7, 37, 19, 92], ⟨367, true, (105073/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [64, 36, 37, 86, 54, 10, 102], ⟨67, true, (154953/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 0,3, false⟩, [64, 83, 84, 38, 58, 31, 30], ⟨37, true, (377219/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [65, 84, 85, 39, 58, 27, 54], ⟨137, true, (393427/1000000)⟩⟩, ⟨.polynomial 47, [3, 87], ⟨35, true, (704923/1000000)⟩⟩]
def state87 : List Endpoint := [⟨35, true, (704923/1000000)⟩, ⟨137, true, (393427/1000000)⟩, ⟨37, true, (377219/1000000)⟩, ⟨67, true, (154953/1000000)⟩, ⟨367, true, (105073/1000000)⟩, ⟨17, true, (50901/500000)⟩, ⟨678, true, (142499/1000000)⟩, ⟨468, true, (14417/100000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 48, [100, 18], ⟨249, true, (178311/250000)⟩⟩, ⟨.polynomial 49, [5, 89], ⟨135, true, (704923/1000000)⟩⟩, ⟨.polynomial 50, [12, 110, 103], ⟨25, true, (6741/15625)⟩⟩, ⟨.polynomial 52, [111, 6, 91], ⟨56, true, (340953/1000000)⟩⟩, ⟨.polynomial 96, [109, 104, 8], ⟨237, true, (291073/1000000)⟩⟩, ⟨.polynomial 54, [108, 107, 27], ⟨245, true, (36249/100000)⟩⟩, ⟨.polynomial 101, [109, 52, 27], ⟨124, true, (429897/1000000)⟩⟩, ⟨.polynomial 55, [110, 107, 27], ⟨247, true, (69929/200000)⟩⟩]
def state88 : List Endpoint := [⟨247, true, (69929/200000)⟩, ⟨124, true, (429897/1000000)⟩, ⟨245, true, (36249/100000)⟩, ⟨237, true, (291073/1000000)⟩, ⟨56, true, (340953/1000000)⟩, ⟨25, true, (6741/15625)⟩, ⟨135, true, (704923/1000000)⟩, ⟨249, true, (178311/250000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨247, true, (69929/200000)⟩, ⟨124, true, (429897/1000000)⟩, ⟨245, true, (36249/100000)⟩, ⟨237, true, (291073/1000000)⟩, ⟨56, true, (340953/1000000)⟩, ⟨25, true, (6741/15625)⟩, ⟨135, true, (704923/1000000)⟩, ⟨249, true, (178311/250000)⟩, ⟨35, true, (704923/1000000)⟩, ⟨137, true, (393427/1000000)⟩, ⟨37, true, (377219/1000000)⟩, ⟨367, true, (105073/1000000)⟩, ⟨17, true, (50901/500000)⟩, ⟨678, true, (142499/1000000)⟩, ⟨26, true, (131301/1000000)⟩, ⟨356, true, (145183/1000000)⟩, ⟨27, true, (15339/62500)⟩, ⟨456, false, (194197/500000)⟩, ⟨478, true, (9429/62500)⟩, ⟨379, false, (366789/1000000)⟩, ⟨16, true, (25211/250000)⟩, ⟨167, true, (16881/100000)⟩, ⟨179, true, (125303/1000000)⟩, ⟨169, true, (105641/500000)⟩, ⟨679, true, (56697/500000)⟩, ⟨469, true, (399251/1000000)⟩, ⟨146, true, (203543/1000000)⟩, ⟨357, true, (27929/200000)⟩, ⟨368, true, (61037/500000)⟩, ⟨345, false, (147551/500000)⟩, ⟨135, false, (870221/1000000)⟩, ⟨349, true, (414253/1000000)⟩, ⟨258, true, (81613/200000)⟩, ⟨239, true, (352881/1000000)⟩, ⟨379, true, (27807/200000)⟩, ⟨568, true, (41801/200000)⟩, ⟨168, true, (58267/500000)⟩, ⟨346, true, (75887/500000)⟩, ⟨268, true, (5303/50000)⟩, ⟨69, true, (8331/40000)⟩, ⟨15, true, (6863/62500)⟩, ⟨345, true, (129779/1000000)⟩, ⟨248, true, (158019/1000000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨129, false, (259094770569/500000000000)⟩, ⟨125, false, (94098434347/125000000000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 38, 39, 40, 44, 46, 47, 50, 51, 52, 55, 57, 59, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 58, [75, 38, 13], ⟨278, true, (341559/1000000)⟩⟩, ⟨.polynomial 87, [38, 74, 27], ⟨134, true, (448317/1000000)⟩⟩, ⟨.polynomial 59, [29, 36, 64], ⟨359, true, (2323/6250)⟩⟩, ⟨.polynomial 60, [76, 31, 39], ⟨138, true, (41451/125000)⟩⟩, ⟨.polynomial 61, [77, 76, 27], ⟨139, true, (198641/500000)⟩⟩, ⟨.polynomial 62, [72, 71, 27], ⟨149, true, (311303/1000000)⟩⟩, ⟨.polynomial 63, [24, 72, 67], ⟨489, true, (10527/31250)⟩⟩, ⟨.polynomial 64, [72, 70, 28], ⟨156, true, (35481/100000)⟩⟩]
def state89 : List Endpoint := [⟨156, true, (35481/100000)⟩, ⟨489, true, (10527/31250)⟩, ⟨149, true, (311303/1000000)⟩, ⟨139, true, (198641/500000)⟩, ⟨138, true, (41451/125000)⟩, ⟨359, true, (2323/6250)⟩, ⟨134, true, (448317/1000000)⟩, ⟨278, true, (341559/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 88, [71, 70, 32], ⟨569, true, (149697/500000)⟩⟩, ⟨.polynomial 1, [94, 49, 93, 17, 68], ⟨13, true, (109811/1000000)⟩⟩, ⟨.polynomial 4, [89, 17, 43, 52, 61], ⟨234, true, (69659/500000)⟩⟩, ⟨.polynomial 89, [19, 84, 1, 26, 41], ⟨36, true, (46827/500000)⟩⟩, ⟨.polynomial 65, [53, 8, 86, 18, 56], ⟨358, true, (30123/200000)⟩⟩, ⟨.polynomial 103, [87, 8, 44, 9, 57], ⟨389, true, (24177/100000)⟩⟩, ⟨.polynomial 110, [20, 25, 41, 87, 57], ⟨356, true, (145217/1000000)⟩⟩, ⟨.polynomial 66, [4, 84, 17, 89, 44], ⟨248, true, (79071/500000)⟩⟩]
def state90 : List Endpoint := [⟨248, true, (79071/500000)⟩, ⟨356, true, (145217/1000000)⟩, ⟨389, true, (24177/100000)⟩, ⟨358, true, (30123/200000)⟩, ⟨36, true, (46827/500000)⟩, ⟨234, true, (69659/500000)⟩, ⟨13, true, (109811/1000000)⟩, ⟨569, true, (149697/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 67, [16, 9, 0, 82, 70], ⟨478, true, (151181/1000000)⟩⟩, ⟨.polynomial 69, [23, 86, 4, 88, 62], ⟨345, true, (12979/100000)⟩⟩, ⟨.polynomial 12, [102, 12, 100, 19, 70], ⟨14, true, (133023/1000000)⟩⟩, ⟨.polynomial 13, [9, 83, 101, 25, 66], ⟨15, true, (109811/1000000)⟩⟩, ⟨.polynomial 98, [98, 12, 97, 46, 37], ⟨126, true, (2089/15625)⟩⟩, ⟨.polynomial 90, [99, 12, 98, 46, 38], ⟨269, true, (20911/125000)⟩⟩, ⟨.polynomial 97, [25, 88, 22, 56, 72], ⟨279, true, (10937/62500)⟩⟩, ⟨.polynomial 19, [7, 62, 16, 37, 30, 104, 74], ⟨46, true, (163743/1000000)⟩⟩]
def state91 : List Endpoint := [⟨46, true, (163743/1000000)⟩, ⟨279, true, (10937/62500)⟩, ⟨269, true, (20911/125000)⟩, ⟨126, true, (2089/15625)⟩, ⟨15, true, (109811/1000000)⟩, ⟨14, true, (133023/1000000)⟩, ⟨345, true, (12979/100000)⟩, ⟨478, true, (151181/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 70, [88, 12, 19, 28, 21, 44, 54], ⟨69, true, (41747/200000)⟩⟩, ⟨.polynomial 91, [6, 101, 92, 30, 37, 27, 78], ⟨47, true, (118753/1000000)⟩⟩, ⟨.polynomial 72, [95, 106, 13, 104, 100, 103, 55], ⟨268, true, (53041/500000)⟩⟩, ⟨.polynomial 73, [11, 99, 20, 107, 34, 55, 78], ⟨346, true, (151881/1000000)⟩⟩, ⟨.polynomial 74, [104, 21, 27, 96, 60, 94, 82], ⟨578, true, (57649/500000)⟩⟩, ⟨.polynomial 107, [103, 51, 22, 38, 15, 96, 78], ⟨178, true, (51081/250000)⟩⟩, ⟨.polynomial 27, [36, 111, 10, 58, 20, 65, 87], ⟨168, true, (29143/250000)⟩⟩, ⟨.polynomial 77, [39, 53, 11, 65, 21, 93, 61], ⟨79, true, (130781/1000000)⟩⟩]
def state92 : List Endpoint := [⟨79, true, (130781/1000000)⟩, ⟨168, true, (29143/250000)⟩, ⟨178, true, (51081/250000)⟩, ⟨578, true, (57649/500000)⟩, ⟨346, true, (151881/1000000)⟩, ⟨268, true, (53041/500000)⟩, ⟨47, true, (118753/1000000)⟩, ⟨69, true, (41747/200000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨79, true, (130781/1000000)⟩, ⟨168, true, (29143/250000)⟩, ⟨178, true, (51081/250000)⟩, ⟨578, true, (57649/500000)⟩, ⟨346, true, (151881/1000000)⟩, ⟨268, true, (53041/500000)⟩, ⟨47, true, (118753/1000000)⟩, ⟨69, true, (41747/200000)⟩, ⟨46, true, (163743/1000000)⟩, ⟨279, true, (10937/62500)⟩, ⟨269, true, (20911/125000)⟩, ⟨126, true, (2089/15625)⟩, ⟨15, true, (109811/1000000)⟩, ⟨14, true, (133023/1000000)⟩, ⟨345, true, (12979/100000)⟩, ⟨478, true, (151181/1000000)⟩, ⟨248, true, (79071/500000)⟩, ⟨356, true, (145217/1000000)⟩, ⟨358, true, (30123/200000)⟩, ⟨36, true, (46827/500000)⟩, ⟨156, true, (35481/100000)⟩, ⟨139, true, (198641/500000)⟩, ⟨138, true, (41451/125000)⟩, ⟨134, true, (448317/1000000)⟩, ⟨247, true, (69929/200000)⟩, ⟨245, true, (36249/100000)⟩, ⟨56, true, (340953/1000000)⟩, ⟨135, true, (704923/1000000)⟩, ⟨249, true, (178311/250000)⟩, ⟨35, true, (704923/1000000)⟩, ⟨137, true, (393427/1000000)⟩, ⟨37, true, (377219/1000000)⟩, ⟨367, true, (105073/1000000)⟩, ⟨17, true, (50901/500000)⟩, ⟨26, true, (131301/1000000)⟩, ⟨27, true, (15339/62500)⟩, ⟨379, false, (366789/1000000)⟩, ⟨179, true, (125303/1000000)⟩, ⟨146, true, (203543/1000000)⟩, ⟨368, true, (61037/500000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨38, false, (109290863603/200000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨28, false, (56878160031/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 27, 28, 30, 32, 34, 36, 38, 39, 40, 41, 42, 43, 44, 46, 48, 51, 54, 58, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 112, [23, 56, 22, 61, 68, 37, 36], ⟨148, true, (114761/500000)⟩⟩, ⟨.polynomial 29, [28, 57, 23, 58, 19, 38, 43], ⟨379, true, (34767/250000)⟩⟩, ⟨.polynomial 78, [36, 77, 7], ⟨28, true, (330383/1000000)⟩⟩, ⟨.polynomial 93, [22, 78, 42], ⟨38, true, (38591/125000)⟩⟩, ⟨.polynomial 31, [10, 81, 68], ⟨45, true, (304753/1000000)⟩⟩, ⟨.polynomial 81, [11, 5, 66], ⟨49, true, (171267/500000)⟩⟩, ⟨.polynomial 33, [80, 77, 23], ⟨235, true, (331217/1000000)⟩⟩, ⟨.polynomial 94, [81, 17, 73], ⟨239, true, (44161/125000)⟩⟩]
def state93 : List Endpoint := [⟨239, true, (44161/125000)⟩, ⟨235, true, (331217/1000000)⟩, ⟨49, true, (171267/500000)⟩, ⟨45, true, (304753/1000000)⟩, ⟨38, true, (38591/125000)⟩, ⟨28, true, (330383/1000000)⟩, ⟨379, true, (34767/250000)⟩, ⟨148, true, (114761/500000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 99, [80, 19, 46], ⟨124, true, (430239/1000000)⟩⟩, ⟨.polynomial 95, [13, 76, 47], ⟨134, true, (56053/125000)⟩⟩, ⟨.polynomial 40, [25, 71, 66], ⟨489, true, (337181/1000000)⟩⟩, ⟨.polynomial 43, [1], ⟨145, false, (68947/125000)⟩⟩, ⟨.polynomial 44, [26], ⟨135, false, (87021/100000)⟩⟩, ⟨.polynomial 44, [40], ⟨345, false, (295077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [69, 86, 22, 48, 10, 87, 82], ⟨368, true, (30519/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [69, 85, 92, 50, 44, 8], ⟨357, true, (139653/1000000)⟩⟩]
def state94 : List Endpoint := [⟨357, true, (139653/1000000)⟩, ⟨368, true, (30519/250000)⟩, ⟨345, false, (295077/1000000)⟩, ⟨135, false, (87021/100000)⟩, ⟨145, false, (68947/125000)⟩, ⟨489, true, (337181/1000000)⟩, ⟨134, true, (56053/125000)⟩, ⟨124, true, (430239/1000000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [69, 21, 91, 50, 11, 41, 79], ⟨456, true, (176557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [70, 22, 92, 51, 30, 8, 16], ⟨146, true, (25487/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 23, 93, 52, 24, 42, 33], ⟨467, true, (163991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,9, false⟩, [72, 24, 94, 53, 13, 47, 8], ⟨469, true, (99917/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 7,9, false⟩, [73, 25, 95, 54, 20, 29, 76], ⟨679, true, (28363/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 38, 47, 40, 97, 42, 80], ⟨169, true, (211667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 6, 99, 53, 98, 43, 81], ⟨179, true, (15671/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 8, 98, 42, 56, 53, 25], ⟨167, true, (169003/1000000)⟩⟩]
def state95 : List Endpoint := [⟨167, true, (169003/1000000)⟩, ⟨179, true, (15671/125000)⟩, ⟨169, true, (211667/1000000)⟩, ⟨679, true, (28363/250000)⟩, ⟨469, true, (99917/250000)⟩, ⟨467, true, (163991/1000000)⟩, ⟨146, true, (25487/125000)⟩, ⟨456, true, (176557/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨167, true, (169003/1000000)⟩, ⟨179, true, (15671/125000)⟩, ⟨169, true, (211667/1000000)⟩, ⟨679, true, (28363/250000)⟩, ⟨469, true, (99917/250000)⟩, ⟨467, true, (163991/1000000)⟩, ⟨146, true, (25487/125000)⟩, ⟨456, true, (176557/1000000)⟩, ⟨357, true, (139653/1000000)⟩, ⟨368, true, (30519/250000)⟩, ⟨345, false, (295077/1000000)⟩, ⟨135, false, (87021/100000)⟩, ⟨145, false, (68947/125000)⟩, ⟨489, true, (337181/1000000)⟩, ⟨239, true, (44161/125000)⟩, ⟨28, true, (330383/1000000)⟩, ⟨379, true, (34767/250000)⟩, ⟨168, true, (29143/250000)⟩, ⟨178, true, (51081/250000)⟩, ⟨578, true, (57649/500000)⟩, ⟨346, true, (151881/1000000)⟩, ⟨69, true, (41747/200000)⟩, ⟨279, true, (10937/62500)⟩, ⟨15, true, (109811/1000000)⟩, ⟨14, true, (133023/1000000)⟩, ⟨345, true, (12979/100000)⟩, ⟨248, true, (79071/500000)⟩, ⟨356, true, (145217/1000000)⟩, ⟨156, true, (35481/100000)⟩, ⟨247, true, (69929/200000)⟩, ⟨56, true, (340953/1000000)⟩, ⟨135, true, (704923/1000000)⟩, ⟨367, true, (105073/1000000)⟩, ⟨17, true, (50901/500000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (72039100561/125000000000)⟩, ⟨349, false, (407853882149/500000000000)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨249, false, (438183/500000)⟩, ⟨247, false, (288047921639/500000000000)⟩, ⟨35, false, (437127/500000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 21, 22, 25, 26, 27, 28, 31, 33, 36, 37, 38, 40, 41, 44, 48, 50, 51, 56, 57, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [44, 5, 60, 63, 69, 24, 33], ⟨16, true, (100881/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,9, false⟩, [44, 54, 23, 30, 15, 41], ⟨379, false, (36621/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [45, 55, 24, 31, 28, 15], ⟨478, true, (151307/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [14, 31, 61, 30, 13, 15], ⟨456, false, (388047/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [38, 4, 36, 62, 35, 12], ⟨356, true, (72609/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [44, 22, 14, 63, 75, 74, 20], ⟨26, true, (65653/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [43, 54, 59, 3, 26, 15, 63], ⟨367, true, (1642/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [43, 25, 26, 59, 37, 6, 73], ⟨67, true, (77609/500000)⟩⟩]
def state96 : List Endpoint := [⟨67, true, (77609/500000)⟩, ⟨367, true, (1642/15625)⟩, ⟨26, true, (65653/500000)⟩, ⟨356, true, (72609/500000)⟩, ⟨456, false, (388047/1000000)⟩, ⟨478, true, (151307/1000000)⟩, ⟨379, false, (36621/100000)⟩, ⟨16, true, (100881/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 47, [1, 58], ⟨35, true, (352469/500000)⟩⟩, ⟨.polynomial 48, [69, 12], ⟨249, true, (356651/500000)⟩⟩, ⟨.polynomial 49, [3, 60], ⟨135, true, (352469/500000)⟩⟩, ⟨.polynomial 52, [79, 3, 61], ⟨56, true, (170609/500000)⟩⟩, ⟨.polynomial 96, [77, 72, 5], ⟨237, true, (18193/62500)⟩⟩, ⟨.polynomial 54, [76, 75, 20], ⟨245, true, (362557/1000000)⟩⟩, ⟨.polynomial 55, [77, 74, 19], ⟨247, true, (349991/1000000)⟩⟩, ⟨.polynomial 87, [35, 73, 21], ⟨134, true, (448777/1000000)⟩⟩]
def state97 : List Endpoint := [⟨134, true, (448777/1000000)⟩, ⟨247, true, (349991/1000000)⟩, ⟨245, true, (362557/1000000)⟩, ⟨237, true, (18193/62500)⟩, ⟨56, true, (170609/500000)⟩, ⟨135, true, (352469/500000)⟩, ⟨249, true, (356651/500000)⟩, ⟨35, true, (352469/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 60, [74, 25, 33], ⟨138, true, (5182/15625)⟩⟩, ⟨.polynomial 61, [75, 74, 19], ⟨139, true, (397667/1000000)⟩⟩, ⟨.polynomial 63, [15, 71, 66], ⟨489, true, (337307/1000000)⟩⟩, ⟨.polynomial 64, [71, 69, 19], ⟨156, true, (355003/1000000)⟩⟩, ⟨.polynomial 88, [70, 69, 23], ⟨569, true, (74863/250000)⟩⟩, ⟨.polynomial 1, [91, 44, 90, 12, 67], ⟨13, true, (109813/1000000)⟩⟩, ⟨.polynomial 4, [86, 12, 36, 48, 64], ⟨234, true, (139447/1000000)⟩⟩, ⟨.polynomial 89, [14, 81, 1, 18, 34], ⟨36, true, (46831/500000)⟩⟩]
def state98 : List Endpoint := [⟨36, true, (46831/500000)⟩, ⟨234, true, (139447/1000000)⟩, ⟨13, true, (109813/1000000)⟩, ⟨569, true, (74863/250000)⟩, ⟨156, true, (355003/1000000)⟩, ⟨489, true, (337307/1000000)⟩, ⟨139, true, (397667/1000000)⟩, ⟨138, true, (5182/15625)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨36, true, (46831/500000)⟩, ⟨234, true, (139447/1000000)⟩, ⟨13, true, (109813/1000000)⟩, ⟨569, true, (74863/250000)⟩, ⟨156, true, (355003/1000000)⟩, ⟨489, true, (337307/1000000)⟩, ⟨139, true, (397667/1000000)⟩, ⟨138, true, (5182/15625)⟩, ⟨134, true, (448777/1000000)⟩, ⟨247, true, (349991/1000000)⟩, ⟨245, true, (362557/1000000)⟩, ⟨237, true, (18193/62500)⟩, ⟨56, true, (170609/500000)⟩, ⟨135, true, (352469/500000)⟩, ⟨249, true, (356651/500000)⟩, ⟨35, true, (352469/500000)⟩, ⟨367, true, (1642/15625)⟩, ⟨26, true, (65653/500000)⟩, ⟨456, false, (388047/1000000)⟩, ⟨379, false, (36621/100000)⟩, ⟨179, true, (15671/125000)⟩, ⟨469, true, (99917/250000)⟩, ⟨357, true, (139653/1000000)⟩, ⟨368, true, (30519/250000)⟩, ⟨345, false, (295077/1000000)⟩, ⟨379, true, (34767/250000)⟩, ⟨69, true, (41747/200000)⟩, ⟨345, true, (12979/100000)⟩, ⟨137, false, (149871/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (82887169539/100000000000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨139, false, (69/100)⟩, ⟨347, false, (216245605509/500000000000)⟩, ⟨289, false, (438183/500000)⟩, ⟨249, false, (438183/500000)⟩, ⟨35, false, (437127/500000)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 25, 28, 32, 33, 34, 40, 45, 49, 58, 59, 60, 61, 62, 65, 66, 67, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 65, [27, 7, 48, 13, 29], ⟨358, true, (150629/1000000)⟩⟩, ⟨.polynomial 110, [14, 17, 23, 48, 29], ⟨356, true, (72619/500000)⟩⟩, ⟨.polynomial 66, [3, 46, 12, 50, 26], ⟨248, true, (158217/1000000)⟩⟩, ⟨.polynomial 67, [12, 8, 0, 45, 38], ⟨478, true, (151499/1000000)⟩⟩, ⟨.polynomial 69, [17, 48, 3, 49, 34], ⟨345, true, (32449/250000)⟩⟩, ⟨.polynomial 13, [7, 46, 61, 18, 37], ⟨15, true, (54907/500000)⟩⟩, ⟨.polynomial 90, [58, 9, 57, 27, 24], ⟨269, true, (2618/15625)⟩⟩, ⟨.polynomial 97, [18, 49, 16, 32, 40], ⟨279, true, (175133/1000000)⟩⟩]
def state99 : List Endpoint := [⟨279, true, (175133/1000000)⟩, ⟨269, true, (2618/15625)⟩, ⟨15, true, (54907/500000)⟩, ⟨345, true, (32449/250000)⟩, ⟨478, true, (151499/1000000)⟩, ⟨248, true, (158217/1000000)⟩, ⟨356, true, (72619/500000)⟩, ⟨358, true, (150629/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 19, [5, 34, 13, 25, 22, 63, 42], ⟨46, true, (81959/500000)⟩⟩, ⟨.polynomial 72, [53, 63, 8, 61, 57, 60, 33], ⟨268, true, (6631/62500)⟩⟩, ⟨.polynomial 73, [7, 56, 15, 64, 24, 33, 44], ⟨346, true, (75973/500000)⟩⟩, ⟨.polynomial 112, [19, 49, 18, 53, 59, 31, 30], ⟨148, true, (57507/250000)⟩⟩, ⟨.polynomial 78, [29, 67, 2], ⟨28, true, (165201/500000)⟩⟩, ⟨.polynomial 93, [13, 68, 36], ⟨38, true, (154369/500000)⟩⟩, ⟨.polynomial 94, [68, 7, 60], ⟨239, true, (22097/62500)⟩⟩, ⟨.polynomial 40, [11, 57, 53], ⟨489, true, (337499/1000000)⟩⟩]
def state100 : List Endpoint := [⟨489, true, (337499/1000000)⟩, ⟨239, true, (22097/62500)⟩, ⟨38, true, (154369/500000)⟩, ⟨28, true, (165201/500000)⟩, ⟨148, true, (57507/250000)⟩, ⟨346, true, (75973/500000)⟩, ⟨268, true, (6631/62500)⟩, ⟨46, true, (81959/500000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 42, [10], ⟨13, true, (54907/500000)⟩⟩, ⟨.polynomial 44, [12], ⟨135, false, (217551/250000)⟩⟩, ⟨.polynomial 44, [31], ⟨345, false, (147531/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [56, 71, 10, 36, 5, 72, 67], ⟨368, true, (122077/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 18, 32, 20, 76, 26, 61], ⟨169, true, (21191/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,8, true⟩, [56, 63, 13, 30, 18, 5], ⟨478, true, (6063/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [4, 26, 69, 20, 37, 5], ⟨36, true, (18733/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [55, 2, 69, 70, 71, 11, 7], ⟨468, true, (144423/1000000)⟩⟩]
def state101 : List Endpoint := [⟨468, true, (144423/1000000)⟩, ⟨36, true, (18733/200000)⟩, ⟨478, true, (6063/40000)⟩, ⟨169, true, (21191/100000)⟩, ⟨368, true, (122077/1000000)⟩, ⟨345, false, (147531/500000)⟩, ⟨135, false, (217551/250000)⟩, ⟨13, true, (54907/500000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨468, true, (144423/1000000)⟩, ⟨36, true, (18733/200000)⟩, ⟨478, true, (6063/40000)⟩, ⟨368, true, (122077/1000000)⟩, ⟨345, false, (147531/500000)⟩, ⟨489, true, (337499/1000000)⟩, ⟨239, true, (22097/62500)⟩, ⟨38, true, (154369/500000)⟩, ⟨28, true, (165201/500000)⟩, ⟨346, true, (75973/500000)⟩, ⟨269, true, (2618/15625)⟩, ⟨247, true, (349991/1000000)⟩, ⟨237, true, (18193/62500)⟩, ⟨249, true, (356651/500000)⟩, ⟨35, true, (352469/500000)⟩, ⟨489, false, (169166070087/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 1, 2, 4, 5, 8, 9, 10, 11, 13, 17, 33, 35, 38, 39, 55, 62, 63, 64, 66, 67, 70, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [15, 16, 19, 2, 9, 3, 21], ⟨367, true, (105097/1000000)⟩⟩]
def state102 : List Endpoint := [⟨367, true, (105097/1000000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-154369/500000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-22097/62500),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-356651/500000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-337499/1000000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-18193/62500),[])]
def factor9 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-105097/1000000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-2618/15625),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-349991/1000000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5]),(-1,[3])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,3,8) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[0, 1]), (1,[2, 11]), (1,[0, 10]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (4,5,9,8) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-165201/500000),[])]
def factor29 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-352469/500000),[])]
def factor30 : Polynomial := [((-352469/500000),[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])]
def factor31 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-122077/1000000),[])]
def factor32 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-144423/1000000),[])]
def factor33 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-6063/40000),[])]
def factor34 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor38 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-18733/200000),[])]
namespace CoordinateRelation41
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
end CoordinateRelation41
def factor41 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), (-2,[6, 9]), (1,[1, 9]), (2,[7, 8]), (-1,[1, 7]), (-1,[8, 13]), (1,[6, 13]), (1,[9, 12]), (-1,[7, 12]), ((-10137/20000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state102, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (154369/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((154369/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (22097/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((22097/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (356651/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((356651/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (337499/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((337499/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (18193/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((18193/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (105097/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((105097/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (2618/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((2618/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (349991/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((349991/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨28, true, (165201/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((165201/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (352469/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((352469/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨345, false, (147531/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,5)) ≤ (((147531/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (122077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((122077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (144423/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((144423/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (6063/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((6063/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (18733/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((18733/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation41.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [CoordinateRelation41.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((18221/62500),(156277/500000)), ((130943/500000),(161263/500000)), ((365699/500000),(97419/125000)), ((630261/1000000),(650291/1000000)), ((365699/500000),(97419/125000)), ((630261/1000000),(650291/1000000)), ((424821/1000000),(236927/500000)), ((221799/1000000),(253609/1000000)), ((541529/1000000),(58839/100000)), ((14259/20000),(763081/1000000)), ((22707/25000),(946339/1000000)), ((228807/1000000),(246407/1000000)), ((259229/1000000),(137681/500000)), ((944321/1000000),1)]

def box0 : Box := [((30973/250000),(233313/500000)), ((5521/31250),(260351/500000)), ((606021/1000000),(437127/500000)), ((212237/500000),(437127/500000)), ((606021/1000000),(437127/500000)), ((212237/500000),(650291/1000000)), ((289937/1000000),(727943/1000000)), ((30973/250000),(93617/200000)), ((7818/15625),(725639/1000000)), ((574187/1000000),(167967/200000)), ((773077/1000000),1), ((100717/500000),(528219/1000000)), ((5521/31250),(217939/500000)), ((860701/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(473793/1000000)⟩, ⟨0,1,true,(5521/31250)⟩, ⟨1,11,true,(100717/500000)⟩, ⟨2,0,false,(233313/500000)⟩, ⟨2,12,true,(5521/31250)⟩, ⟨3,1,false,(260351/500000)⟩, ⟨4,12,false,(217939/500000)⟩, ⟨4,13,true,(860701/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((30973/250000),(233313/500000)), ((5521/31250),(20607/40000)), ((606021/1000000),(53861/62500)), ((489253/1000000),(437127/500000)), ((606021/1000000),(437127/500000)), ((212237/500000),(650291/1000000)), ((13589/40000),(727943/1000000)), ((27149/200000),(93617/200000)), ((7818/15625),(725639/1000000)), ((574187/1000000),(167967/200000)), ((200793/250000),1), ((100717/500000),(98879/200000)), ((5521/31250),(217939/500000)), ((860701/1000000),1)]
def cutGroup1 : List Cut := [⟨5,2,false,(53861/62500)⟩, ⟨5,3,true,(437487/1000000)⟩, ⟨5,10,true,(200793/250000)⟩, ⟨6,3,true,(489253/1000000)⟩, ⟨6,11,false,(98879/200000)⟩, ⟨7,7,true,(27149/200000)⟩, ⟨8,1,false,(20607/40000)⟩, ⟨9,6,true,(13589/40000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((30973/250000),(233313/500000)), ((5521/31250),(20607/40000)), ((606021/1000000),(53861/62500)), ((489253/1000000),(437127/500000)), ((152127/250000),(437127/500000)), ((212237/500000),(650291/1000000)), ((10757/31250),(710963/1000000)), ((27149/200000),(393471/1000000)), ((7818/15625),(722943/1000000)), ((154359/250000),(837609/1000000)), ((200793/250000),1), ((100717/500000),(98879/200000)), ((5521/31250),(217939/500000)), ((860701/1000000),1)]
def cutGroup2 : List Cut := [⟨10,6,false,(89329/125000)⟩, ⟨11,6,true,(10757/31250)⟩, ⟨12,7,false,(393471/1000000)⟩, ⟨13,6,false,(710963/1000000)⟩, ⟨14,9,false,(837609/1000000)⟩, ⟨15,9,true,(154359/250000)⟩, ⟨16,4,true,(152127/250000)⟩, ⟨16,8,false,(722943/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((27149/200000),(233313/500000)), ((5521/31250),(20607/40000)), ((152127/250000),(99101/125000)), ((489253/1000000),(650291/1000000)), ((152127/250000),(99101/125000)), ((489253/1000000),(650291/1000000)), ((10757/31250),(710963/1000000)), ((27149/200000),(393471/1000000)), ((7818/15625),(722943/1000000)), ((154359/250000),(837609/1000000)), ((200793/250000),1), ((100717/500000),(412739/1000000)), ((5521/31250),(217939/500000)), ((860701/1000000),1)]
def cutGroup3 : List Cut := [⟨17,3,false,(650291/1000000)⟩, ⟨17,5,true,(489253/1000000)⟩, ⟨18,2,true,(152127/250000)⟩, ⟨18,4,false,(53861/62500)⟩, ⟨19,0,true,(27149/200000)⟩, ⟨20,2,false,(99101/125000)⟩, ⟨20,11,false,(412739/1000000)⟩, ⟨21,4,false,(99101/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((134403/500000),(436929/1000000)), ((180741/1000000),(427949/1000000)), ((152127/250000),(99101/125000)), ((489253/1000000),(650291/1000000)), ((152127/250000),(99101/125000)), ((489253/1000000),(650291/1000000)), ((10757/31250),(710963/1000000)), ((27149/200000),(393471/1000000)), ((7818/15625),(722943/1000000)), ((154359/250000),(837609/1000000)), ((200793/250000),1), ((100717/500000),(412739/1000000)), ((180741/1000000),(108753/250000)), ((860701/1000000),1)]
def cutGroup4 : List Cut := [⟨22,0,false,(436929/1000000)⟩, ⟨22,12,true,(180741/1000000)⟩, ⟨23,1,true,(180741/1000000)⟩, ⟨24,1,false,(427949/1000000)⟩, ⟨25,0,true,(148643/1000000)⟩, ⟨26,12,false,(108753/250000)⟩, ⟨27,0,true,(18993/125000)⟩, ⟨28,0,true,(134403/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((134403/500000),(27061/62500)), ((30473/125000),(183249/500000)), ((637841/1000000),(99101/125000)), ((489253/1000000),(650291/1000000)), ((152127/250000),(99101/125000)), ((489253/1000000),(650291/1000000)), ((10757/31250),(710963/1000000)), ((27149/200000),(393471/1000000)), ((7818/15625),(722943/1000000)), ((154359/250000),(837609/1000000)), ((200793/250000),1), ((228807/1000000),(412739/1000000)), ((30473/125000),(165749/500000)), ((943251/1000000),1)]
def cutGroup5 : List Cut := [⟨0,0,false,(27061/62500)⟩, ⟨0,1,true,(30473/125000)⟩, ⟨1,11,true,(228807/1000000)⟩, ⟨29,2,true,(637841/1000000)⟩, ⟨2,12,true,(30473/125000)⟩, ⟨4,1,false,(183249/500000)⟩, ⟨4,12,false,(165749/500000)⟩, ⟨4,13,true,(943251/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((134403/500000),(27061/62500)), ((30473/125000),(183249/500000)), ((637841/1000000),(97419/125000)), ((630261/1000000),(650291/1000000)), ((313627/500000),(99101/125000)), ((489253/1000000),(650291/1000000)), ((10757/31250),(710963/1000000)), ((27149/200000),(393471/1000000)), ((7818/15625),(722943/1000000)), ((154359/250000),(837609/1000000)), ((22707/25000),(946339/1000000)), ((228807/1000000),(246407/1000000)), ((30473/125000),(137681/500000)), ((943251/1000000),1)]
def cutGroup6 : List Cut := [⟨5,2,false,(97419/125000)⟩, ⟨5,10,true,(22707/25000)⟩, ⟨5,11,false,(196749/500000)⟩, ⟨30,4,true,(313627/500000)⟩, ⟨6,3,true,(630261/1000000)⟩, ⟨6,10,false,(946339/1000000)⟩, ⟨6,11,false,(246407/1000000)⟩, ⟨6,12,false,(137681/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((134403/500000),(27061/62500)), ((30473/125000),(183249/500000)), ((637841/1000000),(97419/125000)), ((630261/1000000),(650291/1000000)), ((313627/500000),(99101/125000)), ((489253/1000000),(650291/1000000)), ((51417/125000),(12493/20000)), ((173647/1000000),(393471/1000000)), ((7818/15625),(161449/250000)), ((154359/250000),(830609/1000000)), ((22707/25000),(946339/1000000)), ((228807/1000000),(246407/1000000)), ((30473/125000),(137681/500000)), ((943251/1000000),1)]
def cutGroup7 : List Cut := [⟨7,7,true,(173647/1000000)⟩, ⟨31,6,false,(635033/1000000)⟩, ⟨32,6,false,(12493/20000)⟩, ⟨33,8,false,(681141/1000000)⟩, ⟨34,9,false,(830609/1000000)⟩, ⟨9,6,true,(102347/250000)⟩, ⟨35,8,false,(161449/250000)⟩, ⟨11,6,true,(51417/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((18221/62500),(27061/62500)), ((130943/500000),(161263/500000)), ((637841/1000000),(97419/125000)), ((630261/1000000),(650291/1000000)), ((313627/500000),(99101/125000)), ((489253/1000000),(650291/1000000)), ((424821/1000000),(236927/500000)), ((191411/1000000),(253609/1000000)), ((7818/15625),(161449/250000)), ((326403/500000),(830609/1000000)), ((22707/25000),(946339/1000000)), ((228807/1000000),(246407/1000000)), ((30473/125000),(137681/500000)), ((943251/1000000),1)]
def cutGroup8 : List Cut := [⟨36,9,true,(326403/500000)⟩, ⟨12,0,true,(18221/62500)⟩, ⟨12,7,false,(253609/1000000)⟩, ⟨37,1,true,(130943/500000)⟩, ⟨37,6,false,(236927/500000)⟩, ⟨37,7,true,(191411/1000000)⟩, ⟨38,1,false,(161263/500000)⟩, ⟨38,6,true,(424821/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((18221/62500),(20763/50000)), ((130943/500000),(161263/500000)), ((637841/1000000),(97419/125000)), ((630261/1000000),(650291/1000000)), ((365699/500000),(99101/125000)), ((489253/1000000),(650291/1000000)), ((424821/1000000),(236927/500000)), ((221799/1000000),(253609/1000000)), ((541529/1000000),(58839/100000)), ((14259/20000),(763081/1000000)), ((22707/25000),(946339/1000000)), ((228807/1000000),(246407/1000000)), ((30473/125000),(137681/500000)), ((943251/1000000),1)]
def cutGroup9 : List Cut := [⟨14,9,false,(763081/1000000)⟩, ⟨39,8,true,(541529/1000000)⟩, ⟨15,8,false,(300119/500000)⟩, ⟨15,9,true,(14259/20000)⟩, ⟨40,0,false,(20763/50000)⟩, ⟨40,7,true,(221799/1000000)⟩, ⟨16,4,true,(365699/500000)⟩, ⟨16,8,false,(58839/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨17,5,true,(630261/1000000)⟩, ⟨18,2,true,(365699/500000)⟩, ⟨18,4,false,(97419/125000)⟩, ⟨22,0,false,(156277/500000)⟩, ⟨22,12,true,(259229/1000000)⟩, ⟨41,13,true,(944321/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state102, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state102, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor25.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor25 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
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
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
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
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  have hstate100 := replayWithCorners_sound hs hx hr hstate99 checked100
  have hstate101 := replayWithCorners_sound hs hx hr hstate100 checked101
  have hkept102 := retain_endpoints hstate101 retainChecked102
  have hstate102 := replayWithCorners_sound hs hx hr hkept102 checked102
  exact coordinate_false p hbox hs hstate102


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(7818/15625),false⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨5,(650291/1000000),true⟩)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRpmmmppmmmmh.bounds_hold p hc hcut0 hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmmhl
