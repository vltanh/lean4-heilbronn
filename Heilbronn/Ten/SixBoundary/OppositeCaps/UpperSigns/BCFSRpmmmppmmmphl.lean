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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmmppmmmph

/-! The scalar contradiction of the BC/FS route Rpmmmppmmmphl. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmphl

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

def splitBox : Box := [((62041/500000),(573939/1000000)), ((123691/1000000),(54183/100000)), ((149369/250000),(436557/500000)), ((424507/1000000),(43349/50000)), ((149369/250000),(436557/500000)), ((424507/1000000),(325103/500000)), ((57793/200000),(147231/200000)), ((62041/500000),(482171/1000000)), ((198269/400000),(181961/250000)), ((567691/1000000),(42089/50000)), ((817691/1000000),1), ((3351/25000),(31657/55000)), ((123691/1000000),(67701/125000)), ((395979/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-558061125411/2000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((237769693/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((20470217231/2750000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((28831605887/500000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((26315835421/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-456254036203/2000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-231190359/5000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-46418626919/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((1211350721/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((3902552799/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((100156859523/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (1,7,8) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb18 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb11
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((135036790201/200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    have hp : InTriangle (W 6) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (9,3,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨358, false, (100631/250000)⟩, ⟨135, false, (436557/500000)⟩, ⟨345, false, (100631/250000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨125, false, (94654105563/125000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨247, false, (1159501278799/2000000000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨235, false, (749423/1000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨49, false, (33550325253/40000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨345, true, (63443/500000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (48979038489/500000000000)⟩, ⟨127, true, (456254036203/2000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (161009726543/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (414551902119/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((414551902119/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (575493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((575493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (575493/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((575493/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (7427486349/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((7427486349/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (218588092991/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((218588092991/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (75702480293/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((75702480293/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (100631/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((100631/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (436557/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((436557/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (100631/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((100631/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (876309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((876309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (270867879723/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((270867879723/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (3525366131797/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((3525366131797/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (94654105563/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((94654105563/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876309/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876309/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (1159501278799/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((1159501278799/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (135036790201/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((135036790201/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (749423/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((749423/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (437343142511/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((437343142511/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (108746041749/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((108746041749/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (33550325253/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((33550325253/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (287686683777/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((287686683777/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (436557/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((436557/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (632312040993/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((632312040993/1100000000000))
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
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,1) true (424507/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-424507/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (63443/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-63443/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (48979038489/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-48979038489/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (456254036203/2000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-456254036203/2000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (424507/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-424507/1000000))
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
    floor_seed hs (0,5,8) false (161009726543/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-161009726543/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,0,1,7,8⟩
def clause : Clause := [[(-1,[12, 278]), (1,[27, 128]), (-1,[28, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,1,8,9⟩
def clause : Clause := [[(-1,[12, 289]), (-1,[28, 129]), (1,[29, 128])]]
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
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (1,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := earSupportTerms (8,2,0,1,9) false (7389361868203/5500000000000)
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (-1,[489, 257]), (-1,[289, 457]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (1,[347, 289]), (-1,[247, 389]), (-1,[237, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 6 2 1 8 9
def clause : Clause := [[(1,[128, 69]), (-1,[189, 26]), (-1,[289, 16]), (-1,[129, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C88

namespace C89
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by
      have h := p.upper_area.1
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have h := p.upper_area.2
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_gap_clause hs 8 2 0 1 9 false (66/125) (38/125) (38/125) (291633868203/5500000000000) (7389361868203/5500000000000) (by decide +kernel) (by norm_num)
      (square_floor hs (8,2,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,2,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,1) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,1) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by norm_num) (by
        intro _
        have hg0 := cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])
        change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (8,2,9)) at hg0
        rw [← signed_areaVars_index (8,2,9) false hs (by decide) (by decide +kernel)] at hg0
        have hg1 := cap_seed hs (2,1,8) false (3525366131797/5500000000000) (by decide) (by decide +kernel) (by
                have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 8 false
                        [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((3525366131797/5500000000000))
                        (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
                        (by decide +kernel) (by decide +kernel) hbox
                norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
                exact hh)
        change areaVars W (areaIndex (8,2,1)) ≤ (((3525366131797/5500000000000):ℚ):ℝ) at hg1
        rw [← signed_areaVars_index (8,2,1) false hs (by decide) (by decide +kernel)] at hg1
        norm_num at hg0 hg1 ⊢
        linarith only [hg0,hg1]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    signed_clause hs C88.terms (by simpa [C88.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [63, 61, 35], ⟨125, true, (414127/1000000)⟩⟩, ⟨.polynomial 1, [90, 83, 89, 86, 27], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [90, 59, 88, 63, 15], ⟨27, true, (69889/500000)⟩⟩, ⟨.polynomial 3, [91, 59, 89, 63, 16], ⟨29, true, (143331/1000000)⟩⟩, ⟨.polynomial 4, [56, 49, 55, 54, 10], ⟨356, true, (131143/1000000)⟩⟩, ⟨.polynomial 5, [71, 44, 70, 45, 22], ⟨489, true, (108401/1000000)⟩⟩, ⟨.polynomial 6, [60, 46, 59, 48, 16], ⟨148, true, (162539/1000000)⟩⟩, ⟨.polynomial 7, [92, 70, 87, 82, 33], ⟨357, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (131143/1000000)⟩, ⟨148, true, (162539/1000000)⟩, ⟨489, true, (108401/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨29, true, (143331/1000000)⟩, ⟨27, true, (69889/500000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨125, true, (414127/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [96, 45, 85, 77, 20], ⟨14, true, (120771/1000000)⟩⟩, ⟨.polynomial 9, [7, 43, 86, 61, 15], ⟨15, true, (21567/200000)⟩⟩, ⟨.polynomial 10, [93, 50, 89, 63, 18], ⟨48, true, (6943/50000)⟩⟩, ⟨.polynomial 11, [83, 5, 67, 64, 15], ⟨248, true, (27629/250000)⟩⟩, ⟨.polynomial 12, [8, 49, 89, 77, 33], ⟨129, true, (62313/500000)⟩⟩, ⟨.polynomial 13, [84, 41, 69, 57, 17], ⟨279, true, (33503/250000)⟩⟩, ⟨.polynomial 14, [76, 8, 70, 53, 29], ⟨589, true, (27041/250000)⟩⟩, ⟨.polynomial 15, [70, 91, 55, 99, 68, 96, 23], ⟨46, true, (115263/1000000)⟩⟩]
def state1 : List Endpoint := [⟨46, true, (115263/1000000)⟩, ⟨589, true, (27041/250000)⟩, ⟨279, true, (33503/250000)⟩, ⟨129, true, (62313/500000)⟩, ⟨248, true, (27629/250000)⟩, ⟨48, true, (6943/50000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (120771/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [86, 92, 80, 5, 84, 95, 41], ⟨456, true, (119703/1000000)⟩⟩, ⟨.polynomial 17, [46, 87, 2, 85, 49, 5, 32], ⟨568, true, (135493/1000000)⟩⟩, ⟨.polynomial 18, [68, 81, 65, 17, 67, 82, 36], ⟨167, true, (48777/500000)⟩⟩, ⟨.polynomial 19, [69, 81, 64, 18, 67, 83, 37], ⟨169, true, (30159/250000)⟩⟩, ⟨.polynomial 20, [11, 12, 58, 105, 98, 75, 29], ⟨47, true, (13197/125000)⟩⟩, ⟨.polynomial 21, [49, 75, 64, 59, 65, 14, 23], ⟨378, true, (139953/1000000)⟩⟩, ⟨.polynomial 22, [74, 98, 12, 68, 20, 4, 46], ⟨168, true, (25467/250000)⟩⟩, ⟨.polynomial 23, [20, 103, 86], ⟨25, true, (162889/500000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (162889/500000)⟩, ⟨168, true, (25467/250000)⟩, ⟨378, true, (139953/1000000)⟩, ⟨47, true, (13197/125000)⟩, ⟨169, true, (30159/250000)⟩, ⟨167, true, (48777/500000)⟩, ⟨568, true, (135493/1000000)⟩, ⟨456, true, (119703/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [3, 104, 65], ⟨45, true, (36447/125000)⟩⟩, ⟨.polynomial 25, [99, 89, 20], ⟨235, true, (317143/1000000)⟩⟩, ⟨.polynomial 26, [94, 90, 9], ⟨245, true, (305703/1000000)⟩⟩, ⟨.polynomial 27, [90, 13, 58], ⟨259, true, (80003/250000)⟩⟩, ⟨.polynomial 28, [20, 72, 59], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 29, [79, 76, 10], ⟨137, true, (141777/500000)⟩⟩, ⟨.polynomial 30, [80, 75, 10], ⟨139, true, (76659/250000)⟩⟩, ⟨.polynomial 31, [9, 75, 59], ⟨389, true, (325953/1000000)⟩⟩]
def state3 : List Endpoint := [⟨389, true, (325953/1000000)⟩, ⟨139, true, (76659/250000)⟩, ⟨137, true, (141777/500000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨259, true, (80003/250000)⟩, ⟨245, true, (305703/1000000)⟩, ⟨235, true, (317143/1000000)⟩, ⟨45, true, (36447/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [105, 48], ⟨234, true, (60443/500000)⟩⟩, ⟨.polynomial 33, [3, 40], ⟨178, true, (14461/125000)⟩⟩, ⟨.polynomial 34, [1], ⟨123, true, (60443/500000)⟩⟩, ⟨.polynomial 35, [77], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 36, [88], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 105, 21, 124, 120, 109, 90], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [64, 101, 118, 35, 123, 12], ⟨357, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [65, 102, 119, 36, 28, 27, 79], ⟨478, true, (101541/1000000)⟩⟩]
def state4 : List Endpoint := [⟨478, true, (101541/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (60443/500000)⟩, ⟨178, true, (14461/125000)⟩, ⟨234, true, (60443/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨478, true, (101541/1000000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (60443/500000)⟩, ⟨178, true, (14461/125000)⟩, ⟨234, true, (60443/500000)⟩, ⟨389, true, (325953/1000000)⟩, ⟨139, true, (76659/250000)⟩, ⟨137, true, (141777/500000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨259, true, (80003/250000)⟩, ⟨245, true, (305703/1000000)⟩, ⟨45, true, (36447/125000)⟩, ⟨25, true, (162889/500000)⟩, ⟨168, true, (25467/250000)⟩, ⟨47, true, (13197/125000)⟩, ⟨46, true, (115263/1000000)⟩, ⟨279, true, (33503/250000)⟩, ⟨129, true, (62313/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨14, true, (120771/1000000)⟩, ⟨148, true, (162539/1000000)⟩, ⟨356, true, (131143/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨135, false, (436557/500000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨125, false, (94654105563/125000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨49, false, (33550325253/40000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨345, true, (63443/500000)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (456254036203/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 24, 26, 27, 30, 31, 33, 35, 40, 41, 42, 43, 44, 45, 46, 47, 49, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 87, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 107, 108, 109, 112, 113, 114, 116, 117, 118, 120, 121, 124, 125, 126, 127, 128, 129] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [46, 74, 86, 94, 14, 13, 61], ⟨456, true, (159539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [47, 75, 87, 95, 18, 81, 1], ⟨467, true, (16363/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 26, 92, 93, 89, 11, 57], ⟨169, true, (80633/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [47, 5, 89, 94, 91, 13, 9], ⟨167, true, (127467/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [47, 66, 93, 21, 91, 62, 59], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [44, 4, 83, 86, 100, 27, 26], ⟨16, true, (24717/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [45, 5, 84, 87, 85, 18], ⟨269, true, (13967/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [46, 6, 85, 88, 45, 67], ⟨469, false, (311047/500000)⟩⟩]
def state5 : List Endpoint := [⟨469, false, (311047/500000)⟩, ⟨269, true, (13967/100000)⟩, ⟨16, true, (24717/250000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (127467/1000000)⟩, ⟨169, true, (80633/500000)⟩, ⟨467, true, (16363/125000)⟩, ⟨456, true, (159539/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [46, 65, 27, 88, 91, 77, 16], ⟨378, true, (167167/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [46, 65, 85, 86, 16, 80, 79], ⟨347, true, (79991/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [44, 60, 3, 84, 23, 71, 70], ⟨456, true, (2009/12500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 3,1, false⟩, [45, 60, 30, 84, 16, 43, 42], ⟨137, false, (1847/3125)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [46, 61, 31, 85, 25, 73, 72], ⟨457, true, (115573/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [46, 69, 23, 14, 109, 28, 108], ⟨27, true, (168597/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [47, 70, 24, 15, 83, 75, 37], ⟨478, true, (51927/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [3, 11, 81, 82, 84, 38, 0], ⟨468, true, (105649/1000000)⟩⟩]
def state6 : List Endpoint := [⟨468, true, (105649/1000000)⟩, ⟨478, true, (51927/500000)⟩, ⟨27, true, (168597/1000000)⟩, ⟨457, true, (115573/1000000)⟩, ⟨137, false, (1847/3125)⟩, ⟨456, true, (2009/12500)⟩, ⟨347, true, (79991/500000)⟩, ⟨378, true, (167167/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [48, 32, 18, 83, 112, 111, 109], ⟨26, true, (60781/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 14, 82, 84, 85, 28], ⟨356, true, (34071/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 74, 77, 5, 36, 108, 12], ⟨67, true, (65313/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [46, 14, 76, 78, 3, 35, 69], ⟨678, true, (32817/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [12, 71, 77, 18, 42, 14, 107], ⟨17, true, (24507/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 3,1, false⟩, [46, 70, 16, 27, 53, 52], ⟨137, false, (291281/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [47, 71, 17, 28, 85, 83, 82], ⟨457, true, (118069/1000000)⟩⟩, ⟨.polynomial 37, [95, 48], ⟨128, true, (168789/500000)⟩⟩]
def state7 : List Endpoint := [⟨128, true, (168789/500000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨137, false, (291281/500000)⟩, ⟨17, true, (24507/250000)⟩, ⟨678, true, (32817/250000)⟩, ⟨67, true, (65313/500000)⟩, ⟨356, true, (34071/250000)⟩, ⟨26, true, (60781/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [116, 67], ⟨34, true, (322933/1000000)⟩⟩, ⟨.polynomial 39, [11, 114, 102], ⟨25, true, (354597/1000000)⟩⟩, ⟨.polynomial 40, [9, 112, 100], ⟨28, true, (153781/500000)⟩⟩, ⟨.polynomial 41, [118, 8, 93], ⟨37, true, (158313/500000)⟩⟩, ⟨.polynomial 42, [119, 114, 30], ⟨38, true, (304069/1000000)⟩⟩, ⟨.polynomial 43, [46, 118, 6], ⟨45, true, (63329/200000)⟩⟩, ⟨.polynomial 44, [119, 11, 84], ⟨56, true, (158313/500000)⟩⟩, ⟨.polynomial 45, [116, 109, 13], ⟨235, true, (80571/250000)⟩⟩]
def state8 : List Endpoint := [⟨235, true, (80571/250000)⟩, ⟨56, true, (158313/500000)⟩, ⟨45, true, (63329/200000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨37, true, (158313/500000)⟩, ⟨28, true, (153781/500000)⟩, ⟨25, true, (354597/1000000)⟩, ⟨34, true, (322933/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨235, true, (80571/250000)⟩, ⟨56, true, (158313/500000)⟩, ⟨45, true, (63329/200000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨37, true, (158313/500000)⟩, ⟨28, true, (153781/500000)⟩, ⟨25, true, (354597/1000000)⟩, ⟨34, true, (322933/1000000)⟩, ⟨128, true, (168789/500000)⟩, ⟨457, true, (118069/1000000)⟩, ⟨137, false, (291281/500000)⟩, ⟨17, true, (24507/250000)⟩, ⟨678, true, (32817/250000)⟩, ⟨26, true, (60781/500000)⟩, ⟨27, true, (168597/1000000)⟩, ⟨456, true, (2009/12500)⟩, ⟨347, true, (79991/500000)⟩, ⟨378, true, (167167/1000000)⟩, ⟨469, false, (311047/500000)⟩, ⟨269, true, (13967/100000)⟩, ⟨16, true, (24717/250000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (127467/1000000)⟩, ⟨169, true, (80633/500000)⟩, ⟨467, true, (16363/125000)⟩, ⟨357, true, (34071/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (60443/500000)⟩, ⟨168, true, (25467/250000)⟩, ⟨47, true, (13197/125000)⟩, ⟨129, true, (62313/500000)⟩, ⟨15, true, (21567/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨135, false, (436557/500000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨125, false, (94654105563/125000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨49, false, (33550325253/40000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨345, true, (63443/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (456254036203/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 39, 48, 49, 52, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 96, 97, 98, 99, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 121, 123, 124, 127, 128] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [86, 19, 69], ⟨239, true, (32567/100000)⟩⟩, ⟨.polynomial 47, [83, 81, 16], ⟨245, true, (2167/6250)⟩⟩, ⟨.polynomial 48, [84, 79, 26], ⟨247, true, (39613/125000)⟩⟩, ⟨.polynomial 49, [19, 71, 67], ⟨349, true, (172991/500000)⟩⟩, ⟨.polynomial 50, [29, 72, 63], ⟨359, true, (80571/250000)⟩⟩, ⟨.polynomial 51, [76, 75, 27], ⟨137, true, (313467/1000000)⟩⟩, ⟨.polynomial 52, [77, 32, 36], ⟨138, true, (312937/1000000)⟩⟩, ⟨.polynomial 53, [78, 76, 30], ⟨139, true, (173633/500000)⟩⟩]
def state9 : List Endpoint := [⟨139, true, (173633/500000)⟩, ⟨138, true, (312937/1000000)⟩, ⟨137, true, (313467/1000000)⟩, ⟨359, true, (80571/250000)⟩, ⟨349, true, (172991/500000)⟩, ⟨247, true, (39613/125000)⟩, ⟨245, true, (2167/6250)⟩, ⟨239, true, (32567/100000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [25, 76, 65], ⟨389, true, (353167/1000000)⟩⟩, ⟨.polynomial 55, [18, 74, 72], ⟨145, true, (304069/1000000)⟩⟩, ⟨.polynomial 56, [75, 74, 31], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 57, [23, 69, 68], ⟨689, true, (79317/250000)⟩⟩, ⟨.polynomial 1, [105, 45, 104, 103, 67], ⟨13, true, (108073/1000000)⟩⟩, ⟨.polynomial 3, [105, 89, 18, 45, 58], ⟨29, true, (160493/1000000)⟩⟩, ⟨.polynomial 58, [89, 7, 87, 86, 42], ⟨358, true, (144589/1000000)⟩⟩, ⟨.polynomial 4, [87, 84, 10, 86, 55], ⟨356, true, (136977/1000000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (136977/1000000)⟩, ⟨358, true, (144589/1000000)⟩, ⟨29, true, (160493/1000000)⟩, ⟨13, true, (108073/1000000)⟩, ⟨689, true, (79317/250000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (353167/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [23, 83, 18, 89, 43], ⟨48, true, (194381/1000000)⟩⟩, ⟨.polynomial 60, [46, 84, 15, 90, 44], ⟨248, true, (28423/200000)⟩⟩, ⟨.polynomial 6, [92, 85, 91, 8, 45], ⟨148, true, (221429/1000000)⟩⟩, ⟨.polynomial 61, [92, 85, 15, 86, 46], ⟨489, true, (16677/125000)⟩⟩, ⟨.polynomial 7, [111, 99, 109, 20, 75], ⟨357, true, (136977/1000000)⟩⟩, ⟨.polynomial 62, [93, 88, 6, 11, 56], ⟨345, true, (16359/125000)⟩⟩, ⟨.polynomial 63, [7, 88, 17, 89, 49], ⟨589, true, (35473/250000)⟩⟩, ⟨.polynomial 8, [115, 12, 111, 106, 67], ⟨14, true, (62537/500000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (62537/500000)⟩, ⟨589, true, (35473/250000)⟩, ⟨345, true, (16359/125000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨489, true, (16677/125000)⟩, ⟨148, true, (221429/1000000)⟩, ⟨248, true, (28423/200000)⟩, ⟨48, true, (194381/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 9, [11, 86, 112, 96, 64], ⟨15, true, (21621/200000)⟩⟩, ⟨.polynomial 12, [11, 14, 113, 106, 76], ⟨129, true, (135131/1000000)⟩⟩, ⟨.polynomial 13, [25, 83, 102, 94, 64], ⟨279, true, (3511/25000)⟩⟩, ⟨.polynomial 64, [108, 84, 0, 7, 70], ⟨479, true, (95033/1000000)⟩⟩, ⟨.polynomial 65, [111, 115, 9, 41, 10, 48, 73], ⟨46, true, (125507/1000000)⟩⟩, ⟨.polynomial 66, [96, 33, 14, 60, 102, 118, 56], ⟨78, true, (8719/50000)⟩⟩, ⟨.polynomial 17, [18, 28, 7, 112, 90, 12, 77], ⟨568, true, (37167/200000)⟩⟩, ⟨.polynomial 67, [98, 117, 16, 113, 104, 111, 58], ⟨268, true, (100473/1000000)⟩⟩]
def state12 : List Endpoint := [⟨268, true, (100473/1000000)⟩, ⟨568, true, (37167/200000)⟩, ⟨78, true, (8719/50000)⟩, ⟨46, true, (125507/1000000)⟩, ⟨479, true, (95033/1000000)⟩, ⟨279, true, (3511/25000)⟩, ⟨129, true, (135131/1000000)⟩, ⟨15, true, (21621/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [123, 97, 7, 48, 19, 41, 74], ⟨47, true, (13543/125000)⟩⟩, ⟨.polynomial 69, [15, 92, 13, 112, 109, 42, 80], ⟨578, true, (61373/500000)⟩⟩, ⟨.polynomial 70, [101, 28, 19, 99, 107, 97, 61], ⟨178, true, (167477/1000000)⟩⟩, ⟨.polynomial 22, [107, 122, 10, 61, 22, 4, 88], ⟨168, true, (55771/500000)⟩⟩, ⟨.polynomial 71, [65, 93, 33, 27, 121, 16, 79], ⟨347, true, (183023/1000000)⟩⟩, ⟨.polynomial 72, [50, 124, 5], ⟨28, true, (63007/200000)⟩⟩, ⟨.polynomial 24, [5, 127, 47], ⟨45, true, (319413/1000000)⟩⟩, ⟨.polynomial 25, [125, 119, 23], ⟨235, true, (322977/1000000)⟩⟩]
def state13 : List Endpoint := [⟨235, true, (322977/1000000)⟩, ⟨45, true, (319413/1000000)⟩, ⟨28, true, (63007/200000)⟩, ⟨347, true, (183023/1000000)⟩, ⟨168, true, (55771/500000)⟩, ⟨178, true, (167477/1000000)⟩, ⟨578, true, (61373/500000)⟩, ⟨47, true, (13543/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨235, true, (322977/1000000)⟩, ⟨45, true, (319413/1000000)⟩, ⟨28, true, (63007/200000)⟩, ⟨347, true, (183023/1000000)⟩, ⟨168, true, (55771/500000)⟩, ⟨178, true, (167477/1000000)⟩, ⟨578, true, (61373/500000)⟩, ⟨47, true, (13543/125000)⟩, ⟨268, true, (100473/1000000)⟩, ⟨78, true, (8719/50000)⟩, ⟨46, true, (125507/1000000)⟩, ⟨479, true, (95033/1000000)⟩, ⟨279, true, (3511/25000)⟩, ⟨129, true, (135131/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨14, true, (62537/500000)⟩, ⟨345, true, (16359/125000)⟩, ⟨357, true, (136977/1000000)⟩, ⟨148, true, (221429/1000000)⟩, ⟨248, true, (28423/200000)⟩, ⟨48, true, (194381/1000000)⟩, ⟨356, true, (136977/1000000)⟩, ⟨689, true, (79317/250000)⟩, ⟨145, true, (304069/1000000)⟩, ⟨389, true, (353167/1000000)⟩, ⟨139, true, (173633/500000)⟩, ⟨137, true, (313467/1000000)⟩, ⟨247, true, (39613/125000)⟩, ⟨245, true, (2167/6250)⟩, ⟨56, true, (158313/500000)⟩, ⟨38, true, (304069/1000000)⟩, ⟨25, true, (354597/1000000)⟩, ⟨128, true, (168789/500000)⟩, ⟨137, false, (291281/500000)⟩, ⟨17, true, (24507/250000)⟩, ⟨26, true, (60781/500000)⟩, ⟨27, true, (168597/1000000)⟩, ⟨469, false, (311047/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨125, false, (94654105563/125000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (456254036203/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 28, 30, 31, 32, 34, 37, 38, 41, 43, 46, 48, 50, 51, 53, 54, 58, 61, 67, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 27, [81, 12, 63], ⟨259, true, (8161/25000)⟩⟩, ⟨.polynomial 73, [4, 72, 12], ⟨349, true, (23191/62500)⟩⟩, ⟨.polynomial 28, [19, 73, 65], ⟨359, true, (322977/1000000)⟩⟩, ⟨.polynomial 74, [8, 41, 64], ⟨189, true, (189273/500000)⟩⟩, ⟨.polynomial 35, [27], ⟨134, false, (695931/1000000)⟩⟩, ⟨.polynomial 36, [21], ⟨135, false, (108641/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [66, 90, 16, 41, 36, 92, 82], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [66, 88, 98, 43, 100, 7], ⟨357, true, (13707/100000)⟩⟩]
def state14 : List Endpoint := [⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (108641/125000)⟩, ⟨134, false, (695931/1000000)⟩, ⟨189, true, (189273/500000)⟩, ⟨359, true, (322977/1000000)⟩, ⟨349, true, (23191/62500)⟩, ⟨259, true, (8161/25000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [67, 89, 99, 44, 28, 27, 78], ⟨478, true, (28321/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [67, 17, 98, 44, 10, 37, 79], ⟨456, true, (86811/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 18, 99, 45, 17, 37, 1], ⟨467, true, (143131/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 32, 40, 103, 101, 36, 77], ⟨169, true, (185207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 5, 101, 104, 46, 38, 17], ⟨167, true, (5763/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 19, 22, 104, 103, 79, 9], ⟨179, true, (30881/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 4, 96, 98, 108, 29, 28], ⟨16, true, (49749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [68, 5, 97, 99, 98, 14], ⟨269, true, (28111/200000)⟩⟩]
def state15 : List Endpoint := [⟨269, true, (28111/200000)⟩, ⟨16, true, (49749/500000)⟩, ⟨179, true, (30881/250000)⟩, ⟨167, true, (5763/40000)⟩, ⟨169, true, (185207/1000000)⟩, ⟨467, true, (143131/1000000)⟩, ⟨456, true, (86811/500000)⟩, ⟨478, true, (28321/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 27, 28, 43, 102, 92, 40], ⟨378, true, (37417/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [68, 84, 97, 98, 36, 87, 35], ⟨478, true, (22961/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 40, 2, 26, 46, 88, 87], ⟨456, true, (184859/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 86, 45, 11, 114, 50, 113], ⟨27, true, (187349/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [53, 7, 93, 94, 96, 38, 2], ⟨468, true, (116983/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [68, 25, 14, 95, 116, 115, 23], ⟨26, true, (15887/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [68, 10, 94, 96, 97, 19], ⟨356, true, (13707/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [69, 11, 95, 97, 17, 89], ⟨156, false, (622307/1000000)⟩⟩]
def state16 : List Endpoint := [⟨156, false, (622307/1000000)⟩, ⟨356, true, (13707/100000)⟩, ⟨26, true, (15887/125000)⟩, ⟨468, true, (116983/1000000)⟩, ⟨27, true, (187349/1000000)⟩, ⟨456, true, (184859/1000000)⟩, ⟨478, true, (22961/200000)⟩, ⟨378, true, (37417/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [66, 10, 35, 92, 19, 70], ⟨137, false, (145013/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [67, 11, 36, 93, 4, 29, 47], ⟨678, true, (29191/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [63, 88, 37, 15, 41, 11, 116], ⟨17, true, (98787/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 14, 92, 94, 97, 45, 6], ⟨478, true, (115777/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [69, 33, 34, 95, 57, 13, 117], ⟨67, true, (139133/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [69, 90, 15, 34, 52, 99, 98], ⟨457, true, (15181/125000)⟩⟩, ⟨.polynomial 39, [10, 121, 111], ⟨25, true, (373349/1000000)⟩⟩, ⟨.polynomial 40, [9, 120, 39], ⟨28, true, (320569/1000000)⟩⟩]
def state17 : List Endpoint := [⟨28, true, (320569/1000000)⟩, ⟨25, true, (373349/1000000)⟩, ⟨457, true, (15181/125000)⟩, ⟨67, true, (139133/1000000)⟩, ⟨478, true, (115777/1000000)⟩, ⟨17, true, (98787/1000000)⟩, ⟨678, true, (29191/200000)⟩, ⟨137, false, (145013/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨28, true, (320569/1000000)⟩, ⟨25, true, (373349/1000000)⟩, ⟨457, true, (15181/125000)⟩, ⟨67, true, (139133/1000000)⟩, ⟨478, true, (115777/1000000)⟩, ⟨17, true, (98787/1000000)⟩, ⟨678, true, (29191/200000)⟩, ⟨137, false, (145013/250000)⟩, ⟨356, true, (13707/100000)⟩, ⟨26, true, (15887/125000)⟩, ⟨27, true, (187349/1000000)⟩, ⟨456, true, (184859/1000000)⟩, ⟨378, true, (37417/200000)⟩, ⟨269, true, (28111/200000)⟩, ⟨16, true, (49749/500000)⟩, ⟨179, true, (30881/250000)⟩, ⟨167, true, (5763/40000)⟩, ⟨169, true, (185207/1000000)⟩, ⟨467, true, (143131/1000000)⟩, ⟨357, true, (13707/100000)⟩, ⟨368, true, (15181/125000)⟩, ⟨135, false, (108641/125000)⟩, ⟨134, false, (695931/1000000)⟩, ⟨349, true, (23191/62500)⟩, ⟨347, true, (183023/1000000)⟩, ⟨168, true, (55771/500000)⟩, ⟨178, true, (167477/1000000)⟩, ⟨47, true, (13543/125000)⟩, ⟨268, true, (100473/1000000)⟩, ⟨479, true, (95033/1000000)⟩, ⟨129, true, (135131/1000000)⟩, ⟨15, true, (21621/200000)⟩, ⟨345, true, (16359/125000)⟩, ⟨248, true, (28423/200000)⟩, ⟨128, true, (168789/500000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨125, false, (94654105563/125000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (456254036203/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 30, 35, 36, 37, 39, 40, 43, 45, 46, 48, 51, 64, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 41, [87, 3, 68], ⟨37, true, (325133/1000000)⟩⟩, ⟨.polynomial 42, [88, 85, 21], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 44, [88, 5, 62], ⟨56, true, (325133/1000000)⟩⟩, ⟨.polynomial 45, [86, 80, 11], ⟨235, true, (32307/100000)⟩⟩, ⟨.polynomial 46, [87, 17, 71], ⟨239, true, (65311/200000)⟩⟩, ⟨.polynomial 47, [84, 82, 16], ⟨245, true, (370859/1000000)⟩⟩, ⟨.polynomial 48, [85, 80, 24], ⟨247, true, (329131/1000000)⟩⟩, ⟨.polynomial 75, [81, 35, 13], ⟨278, true, (84857/250000)⟩⟩]
def state18 : List Endpoint := [⟨278, true, (84857/250000)⟩, ⟨247, true, (329131/1000000)⟩, ⟨245, true, (370859/1000000)⟩, ⟨239, true, (65311/200000)⟩, ⟨235, true, (32307/100000)⟩, ⟨56, true, (325133/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨37, true, (325133/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 50, [27, 74, 66], ⟨359, true, (32307/100000)⟩⟩, ⟨.polynomial 51, [78, 77, 25], ⟨137, true, (13203/40000)⟩⟩, ⟨.polynomial 52, [79, 30, 35], ⟨138, true, (32599/100000)⟩⟩, ⟨.polynomial 53, [80, 78, 28], ⟨139, true, (371207/1000000)⟩⟩, ⟨.polynomial 54, [24, 78, 68], ⟨389, true, (74617/200000)⟩⟩, ⟨.polynomial 55, [15, 76, 75], ⟨145, true, (38431/125000)⟩⟩, ⟨.polynomial 56, [77, 43, 29], ⟨149, true, (311557/1000000)⟩⟩, ⟨.polynomial 76, [41, 30, 71], ⟨189, true, (384001/1000000)⟩⟩]
def state19 : List Endpoint := [⟨189, true, (384001/1000000)⟩, ⟨149, true, (311557/1000000)⟩, ⟨145, true, (38431/125000)⟩, ⟨389, true, (74617/200000)⟩, ⟨139, true, (371207/1000000)⟩, ⟨138, true, (32599/100000)⟩, ⟨137, true, (13203/40000)⟩, ⟨359, true, (32307/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 57, [22, 73, 72], ⟨689, true, (66391/200000)⟩⟩, ⟨.polynomial 1, [107, 48, 106, 105, 71], ⟨13, true, (108109/1000000)⟩⟩, ⟨.polynomial 3, [107, 91, 18, 48, 63], ⟨29, true, (6731/40000)⟩⟩, ⟨.polynomial 77, [100, 97, 14, 52, 62], ⟨234, true, (126611/1000000)⟩⟩, ⟨.polynomial 58, [52, 9, 91, 90, 42], ⟨358, true, (30809/200000)⟩⟩, ⟨.polynomial 4, [91, 88, 12, 90, 62], ⟨356, true, (137083/1000000)⟩⟩, ⟨.polynomial 60, [2, 87, 16, 93, 57], ⟨248, true, (151191/1000000)⟩⟩, ⟨.polynomial 6, [95, 88, 94, 9, 58], ⟨148, true, (27807/125000)⟩⟩]
def state20 : List Endpoint := [⟨148, true, (27807/125000)⟩, ⟨248, true, (151191/1000000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨358, true, (30809/200000)⟩, ⟨234, true, (126611/1000000)⟩, ⟨29, true, (6731/40000)⟩, ⟨13, true, (108109/1000000)⟩, ⟨689, true, (66391/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [95, 88, 47, 89, 59], ⟨489, true, (35259/250000)⟩⟩, ⟨.polynomial 7, [113, 101, 111, 21, 79], ⟨357, true, (137083/1000000)⟩⟩, ⟨.polynomial 62, [96, 91, 5, 12, 62], ⟨345, true, (16871/125000)⟩⟩, ⟨.polynomial 63, [6, 91, 18, 92, 62], ⟨589, true, (29001/200000)⟩⟩, ⟨.polynomial 8, [117, 13, 113, 108, 72], ⟨14, true, (3159/25000)⟩⟩, ⟨.polynomial 78, [118, 13, 114, 63, 73], ⟨18, true, (123873/1000000)⟩⟩, ⟨.polynomial 9, [12, 91, 115, 100, 71], ⟨15, true, (10811/100000)⟩⟩, ⟨.polynomial 79, [113, 87, 23, 97, 71], ⟨279, true, (144713/1000000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (144713/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨18, true, (123873/1000000)⟩, ⟨14, true, (3159/25000)⟩, ⟨589, true, (29001/200000)⟩, ⟨345, true, (16871/125000)⟩, ⟨357, true, (137083/1000000)⟩, ⟨489, true, (35259/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 80, [13, 16, 117, 105, 81], ⟨129, true, (9229/62500)⟩⟩, ⟨.polynomial 64, [111, 89, 1, 8, 76], ⟨479, true, (48471/500000)⟩⟩, ⟨.polynomial 65, [114, 118, 10, 43, 11, 48, 79], ⟨46, true, (129171/1000000)⟩⟩, ⟨.polynomial 81, [19, 44, 108, 49, 2, 119, 80], ⟨69, true, (41059/200000)⟩⟩, ⟨.polynomial 66, [101, 35, 15, 63, 107, 122, 71], ⟨78, true, (181621/1000000)⟩⟩, ⟨.polynomial 17, [20, 31, 9, 116, 96, 14, 84], ⟨568, true, (20401/100000)⟩⟩, ⟨.polynomial 82, [108, 47, 7, 121, 20, 115, 90], ⟨126, true, (124053/1000000)⟩⟩, ⟨.polynomial 67, [104, 122, 18, 118, 110, 116, 74], ⟨268, true, (103347/1000000)⟩⟩]
def state22 : List Endpoint := [⟨268, true, (103347/1000000)⟩, ⟨126, true, (124053/1000000)⟩, ⟨568, true, (20401/100000)⟩, ⟨78, true, (181621/1000000)⟩, ⟨69, true, (41059/200000)⟩, ⟨46, true, (129171/1000000)⟩, ⟨479, true, (48471/500000)⟩, ⟨129, true, (9229/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 83, [17, 107, 15, 123, 118, 60, 83], ⟨346, true, (63597/500000)⟩⟩, ⟨.polynomial 68, [129, 104, 10, 65, 23, 43, 62], ⟨47, true, (112133/1000000)⟩⟩, ⟨.polynomial 69, [19, 100, 17, 118, 115, 44, 89], ⟨578, true, (63597/500000)⟩⟩, ⟨.polynomial 70, [108, 33, 22, 106, 114, 105, 78], ⟨178, true, (175399/1000000)⟩⟩, ⟨.polynomial 22, [114, 128, 13, 64, 26, 6, 96], ⟨168, true, (114219/1000000)⟩⟩, ⟨.polynomial 71, [25, 101, 38, 32, 127, 20, 88], ⟨347, true, (99233/500000)⟩⟩, ⟨.polynomial 72, [55, 130, 6], ⟨28, true, (323443/1000000)⟩⟩, ⟨.polynomial 84, [134, 12, 6], ⟨34, true, (69873/200000)⟩⟩]
def state23 : List Endpoint := [⟨34, true, (69873/200000)⟩, ⟨28, true, (323443/1000000)⟩, ⟨347, true, (99233/500000)⟩, ⟨168, true, (114219/1000000)⟩, ⟨178, true, (175399/1000000)⟩, ⟨578, true, (63597/500000)⟩, ⟨47, true, (112133/1000000)⟩, ⟨346, true, (63597/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨34, true, (69873/200000)⟩, ⟨28, true, (323443/1000000)⟩, ⟨347, true, (99233/500000)⟩, ⟨168, true, (114219/1000000)⟩, ⟨178, true, (175399/1000000)⟩, ⟨578, true, (63597/500000)⟩, ⟨47, true, (112133/1000000)⟩, ⟨268, true, (103347/1000000)⟩, ⟨126, true, (124053/1000000)⟩, ⟨78, true, (181621/1000000)⟩, ⟨69, true, (41059/200000)⟩, ⟨46, true, (129171/1000000)⟩, ⟨479, true, (48471/500000)⟩, ⟨129, true, (9229/62500)⟩, ⟨279, true, (144713/1000000)⟩, ⟨15, true, (10811/100000)⟩, ⟨18, true, (123873/1000000)⟩, ⟨14, true, (3159/25000)⟩, ⟨345, true, (16871/125000)⟩, ⟨357, true, (137083/1000000)⟩, ⟨148, true, (27807/125000)⟩, ⟨248, true, (151191/1000000)⟩, ⟨356, true, (137083/1000000)⟩, ⟨689, true, (66391/200000)⟩, ⟨145, true, (38431/125000)⟩, ⟨389, true, (74617/200000)⟩, ⟨139, true, (371207/1000000)⟩, ⟨137, true, (13203/40000)⟩, ⟨247, true, (329131/1000000)⟩, ⟨245, true, (370859/1000000)⟩, ⟨56, true, (325133/1000000)⟩, ⟨38, true, (38431/125000)⟩, ⟨25, true, (373349/1000000)⟩, ⟨478, true, (115777/1000000)⟩, ⟨17, true, (98787/1000000)⟩, ⟨678, true, (29191/200000)⟩, ⟨137, false, (145013/250000)⟩, ⟨26, true, (15887/125000)⟩, ⟨27, true, (187349/1000000)⟩, ⟨456, true, (184859/1000000)⟩, ⟨179, true, (30881/250000)⟩, ⟨467, true, (143131/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨125, false, (94654105563/125000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (456254036203/2000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 31, 34, 35, 36, 38, 41, 42, 45, 46, 49, 52, 53, 54, 55, 57, 58, 59, 63, 66, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 25, [90, 84, 22], ⟨235, true, (323083/1000000)⟩⟩, ⟨.polynomial 27, [84, 15, 66], ⟨259, true, (330713/1000000)⟩⟩, ⟨.polynomial 85, [10, 9, 5], ⟨128, true, (341619/1000000)⟩⟩, ⟨.polynomial 86, [84, 10, 38], ⟨278, true, (171151/500000)⟩⟩, ⟨.polynomial 73, [6, 77, 16], ⟨349, true, (48551/125000)⟩⟩, ⟨.polynomial 28, [24, 78, 70], ⟨359, true, (323083/1000000)⟩⟩, ⟨.polynomial 87, [47, 18, 70], ⟨469, true, (333073/1000000)⟩⟩, ⟨.polynomial 74, [11, 47, 70], ⟨189, true, (391923/1000000)⟩⟩]
def state24 : List Endpoint := [⟨189, true, (391923/1000000)⟩, ⟨469, true, (333073/1000000)⟩, ⟨359, true, (323083/1000000)⟩, ⟨349, true, (48551/125000)⟩, ⟨278, true, (171151/500000)⟩, ⟨128, true, (341619/1000000)⟩, ⟨259, true, (330713/1000000)⟩, ⟨235, true, (323083/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 88, [23], ⟨13, true, (10811/100000)⟩⟩, ⟨.polynomial 35, [33], ⟨134, false, (86569/125000)⟩⟩, ⟨.polynomial 36, [28], ⟨135, false, (108129/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 97, 22, 48, 42, 99, 89], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 95, 105, 50, 107, 11], ⟨357, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 20, 104, 50, 19, 41, 46], ⟨467, true, (74023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 36, 44, 108, 106, 40, 82], ⟨169, true, (196599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [73, 3, 106, 109, 49, 42, 19], ⟨167, true, (74277/500000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (74277/500000)⟩, ⟨169, true, (196599/1000000)⟩, ⟨467, true, (74023/500000)⟩, ⟨357, true, (27417/200000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨135, false, (108129/125000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (10811/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [73, 21, 25, 109, 108, 84, 8], ⟨179, true, (24991/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [72, 56, 101, 103, 113, 34, 32], ⟨16, true, (24919/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [73, 57, 102, 104, 103, 16], ⟨269, true, (17643/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [73, 12, 0, 105, 107, 97, 44], ⟨368, true, (30681/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [74, 32, 34, 48, 108, 98, 45], ⟨378, true, (49549/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [74, 90, 103, 104, 42, 93, 41], ⟨478, true, (23209/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 45, 3, 29, 51, 94, 93], ⟨456, true, (39651/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [73, 86, 37, 19, 52, 95, 94], ⟨457, true, (15311/125000)⟩⟩]
def state26 : List Endpoint := [⟨457, true, (15311/125000)⟩, ⟨456, true, (39651/200000)⟩, ⟨478, true, (23209/200000)⟩, ⟨378, true, (49549/250000)⟩, ⟨368, true, (30681/250000)⟩, ⟨269, true, (17643/125000)⟩, ⟨16, true, (24919/250000)⟩, ⟨179, true, (24991/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 93, 51, 11, 121, 56, 120], ⟨27, true, (99987/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [61, 9, 100, 101, 103, 45, 3], ⟨468, true, (2349/20000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [75, 29, 6, 102, 123, 122, 27], ⟨26, true, (128387/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [75, 12, 101, 103, 104, 21], ⟨356, true, (27417/200000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [74, 91, 101, 7, 19, 44, 120], ⟨17, true, (99333/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [73, 12, 41, 99, 19, 77], ⟨137, false, (575479/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [74, 13, 42, 100, 4, 33, 53], ⟨678, true, (75053/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [74, 35, 36, 100, 61, 13, 122], ⟨67, true, (35783/250000)⟩⟩]
def state27 : List Endpoint := [⟨67, true, (35783/250000)⟩, ⟨678, true, (75053/500000)⟩, ⟨137, false, (575479/1000000)⟩, ⟨17, true, (99333/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨26, true, (128387/1000000)⟩, ⟨468, true, (2349/20000)⟩, ⟨27, true, (99987/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨67, true, (35783/250000)⟩, ⟨678, true, (75053/500000)⟩, ⟨137, false, (575479/1000000)⟩, ⟨17, true, (99333/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨26, true, (128387/1000000)⟩, ⟨27, true, (99987/500000)⟩, ⟨457, true, (15311/125000)⟩, ⟨456, true, (39651/200000)⟩, ⟨378, true, (49549/250000)⟩, ⟨368, true, (30681/250000)⟩, ⟨269, true, (17643/125000)⟩, ⟨16, true, (24919/250000)⟩, ⟨179, true, (24991/200000)⟩, ⟨167, true, (74277/500000)⟩, ⟨169, true, (196599/1000000)⟩, ⟨467, true, (74023/500000)⟩, ⟨357, true, (27417/200000)⟩, ⟨135, false, (108129/125000)⟩, ⟨134, false, (86569/125000)⟩, ⟨13, true, (10811/100000)⟩, ⟨349, true, (48551/125000)⟩, ⟨128, true, (341619/1000000)⟩, ⟨34, true, (69873/200000)⟩, ⟨347, true, (99233/500000)⟩, ⟨168, true, (114219/1000000)⟩, ⟨178, true, (175399/1000000)⟩, ⟨47, true, (112133/1000000)⟩, ⟨268, true, (103347/1000000)⟩, ⟨69, true, (41059/200000)⟩, ⟨479, true, (48471/500000)⟩, ⟨129, true, (9229/62500)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, true, (16871/125000)⟩, ⟨248, true, (151191/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 27, 29, 32, 34, 35, 36, 38, 39, 42, 44, 45, 47, 50, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 39, [6, 83, 73], ⟨25, true, (192987/500000)⟩⟩, ⟨.polynomial 40, [6, 82, 29], ⟨28, true, (162367/500000)⟩⟩, ⟨.polynomial 41, [86, 2, 68], ⟨37, true, (82283/250000)⟩⟩, ⟨.polynomial 43, [30, 86, 10], ⟨45, true, (327621/1000000)⟩⟩, ⟨.polynomial 44, [87, 4, 62], ⟨56, true, (82283/250000)⟩⟩, ⟨.polynomial 46, [85, 16, 70], ⟨239, true, (40893/125000)⟩⟩, ⟨.polynomial 47, [82, 80, 14], ⟨245, true, (76851/200000)⟩⟩, ⟨.polynomial 48, [83, 79, 23], ⟨247, true, (167023/500000)⟩⟩]
def state28 : List Endpoint := [⟨247, true, (167023/500000)⟩, ⟨245, true, (76851/200000)⟩, ⟨239, true, (40893/125000)⟩, ⟨56, true, (82283/250000)⟩, ⟨45, true, (327621/1000000)⟩, ⟨37, true, (82283/250000)⟩, ⟨28, true, (162367/500000)⟩, ⟨25, true, (192987/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 75, [80, 36, 9], ⟨278, true, (346453/1000000)⟩⟩, ⟨.polynomial 50, [26, 73, 65], ⟨359, true, (64617/200000)⟩⟩, ⟨.polynomial 51, [77, 76, 24], ⟨137, true, (167277/500000)⟩⟩, ⟨.polynomial 52, [78, 21, 36], ⟨138, true, (329943/1000000)⟩⟩, ⟨.polynomial 53, [79, 77, 27], ⟨139, true, (382599/1000000)⟩⟩, ⟨.polynomial 54, [22, 77, 67], ⟨389, true, (96049/250000)⟩⟩, ⟨.polynomial 55, [21, 75, 74], ⟨145, true, (38561/125000)⟩⟩, ⟨.polynomial 56, [76, 45, 28], ⟨149, true, (314897/1000000)⟩⟩]
def state29 : List Endpoint := [⟨149, true, (314897/1000000)⟩, ⟨145, true, (38561/125000)⟩, ⟨389, true, (96049/250000)⟩, ⟨139, true, (382599/1000000)⟩, ⟨138, true, (329943/1000000)⟩, ⟨137, true, (167277/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨278, true, (346453/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 76, [42, 29, 70], ⟨189, true, (196677/500000)⟩⟩, ⟨.polynomial 57, [18, 72, 71], ⟨689, true, (168053/500000)⟩⟩, ⟨.polynomial 3, [104, 89, 16, 49, 63], ⟨29, true, (175503/1000000)⟩⟩, ⟨.polynomial 77, [97, 94, 13, 53, 62], ⟨234, true, (65047/500000)⟩⟩, ⟨.polynomial 58, [53, 8, 89, 88, 39], ⟨358, true, (31499/200000)⟩⟩, ⟨.polynomial 59, [44, 84, 17, 90, 56], ⟨48, true, (823/4000)⟩⟩, ⟨.polynomial 60, [2, 85, 15, 91, 57], ⟨248, true, (156321/1000000)⟩⟩, ⟨.polynomial 6, [93, 86, 92, 8, 58], ⟨148, true, (55693/250000)⟩⟩]
def state30 : List Endpoint := [⟨148, true, (55693/250000)⟩, ⟨248, true, (156321/1000000)⟩, ⟨48, true, (823/4000)⟩, ⟨358, true, (31499/200000)⟩, ⟨234, true, (65047/500000)⟩, ⟨29, true, (175503/1000000)⟩, ⟨689, true, (168053/500000)⟩, ⟨189, true, (196677/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 61, [93, 86, 45, 87, 59], ⟨489, true, (14631/100000)⟩⟩, ⟨.polynomial 62, [93, 88, 4, 10, 61], ⟨345, true, (27289/200000)⟩⟩, ⟨.polynomial 63, [5, 88, 16, 89, 61], ⟨589, true, (73029/500000)⟩⟩, ⟨.polynomial 8, [113, 11, 109, 104, 71], ⟨14, true, (126933/1000000)⟩⟩, ⟨.polynomial 78, [114, 11, 110, 50, 72], ⟨18, true, (126173/1000000)⟩⟩, ⟨.polynomial 79, [108, 83, 20, 93, 69], ⟨279, true, (146357/1000000)⟩⟩, ⟨.polynomial 80, [11, 13, 112, 101, 78], ⟨129, true, (152713/1000000)⟩⟩, ⟨.polynomial 64, [106, 85, 1, 6, 74], ⟨479, true, (12261/125000)⟩⟩]
def state31 : List Endpoint := [⟨479, true, (12261/125000)⟩, ⟨129, true, (152713/1000000)⟩, ⟨279, true, (146357/1000000)⟩, ⟨18, true, (126173/1000000)⟩, ⟨14, true, (126933/1000000)⟩, ⟨589, true, (73029/500000)⟩, ⟨345, true, (27289/200000)⟩, ⟨489, true, (14631/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 89, [9, 61, 7, 37, 107, 113, 75], ⟨46, true, (131709/1000000)⟩⟩, ⟨.polynomial 81, [16, 38, 104, 45, 2, 114, 78], ⟨69, true, (208867/1000000)⟩⟩, ⟨.polynomial 66, [97, 31, 13, 61, 103, 117, 69], ⟨78, true, (23251/125000)⟩⟩, ⟨.polynomial 17, [17, 28, 8, 111, 92, 12, 81], ⟨568, true, (4253/20000)⟩⟩, ⟨.polynomial 82, [104, 41, 68, 116, 56, 110, 87], ⟨126, true, (125079/1000000)⟩⟩, ⟨.polynomial 67, [100, 117, 16, 113, 106, 111, 72], ⟨268, true, (20879/200000)⟩⟩, ⟨.polynomial 83, [15, 103, 13, 118, 113, 48, 81], ⟨346, true, (129309/1000000)⟩⟩, ⟨.polynomial 68, [124, 100, 71, 63, 59, 46, 57], ⟨47, true, (28681/250000)⟩⟩]
def state32 : List Endpoint := [⟨47, true, (28681/250000)⟩, ⟨346, true, (129309/1000000)⟩, ⟨268, true, (20879/200000)⟩, ⟨126, true, (125079/1000000)⟩, ⟨568, true, (4253/20000)⟩, ⟨78, true, (23251/125000)⟩, ⟨69, true, (208867/1000000)⟩, ⟨46, true, (131709/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [17, 96, 15, 113, 111, 47, 86], ⟨578, true, (64561/500000)⟩⟩, ⟨.polynomial 70, [104, 30, 20, 102, 110, 101, 76], ⟨178, true, (177809/1000000)⟩⟩, ⟨.polynomial 22, [110, 123, 74, 52, 62, 6, 93], ⟨168, true, (14431/125000)⟩⟩, ⟨.polynomial 71, [23, 97, 35, 29, 122, 18, 86], ⟨347, true, (103421/500000)⟩⟩, ⟨.polynomial 72, [49, 125, 6], ⟨28, true, (162891/500000)⟩⟩, ⟨.polynomial 84, [129, 12, 6], ⟨34, true, (177009/500000)⟩⟩, ⟨.polynomial 27, [119, 16, 102], ⟨259, true, (332357/1000000)⟩⟩, ⟨.polynomial 85, [10, 9, 4], ⟨128, true, (172461/500000)⟩⟩]
def state33 : List Endpoint := [⟨128, true, (172461/500000)⟩, ⟨259, true, (332357/1000000)⟩, ⟨34, true, (177009/500000)⟩, ⟨28, true, (162891/500000)⟩, ⟨347, true, (103421/500000)⟩, ⟨168, true, (14431/125000)⟩, ⟨178, true, (177809/1000000)⟩, ⟨578, true, (64561/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨128, true, (172461/500000)⟩, ⟨259, true, (332357/1000000)⟩, ⟨34, true, (177009/500000)⟩, ⟨28, true, (162891/500000)⟩, ⟨347, true, (103421/500000)⟩, ⟨168, true, (14431/125000)⟩, ⟨178, true, (177809/1000000)⟩, ⟨578, true, (64561/500000)⟩, ⟨47, true, (28681/250000)⟩, ⟨268, true, (20879/200000)⟩, ⟨78, true, (23251/125000)⟩, ⟨69, true, (208867/1000000)⟩, ⟨479, true, (12261/125000)⟩, ⟨129, true, (152713/1000000)⟩, ⟨279, true, (146357/1000000)⟩, ⟨18, true, (126173/1000000)⟩, ⟨14, true, (126933/1000000)⟩, ⟨345, true, (27289/200000)⟩, ⟨148, true, (55693/250000)⟩, ⟨248, true, (156321/1000000)⟩, ⟨48, true, (823/4000)⟩, ⟨689, true, (168053/500000)⟩, ⟨145, true, (38561/125000)⟩, ⟨389, true, (96049/250000)⟩, ⟨139, true, (382599/1000000)⟩, ⟨137, true, (167277/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨247, true, (167023/500000)⟩, ⟨245, true, (76851/200000)⟩, ⟨56, true, (82283/250000)⟩, ⟨25, true, (192987/500000)⟩, ⟨678, true, (75053/500000)⟩, ⟨137, false, (575479/1000000)⟩, ⟨17, true, (99333/1000000)⟩, ⟨356, true, (27417/200000)⟩, ⟨26, true, (128387/1000000)⟩, ⟨27, true, (99987/500000)⟩, ⟨456, true, (39651/200000)⟩, ⟨368, true, (30681/250000)⟩, ⟨179, true, (24991/200000)⟩, ⟨467, true, (74023/500000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 16, 17, 18, 19, 20, 22, 24, 25, 26, 30, 33, 34, 35, 37, 38, 40, 41, 43, 47, 49, 50, 51, 52, 53, 54, 56, 58, 61, 64, 65, 68, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 86, [81, 9, 31], ⟨278, true, (347501/1000000)⟩⟩, ⟨.polynomial 73, [5, 74, 13], ⟨349, true, (39793/100000)⟩⟩, ⟨.polynomial 87, [42, 14, 66], ⟨469, true, (169567/500000)⟩⟩, ⟨.polynomial 74, [9, 42, 66], ⟨189, true, (98941/250000)⟩⟩, ⟨.polynomial 35, [26], ⟨134, false, (86439/125000)⟩⟩, ⟨.polynomial 36, [22], ⟨135, false, (172711/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [68, 88, 98, 42, 26, 25, 78], ⟨478, true, (116731/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [68, 16, 97, 42, 15, 34, 0], ⟨467, true, (30131/200000)⟩⟩]
def state34 : List Endpoint := [⟨467, true, (30131/200000)⟩, ⟨478, true, (116731/1000000)⟩, ⟨135, false, (172711/200000)⟩, ⟨134, false, (86439/125000)⟩, ⟨189, true, (98941/250000)⟩, ⟨469, true, (169567/500000)⟩, ⟨349, true, (39793/100000)⟩, ⟨278, true, (347501/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 42, 37, 101, 99, 32, 76], ⟨169, true, (25271/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [68, 47, 99, 102, 42, 34, 15], ⟨167, true, (150037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [68, 17, 20, 102, 101, 78, 6], ⟨179, true, (25073/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [67, 48, 94, 96, 106, 27, 54], ⟨16, true, (19951/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [68, 49, 95, 97, 96, 13], ⟨269, true, (14137/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [68, 10, 0, 98, 100, 91, 36], ⟨368, true, (123903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [69, 26, 28, 41, 101, 92, 37], ⟨378, true, (102001/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [67, 36, 2, 24, 43, 87, 86], ⟨456, true, (20471/100000)⟩⟩]
def state35 : List Endpoint := [⟨456, true, (20471/100000)⟩, ⟨378, true, (102001/500000)⟩, ⟨368, true, (123903/1000000)⟩, ⟨269, true, (14137/100000)⟩, ⟨16, true, (19951/200000)⟩, ⟨179, true, (25073/200000)⟩, ⟨167, true, (150037/1000000)⟩, ⟨169, true, (25271/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [68, 79, 30, 15, 44, 88, 87], ⟨457, true, (12391/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 86, 42, 58, 113, 47, 112], ⟨27, true, (103251/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [50, 8, 93, 94, 96, 36, 11], ⟨468, true, (58903/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [70, 24, 5, 95, 115, 114, 22], ⟨26, true, (64373/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [68, 83, 93, 5, 62, 35, 111], ⟨17, true, (1993/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [67, 10, 33, 91, 2, 26, 42], ⟨678, true, (7581/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [67, 28, 29, 91, 51, 10, 112], ⟨67, true, (36173/250000)⟩⟩, ⟨.polynomial 39, [5, 115, 105], ⟨25, true, (196251/500000)⟩⟩]
def state36 : List Endpoint := [⟨25, true, (196251/500000)⟩, ⟨67, true, (36173/250000)⟩, ⟨678, true, (7581/50000)⟩, ⟨17, true, (1993/20000)⟩, ⟨26, true, (64373/500000)⟩, ⟨468, true, (58903/500000)⟩, ⟨27, true, (103251/500000)⟩, ⟨457, true, (12391/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨25, true, (196251/500000)⟩, ⟨67, true, (36173/250000)⟩, ⟨678, true, (7581/50000)⟩, ⟨17, true, (1993/20000)⟩, ⟨26, true, (64373/500000)⟩, ⟨27, true, (103251/500000)⟩, ⟨457, true, (12391/100000)⟩, ⟨456, true, (20471/100000)⟩, ⟨378, true, (102001/500000)⟩, ⟨368, true, (123903/1000000)⟩, ⟨269, true, (14137/100000)⟩, ⟨16, true, (19951/200000)⟩, ⟨179, true, (25073/200000)⟩, ⟨167, true, (150037/1000000)⟩, ⟨169, true, (25271/125000)⟩, ⟨467, true, (30131/200000)⟩, ⟨135, false, (172711/200000)⟩, ⟨134, false, (86439/125000)⟩, ⟨349, true, (39793/100000)⟩, ⟨128, true, (172461/500000)⟩, ⟨34, true, (177009/500000)⟩, ⟨347, true, (103421/500000)⟩, ⟨168, true, (14431/125000)⟩, ⟨178, true, (177809/1000000)⟩, ⟨47, true, (28681/250000)⟩, ⟨268, true, (20879/200000)⟩, ⟨69, true, (208867/1000000)⟩, ⟨479, true, (12261/125000)⟩, ⟨129, true, (152713/1000000)⟩, ⟨345, true, (27289/200000)⟩, ⟨248, true, (156321/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 24, 26, 28, 29, 30, 32, 33, 35, 36, 37, 41, 43, 50, 58, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 40, [4, 82, 25], ⟨28, true, (326141/1000000)⟩⟩, ⟨.polynomial 41, [86, 2, 68], ⟨37, true, (82673/250000)⟩⟩, ⟨.polynomial 43, [26, 86, 8], ⟨45, true, (165817/500000)⟩⟩, ⟨.polynomial 44, [87, 4, 62], ⟨56, true, (82673/250000)⟩⟩, ⟨.polynomial 46, [85, 14, 70], ⟨239, true, (32737/100000)⟩⟩, ⟨.polynomial 47, [82, 80, 12], ⟨245, true, (39071/100000)⟩⟩, ⟨.polynomial 48, [83, 79, 21], ⟨247, true, (67331/200000)⟩⟩, ⟨.polynomial 75, [80, 32, 9], ⟨278, true, (69803/200000)⟩⟩]
def state37 : List Endpoint := [⟨278, true, (69803/200000)⟩, ⟨247, true, (67331/200000)⟩, ⟨245, true, (39071/100000)⟩, ⟨239, true, (32737/100000)⟩, ⟨56, true, (82673/250000)⟩, ⟨45, true, (165817/500000)⟩, ⟨37, true, (82673/250000)⟩, ⟨28, true, (326141/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 51, [76, 75, 21], ⟨137, true, (336037/1000000)⟩⟩, ⟨.polynomial 52, [77, 18, 31], ⟨138, true, (332351/1000000)⟩⟩, ⟨.polynomial 53, [78, 76, 24], ⟨139, true, (48521/125000)⟩⟩, ⟨.polynomial 54, [19, 76, 66], ⟨389, true, (195001/500000)⟩⟩, ⟨.polynomial 55, [18, 74, 73], ⟨145, true, (30991/100000)⟩⟩, ⟨.polynomial 56, [75, 40, 25], ⟨149, true, (316453/1000000)⟩⟩, ⟨.polynomial 90, [75, 73, 27], ⟨156, true, (336037/1000000)⟩⟩, ⟨.polynomial 76, [38, 27, 70], ⟨189, true, (198087/500000)⟩⟩]
def state38 : List Endpoint := [⟨189, true, (198087/500000)⟩, ⟨156, true, (336037/1000000)⟩, ⟨149, true, (316453/1000000)⟩, ⟨145, true, (30991/100000)⟩, ⟨389, true, (195001/500000)⟩, ⟨139, true, (48521/125000)⟩, ⟨138, true, (332351/1000000)⟩, ⟨137, true, (336037/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 57, [18, 72, 71], ⟨689, true, (16881/50000)⟩⟩, ⟨.polynomial 3, [104, 89, 16, 45, 63], ⟨29, true, (44599/250000)⟩⟩, ⟨.polynomial 77, [97, 94, 13, 48, 62], ⟨234, true, (2641/20000)⟩⟩, ⟨.polynomial 58, [48, 9, 89, 88, 36], ⟨358, true, (2483/15625)⟩⟩, ⟨.polynomial 59, [40, 84, 17, 90, 56], ⟨48, true, (3256/15625)⟩⟩, ⟨.polynomial 60, [2, 85, 15, 91, 57], ⟨248, true, (79439/500000)⟩⟩, ⟨.polynomial 6, [93, 86, 92, 9, 58], ⟨148, true, (44641/200000)⟩⟩, ⟨.polynomial 61, [93, 86, 41, 87, 59], ⟨489, true, (37301/250000)⟩⟩]
def state39 : List Endpoint := [⟨489, true, (37301/250000)⟩, ⟨148, true, (44641/200000)⟩, ⟨248, true, (79439/500000)⟩, ⟨48, true, (3256/15625)⟩, ⟨358, true, (2483/15625)⟩, ⟨234, true, (2641/20000)⟩, ⟨29, true, (44599/250000)⟩, ⟨689, true, (16881/50000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 62, [93, 88, 4, 11, 61], ⟨345, true, (27449/200000)⟩⟩, ⟨.polynomial 63, [5, 88, 56, 89, 61], ⟨589, true, (146489/1000000)⟩⟩, ⟨.polynomial 8, [113, 12, 109, 104, 71], ⟨14, true, (159/1250)⟩⟩, ⟨.polynomial 78, [114, 11, 110, 46, 72], ⟨18, true, (15903/125000)⟩⟩, ⟨.polynomial 79, [108, 83, 20, 93, 69], ⟨279, true, (36739/250000)⟩⟩, ⟨.polynomial 80, [11, 13, 112, 101, 78], ⟨129, true, (15459/100000)⟩⟩, ⟨.polynomial 64, [106, 85, 1, 6, 74], ⟨479, true, (98673/1000000)⟩⟩, ⟨.polynomial 89, [9, 57, 7, 35, 107, 113, 75], ⟨46, true, (133441/1000000)⟩⟩]
def state40 : List Endpoint := [⟨46, true, (133441/1000000)⟩, ⟨479, true, (98673/1000000)⟩, ⟨129, true, (15459/100000)⟩, ⟨279, true, (36739/250000)⟩, ⟨18, true, (15903/125000)⟩, ⟨14, true, (159/1250)⟩, ⟨589, true, (146489/1000000)⟩, ⟨345, true, (27449/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 81, [16, 36, 104, 43, 2, 114, 78], ⟨69, true, (52503/250000)⟩⟩, ⟨.polynomial 66, [97, 31, 13, 57, 103, 117, 69], ⟨78, true, (188347/1000000)⟩⟩, ⟨.polynomial 17, [17, 28, 8, 111, 92, 12, 81], ⟨568, true, (10833/50000)⟩⟩, ⟨.polynomial 82, [104, 39, 70, 116, 69, 110, 87], ⟨126, true, (25073/200000)⟩⟩, ⟨.polynomial 67, [100, 117, 16, 113, 106, 111, 72], ⟨268, true, (52413/500000)⟩⟩, ⟨.polynomial 83, [15, 103, 13, 118, 113, 46, 81], ⟨346, true, (130821/1000000)⟩⟩, ⟨.polynomial 68, [124, 100, 73, 59, 72, 44, 54], ⟨47, true, (116147/1000000)⟩⟩, ⟨.polynomial 69, [17, 96, 15, 113, 111, 45, 86], ⟨578, true, (130827/1000000)⟩⟩]
def state41 : List Endpoint := [⟨578, true, (130827/1000000)⟩, ⟨47, true, (116147/1000000)⟩, ⟨346, true, (130821/1000000)⟩, ⟨268, true, (52413/500000)⟩, ⟨126, true, (25073/200000)⟩, ⟨568, true, (10833/50000)⟩, ⟨78, true, (188347/1000000)⟩, ⟨69, true, (52503/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 70, [104, 31, 20, 102, 110, 101, 76], ⟨178, true, (17869/100000)⟩⟩, ⟨.polynomial 22, [110, 123, 76, 50, 75, 6, 93], ⟨168, true, (11609/100000)⟩⟩, ⟨.polynomial 91, [128, 54, 77, 107, 76, 99, 58], ⟨79, true, (24807/200000)⟩⟩, ⟨.polynomial 71, [24, 98, 36, 31, 123, 19, 87], ⟨347, true, (105673/500000)⟩⟩, ⟨.polynomial 72, [48, 126, 7], ⟨28, true, (81643/250000)⟩⟩, ⟨.polynomial 84, [130, 13, 7], ⟨34, true, (178631/500000)⟩⟩, ⟨.polynomial 92, [12, 3, 101], ⟨89, true, (202691/500000)⟩⟩, ⟨.polynomial 27, [121, 18, 104], ⟨259, true, (83239/250000)⟩⟩]
def state42 : List Endpoint := [⟨259, true, (83239/250000)⟩, ⟨89, true, (202691/500000)⟩, ⟨34, true, (178631/500000)⟩, ⟨28, true, (81643/250000)⟩, ⟨347, true, (105673/500000)⟩, ⟨79, true, (24807/200000)⟩, ⟨168, true, (11609/100000)⟩, ⟨178, true, (17869/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨259, true, (83239/250000)⟩, ⟨89, true, (202691/500000)⟩, ⟨34, true, (178631/500000)⟩, ⟨28, true, (81643/250000)⟩, ⟨347, true, (105673/500000)⟩, ⟨168, true, (11609/100000)⟩, ⟨178, true, (17869/100000)⟩, ⟨578, true, (130827/1000000)⟩, ⟨47, true, (116147/1000000)⟩, ⟨268, true, (52413/500000)⟩, ⟨126, true, (25073/200000)⟩, ⟨78, true, (188347/1000000)⟩, ⟨69, true, (52503/250000)⟩, ⟨479, true, (98673/1000000)⟩, ⟨129, true, (15459/100000)⟩, ⟨279, true, (36739/250000)⟩, ⟨18, true, (15903/125000)⟩, ⟨14, true, (159/1250)⟩, ⟨345, true, (27449/200000)⟩, ⟨489, true, (37301/250000)⟩, ⟨148, true, (44641/200000)⟩, ⟨248, true, (79439/500000)⟩, ⟨48, true, (3256/15625)⟩, ⟨689, true, (16881/50000)⟩, ⟨156, true, (336037/1000000)⟩, ⟨145, true, (30991/100000)⟩, ⟨389, true, (195001/500000)⟩, ⟨139, true, (48521/125000)⟩, ⟨137, true, (336037/1000000)⟩, ⟨247, true, (67331/200000)⟩, ⟨245, true, (39071/100000)⟩, ⟨56, true, (82673/250000)⟩, ⟨25, true, (196251/500000)⟩, ⟨678, true, (7581/50000)⟩, ⟨17, true, (1993/20000)⟩, ⟨26, true, (64373/500000)⟩, ⟨27, true, (103251/500000)⟩, ⟨456, true, (20471/100000)⟩, ⟨368, true, (123903/1000000)⟩, ⟨179, true, (25073/200000)⟩, ⟨467, true, (30131/200000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 31, 33, 35, 36, 37, 39, 41, 42, 44, 48, 50, 51, 52, 53, 55, 57, 60, 63, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 85, [10, 9, 5], ⟨128, true, (346281/1000000)⟩⟩, ⟨.polynomial 86, [84, 10, 34], ⟨278, true, (174723/500000)⟩⟩, ⟨.polynomial 73, [6, 77, 15], ⟨349, true, (403019/1000000)⟩⟩, ⟨.polynomial 87, [43, 16, 69], ⟨469, true, (42791/125000)⟩⟩, ⟨.polynomial 74, [10, 43, 69], ⟨189, true, (79411/200000)⟩⟩, ⟨.polynomial 35, [30], ⟨134, false, (69009/100000)⟩⟩, ⟨.polynomial 36, [24], ⟨135, false, (172551/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [71, 91, 101, 43, 29, 28, 81], ⟨478, true, (11743/100000)⟩⟩]
def state43 : List Endpoint := [⟨478, true, (11743/100000)⟩, ⟨135, false, (172551/200000)⟩, ⟨134, false, (69009/100000)⟩, ⟨189, true, (79411/200000)⟩, ⟨469, true, (42791/125000)⟩, ⟨349, true, (403019/1000000)⟩, ⟨278, true, (174723/500000)⟩, ⟨128, true, (346281/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [71, 17, 100, 43, 16, 37, 0], ⟨467, true, (152109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 51, 40, 104, 102, 36, 79], ⟨169, true, (102397/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [71, 48, 102, 105, 44, 38, 16], ⟨167, true, (150633/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [71, 18, 22, 105, 104, 81, 6], ⟨179, true, (125503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 49, 97, 99, 109, 29, 57], ⟨16, true, (99791/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [71, 50, 98, 100, 99, 13], ⟨269, true, (141453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [71, 10, 0, 101, 103, 94, 40], ⟨368, true, (124519/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 28, 30, 44, 104, 95, 41], ⟨378, true, (2071/10000)⟩⟩]
def state44 : List Endpoint := [⟨378, true, (2071/10000)⟩, ⟨368, true, (124519/1000000)⟩, ⟨269, true, (141453/1000000)⟩, ⟨16, true, (99791/1000000)⟩, ⟨179, true, (125503/1000000)⟩, ⟨167, true, (150633/1000000)⟩, ⟨169, true, (102397/500000)⟩, ⟨467, true, (152109/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [70, 39, 2, 25, 46, 90, 89], ⟨456, true, (2077/10000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [71, 82, 32, 15, 47, 91, 90], ⟨457, true, (24919/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 42, 96, 60, 64, 67], ⟨456, false, (408493/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 90, 47, 62, 117, 51, 116], ⟨27, true, (209653/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [73, 25, 5, 98, 118, 117, 23], ⟨26, true, (128867/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [73, 11, 97, 99, 101, 41, 40], ⟨468, true, (29531/250000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [72, 87, 97, 6, 66, 38, 115], ⟨17, true, (49897/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [71, 11, 36, 95, 45, 39, 24], ⟨78, true, (189873/1000000)⟩⟩]
def state45 : List Endpoint := [⟨78, true, (189873/1000000)⟩, ⟨17, true, (49897/500000)⟩, ⟨468, true, (29531/250000)⟩, ⟨26, true, (128867/1000000)⟩, ⟨27, true, (209653/1000000)⟩, ⟨456, false, (408493/1000000)⟩, ⟨457, true, (24919/200000)⟩, ⟨456, true, (2077/10000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [72, 12, 37, 96, 2, 29, 47], ⟨678, true, (38083/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [72, 31, 32, 96, 56, 12, 117], ⟨67, true, (145299/1000000)⟩⟩, ⟨.polynomial 39, [6, 120, 110], ⟨25, true, (395653/1000000)⟩⟩, ⟨.polynomial 40, [6, 119, 36], ⟨28, true, (326693/1000000)⟩⟩, ⟨.polynomial 43, [36, 122, 10], ⟨45, true, (166871/500000)⟩⟩, ⟨.polynomial 44, [123, 3, 98], ⟨56, true, (331299/1000000)⟩⟩, ⟨.polynomial 46, [121, 16, 106], ⟨239, true, (327453/1000000)⟩⟩, ⟨.polynomial 47, [118, 116, 14], ⟨245, true, (3937/10000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (3937/10000)⟩, ⟨239, true, (327453/1000000)⟩, ⟨56, true, (331299/1000000)⟩, ⟨45, true, (166871/500000)⟩, ⟨28, true, (326693/1000000)⟩, ⟨25, true, (395653/1000000)⟩, ⟨67, true, (145299/1000000)⟩, ⟨678, true, (38083/250000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨245, true, (3937/10000)⟩, ⟨239, true, (327453/1000000)⟩, ⟨56, true, (331299/1000000)⟩, ⟨45, true, (166871/500000)⟩, ⟨28, true, (326693/1000000)⟩, ⟨25, true, (395653/1000000)⟩, ⟨678, true, (38083/250000)⟩, ⟨78, true, (189873/1000000)⟩, ⟨17, true, (49897/500000)⟩, ⟨26, true, (128867/1000000)⟩, ⟨27, true, (209653/1000000)⟩, ⟨456, false, (408493/1000000)⟩, ⟨457, true, (24919/200000)⟩, ⟨456, true, (2077/10000)⟩, ⟨378, true, (2071/10000)⟩, ⟨368, true, (124519/1000000)⟩, ⟨16, true, (99791/1000000)⟩, ⟨179, true, (125503/1000000)⟩, ⟨167, true, (150633/1000000)⟩, ⟨169, true, (102397/500000)⟩, ⟨467, true, (152109/1000000)⟩, ⟨135, false, (172551/200000)⟩, ⟨134, false, (69009/100000)⟩, ⟨349, true, (403019/1000000)⟩, ⟨128, true, (346281/1000000)⟩, ⟨34, true, (178631/500000)⟩, ⟨347, true, (105673/500000)⟩, ⟨168, true, (11609/100000)⟩, ⟨178, true, (17869/100000)⟩, ⟨268, true, (52413/500000)⟩, ⟨69, true, (52503/250000)⟩, ⟨479, true, (98673/1000000)⟩, ⟨129, true, (15459/100000)⟩, ⟨345, true, (27449/200000)⟩, ⟨248, true, (79439/500000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 29, 31, 34, 36, 37, 38, 41, 44, 45, 46, 50, 53, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 48, [81, 77, 20], ⟨247, true, (338109/1000000)⟩⟩, ⟨.polynomial 75, [78, 30, 7], ⟨278, true, (175079/500000)⟩⟩, ⟨.polynomial 51, [74, 73, 20], ⟨137, true, (336633/1000000)⟩⟩, ⟨.polynomial 52, [75, 18, 30], ⟨138, true, (333609/1000000)⟩⟩, ⟨.polynomial 53, [76, 74, 23], ⟨139, true, (195397/500000)⟩⟩, ⟨.polynomial 54, [19, 74, 64], ⟨389, true, (3931/10000)⟩⟩, ⟨.polynomial 55, [18, 72, 71], ⟨145, true, (62119/200000)⟩⟩, ⟨.polynomial 56, [73, 38, 24], ⟨149, true, (39647/125000)⟩⟩]
def state47 : List Endpoint := [⟨149, true, (39647/125000)⟩, ⟨145, true, (62119/200000)⟩, ⟨389, true, (3931/10000)⟩, ⟨139, true, (195397/500000)⟩, ⟨138, true, (333609/1000000)⟩, ⟨137, true, (336633/1000000)⟩, ⟨278, true, (175079/500000)⟩, ⟨247, true, (338109/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 93, [28, 39, 68], ⟨469, true, (171891/500000)⟩⟩, ⟨.polynomial 90, [74, 72, 27], ⟨156, true, (336633/1000000)⟩⟩, ⟨.polynomial 76, [38, 27, 69], ⟨189, true, (397193/1000000)⟩⟩, ⟨.polynomial 57, [17, 71, 70], ⟨689, true, (84583/250000)⟩⟩, ⟨.polynomial 3, [103, 88, 16, 44, 62], ⟨29, true, (44871/250000)⟩⟩, ⟨.polynomial 77, [96, 93, 14, 47, 61], ⟨234, true, (6651/50000)⟩⟩, ⟨.polynomial 58, [47, 10, 88, 87, 36], ⟨358, true, (1279/8000)⟩⟩, ⟨.polynomial 59, [40, 83, 18, 89, 55], ⟨48, true, (210011/1000000)⟩⟩]
def state48 : List Endpoint := [⟨48, true, (210011/1000000)⟩, ⟨358, true, (1279/8000)⟩, ⟨234, true, (6651/50000)⟩, ⟨29, true, (44871/250000)⟩, ⟨689, true, (84583/250000)⟩, ⟨189, true, (397193/1000000)⟩, ⟨156, true, (336633/1000000)⟩, ⟨469, true, (171891/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 60, [2, 84, 16, 90, 56], ⟨248, true, (160081/1000000)⟩⟩, ⟨.polynomial 6, [92, 85, 91, 10, 57], ⟨148, true, (223413/1000000)⟩⟩, ⟨.polynomial 61, [92, 85, 41, 86, 58], ⟨489, true, (603/4000)⟩⟩, ⟨.polynomial 62, [92, 87, 4, 12, 60], ⟨345, true, (137737/1000000)⟩⟩, ⟨.polynomial 63, [5, 87, 55, 88, 60], ⟨589, true, (146781/1000000)⟩⟩, ⟨.polynomial 8, [112, 13, 108, 103, 70], ⟨14, true, (5093/40000)⟩⟩, ⟨.polynomial 78, [113, 11, 109, 46, 71], ⟨18, true, (7977/62500)⟩⟩, ⟨.polynomial 94, [104, 85, 102, 14, 34], ⟨269, true, (70893/500000)⟩⟩]
def state49 : List Endpoint := [⟨269, true, (70893/500000)⟩, ⟨18, true, (7977/62500)⟩, ⟨14, true, (5093/40000)⟩, ⟨589, true, (146781/1000000)⟩, ⟨345, true, (137737/1000000)⟩, ⟨489, true, (603/4000)⟩, ⟨148, true, (223413/1000000)⟩, ⟨248, true, (160081/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 79, [108, 83, 22, 93, 69], ⟨279, true, (18403/125000)⟩⟩, ⟨.polynomial 80, [12, 14, 112, 101, 78], ⟨129, true, (38823/250000)⟩⟩, ⟨.polynomial 64, [106, 85, 1, 7, 74], ⟨479, true, (49489/500000)⟩⟩, ⟨.polynomial 89, [10, 57, 8, 36, 107, 113, 75], ⟨46, true, (26837/200000)⟩⟩, ⟨.polynomial 81, [17, 37, 104, 44, 2, 114, 78], ⟨69, true, (3288/15625)⟩⟩, ⟨.polynomial 17, [17, 29, 8, 110, 91, 12, 80], ⟨568, true, (109273/500000)⟩⟩, ⟨.polynomial 82, [103, 39, 69, 115, 68, 109, 86], ⟨126, true, (125461/1000000)⟩⟩, ⟨.polynomial 67, [99, 116, 16, 112, 105, 110, 71], ⟨268, true, (52559/500000)⟩⟩]
def state50 : List Endpoint := [⟨268, true, (52559/500000)⟩, ⟨126, true, (125461/1000000)⟩, ⟨568, true, (109273/500000)⟩, ⟨69, true, (3288/15625)⟩, ⟨46, true, (26837/200000)⟩, ⟨479, true, (49489/500000)⟩, ⟨129, true, (38823/250000)⟩, ⟨279, true, (18403/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 83, [15, 102, 13, 117, 112, 47, 80], ⟨346, true, (131601/1000000)⟩⟩, ⟨.polynomial 68, [123, 99, 72, 59, 71, 45, 54], ⟨47, true, (23381/200000)⟩⟩, ⟨.polynomial 69, [17, 95, 15, 112, 110, 46, 85], ⟨578, true, (131661/1000000)⟩⟩, ⟨.polynomial 70, [103, 32, 20, 101, 109, 100, 75], ⟨178, true, (44791/250000)⟩⟩, ⟨.polynomial 22, [109, 122, 75, 51, 74, 6, 92], ⟨168, true, (291/2500)⟩⟩, ⟨.polynomial 91, [127, 54, 76, 106, 75, 98, 58], ⟨79, true, (124261/1000000)⟩⟩, ⟨.polynomial 71, [24, 97, 37, 32, 122, 19, 86], ⟨347, true, (213783/1000000)⟩⟩, ⟨.polynomial 72, [48, 125, 7], ⟨28, true, (65397/200000)⟩⟩]
def state51 : List Endpoint := [⟨28, true, (65397/200000)⟩, ⟨347, true, (213783/1000000)⟩, ⟨79, true, (124261/1000000)⟩, ⟨168, true, (291/2500)⟩, ⟨178, true, (44791/250000)⟩, ⟨578, true, (131661/1000000)⟩, ⟨47, true, (23381/200000)⟩, ⟨346, true, (131601/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨28, true, (65397/200000)⟩, ⟨347, true, (213783/1000000)⟩, ⟨79, true, (124261/1000000)⟩, ⟨168, true, (291/2500)⟩, ⟨178, true, (44791/250000)⟩, ⟨578, true, (131661/1000000)⟩, ⟨47, true, (23381/200000)⟩, ⟨346, true, (131601/1000000)⟩, ⟨268, true, (52559/500000)⟩, ⟨126, true, (125461/1000000)⟩, ⟨69, true, (3288/15625)⟩, ⟨46, true, (26837/200000)⟩, ⟨479, true, (49489/500000)⟩, ⟨129, true, (38823/250000)⟩, ⟨279, true, (18403/125000)⟩, ⟨269, true, (70893/500000)⟩, ⟨18, true, (7977/62500)⟩, ⟨14, true, (5093/40000)⟩, ⟨345, true, (137737/1000000)⟩, ⟨489, true, (603/4000)⟩, ⟨148, true, (223413/1000000)⟩, ⟨248, true, (160081/1000000)⟩, ⟨48, true, (210011/1000000)⟩, ⟨689, true, (84583/250000)⟩, ⟨156, true, (336633/1000000)⟩, ⟨145, true, (62119/200000)⟩, ⟨389, true, (3931/10000)⟩, ⟨139, true, (195397/500000)⟩, ⟨137, true, (336633/1000000)⟩, ⟨247, true, (338109/1000000)⟩, ⟨245, true, (3937/10000)⟩, ⟨56, true, (331299/1000000)⟩, ⟨25, true, (395653/1000000)⟩, ⟨678, true, (38083/250000)⟩, ⟨78, true, (189873/1000000)⟩, ⟨17, true, (49897/500000)⟩, ⟨26, true, (128867/1000000)⟩, ⟨27, true, (209653/1000000)⟩, ⟨456, true, (2077/10000)⟩, ⟨368, true, (124519/1000000)⟩, ⟨179, true, (125503/1000000)⟩, ⟨467, true, (152109/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 28, 30, 33, 34, 35, 37, 39, 40, 42, 45, 46, 47, 48, 49, 50, 53, 55, 57, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 84, [96, 11, 7], ⟨34, true, (179393/500000)⟩⟩, ⟨.polynomial 92, [35, 3, 67], ⟨89, true, (203567/500000)⟩⟩, ⟨.polynomial 95, [94, 17, 79], ⟨239, true, (163893/500000)⟩⟩, ⟨.polynomial 85, [12, 11, 6], ⟨128, true, (346979/1000000)⟩⟩, ⟨.polynomial 86, [88, 12, 37], ⟨278, true, (7009/20000)⟩⟩, ⟨.polynomial 73, [6, 81, 17], ⟨349, true, (405761/1000000)⟩⟩, ⟨.polynomial 87, [47, 18, 73], ⟨469, true, (344087/1000000)⟩⟩, ⟨.polynomial 74, [11, 47, 73], ⟨189, true, (397667/1000000)⟩⟩]
def state52 : List Endpoint := [⟨189, true, (397667/1000000)⟩, ⟨469, true, (344087/1000000)⟩, ⟨349, true, (405761/1000000)⟩, ⟨278, true, (7009/20000)⟩, ⟨128, true, (346979/1000000)⟩, ⟨239, true, (163893/500000)⟩, ⟨89, true, (203567/500000)⟩, ⟨34, true, (179393/500000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 35, [33], ⟨134, false, (137881/200000)⟩⟩, ⟨.polynomial 36, [27], ⟨135, false, (862263/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [75, 95, 105, 47, 32, 31, 85], ⟨478, true, (29453/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 19, 104, 47, 17, 40, 0], ⟨467, true, (2389/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [75, 55, 43, 108, 106, 39, 83], ⟨169, true, (51499/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [75, 52, 106, 109, 48, 41, 17], ⟨167, true, (18863/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [75, 19, 48, 109, 108, 85, 6], ⟨179, true, (125569/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [74, 53, 101, 103, 113, 32, 61], ⟨16, true, (99809/1000000)⟩⟩]
def state53 : List Endpoint := [⟨16, true, (99809/1000000)⟩, ⟨179, true, (125569/1000000)⟩, ⟨167, true, (18863/125000)⟩, ⟨169, true, (51499/250000)⟩, ⟨467, true, (2389/15625)⟩, ⟨478, true, (29453/250000)⟩, ⟨135, false, (862263/1000000)⟩, ⟨134, false, (137881/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [74, 9, 31, 104, 106, 97, 42], ⟨368, true, (7803/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [75, 29, 31, 46, 107, 98, 43], ⟨378, true, (52197/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [73, 41, 33, 26, 48, 93, 92], ⟨456, true, (26137/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [74, 85, 33, 14, 49, 94, 93], ⟨457, true, (7807/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 44, 99, 63, 67, 70], ⟨456, false, (408211/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 93, 49, 65, 120, 53, 119], ⟨27, true, (211157/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [76, 25, 5, 101, 121, 120, 22], ⟨26, true, (128931/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [76, 10, 100, 102, 104, 43, 42], ⟨468, true, (118361/1000000)⟩⟩]
def state54 : List Endpoint := [⟨468, true, (118361/1000000)⟩, ⟨26, true, (128931/1000000)⟩, ⟨27, true, (211157/1000000)⟩, ⟨456, false, (408211/1000000)⟩, ⟨457, true, (7807/62500)⟩, ⟨456, true, (26137/125000)⟩, ⟨378, true, (52197/250000)⟩, ⟨368, true, (7803/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [75, 90, 100, 6, 69, 40, 118], ⟨17, true, (99851/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [74, 10, 37, 98, 47, 41, 23], ⟨78, true, (95387/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [75, 11, 38, 99, 2, 29, 49], ⟨678, true, (38173/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [75, 31, 32, 99, 58, 11, 120], ⟨67, true, (18197/125000)⟩⟩, ⟨.polynomial 39, [6, 123, 113], ⟨25, true, (397157/1000000)⟩⟩, ⟨.polynomial 40, [6, 122, 37], ⟨28, true, (327049/1000000)⟩⟩, ⟨.polynomial 43, [36, 125, 10], ⟨45, true, (334817/1000000)⟩⟩, ⟨.polynomial 44, [126, 3, 101], ⟨56, true, (41447/125000)⟩⟩]
def state55 : List Endpoint := [⟨56, true, (41447/125000)⟩, ⟨45, true, (334817/1000000)⟩, ⟨28, true, (327049/1000000)⟩, ⟨25, true, (397157/1000000)⟩, ⟨67, true, (18197/125000)⟩, ⟨678, true, (38173/250000)⟩, ⟨78, true, (95387/500000)⟩, ⟨17, true, (99851/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨56, true, (41447/125000)⟩, ⟨45, true, (334817/1000000)⟩, ⟨28, true, (327049/1000000)⟩, ⟨25, true, (397157/1000000)⟩, ⟨678, true, (38173/250000)⟩, ⟨78, true, (95387/500000)⟩, ⟨17, true, (99851/1000000)⟩, ⟨26, true, (128931/1000000)⟩, ⟨27, true, (211157/1000000)⟩, ⟨456, false, (408211/1000000)⟩, ⟨457, true, (7807/62500)⟩, ⟨456, true, (26137/125000)⟩, ⟨378, true, (52197/250000)⟩, ⟨368, true, (7803/62500)⟩, ⟨16, true, (99809/1000000)⟩, ⟨179, true, (125569/1000000)⟩, ⟨167, true, (18863/125000)⟩, ⟨169, true, (51499/250000)⟩, ⟨467, true, (2389/15625)⟩, ⟨135, false, (862263/1000000)⟩, ⟨134, false, (137881/200000)⟩, ⟨349, true, (405761/1000000)⟩, ⟨128, true, (346979/1000000)⟩, ⟨239, true, (163893/500000)⟩, ⟨34, true, (179393/500000)⟩, ⟨347, true, (213783/1000000)⟩, ⟨168, true, (291/2500)⟩, ⟨178, true, (44791/250000)⟩, ⟨268, true, (52559/500000)⟩, ⟨69, true, (3288/15625)⟩, ⟨479, true, (49489/500000)⟩, ⟨129, true, (38823/250000)⟩, ⟨345, true, (137737/1000000)⟩, ⟨248, true, (160081/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨128, false, (3525366131797/5500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨89, false, (437343142511/500000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 28, 29, 31, 33, 35, 36, 40, 42, 44, 45, 50, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 47, [80, 78, 11], ⟨245, true, (49387/125000)⟩⟩, ⟨.polynomial 48, [81, 77, 19], ⟨247, true, (21181/62500)⟩⟩, ⟨.polynomial 75, [78, 30, 6], ⟨278, true, (35081/100000)⟩⟩, ⟨.polynomial 51, [74, 73, 19], ⟨137, true, (42113/125000)⟩⟩, ⟨.polynomial 52, [75, 17, 30], ⟨138, true, (41781/125000)⟩⟩, ⟨.polynomial 53, [76, 74, 22], ⟨139, true, (97999/250000)⟩⟩, ⟨.polynomial 54, [18, 74, 64], ⟨389, true, (98697/250000)⟩⟩, ⟨.polynomial 55, [17, 72, 71], ⟨145, true, (4858/15625)⟩⟩]
def state56 : List Endpoint := [⟨145, true, (4858/15625)⟩, ⟨389, true, (98697/250000)⟩, ⟨139, true, (97999/250000)⟩, ⟨138, true, (41781/125000)⟩, ⟨137, true, (42113/125000)⟩, ⟨278, true, (35081/100000)⟩, ⟨247, true, (21181/62500)⟩, ⟨245, true, (49387/125000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 56, [73, 38, 23], ⟨149, true, (317547/1000000)⟩⟩, ⟨.polynomial 93, [27, 39, 68], ⟨469, true, (172437/500000)⟩⟩, ⟨.polynomial 90, [74, 72, 26], ⟨156, true, (42113/125000)⟩⟩, ⟨.polynomial 76, [38, 26, 69], ⟨189, true, (397733/1000000)⟩⟩, ⟨.polynomial 57, [16, 71, 70], ⟨689, true, (84673/250000)⟩⟩, ⟨.polynomial 3, [103, 88, 15, 44, 62], ⟨29, true, (22491/125000)⟩⟩, ⟨.polynomial 77, [96, 93, 37, 47, 61], ⟨234, true, (13353/100000)⟩⟩, ⟨.polynomial 58, [47, 10, 88, 87, 35], ⟨358, true, (160399/1000000)⟩⟩]
def state57 : List Endpoint := [⟨358, true, (160399/1000000)⟩, ⟨234, true, (13353/100000)⟩, ⟨29, true, (22491/125000)⟩, ⟨689, true, (84673/250000)⟩, ⟨189, true, (397733/1000000)⟩, ⟨156, true, (42113/125000)⟩, ⟨469, true, (172437/500000)⟩, ⟨149, true, (317547/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 59, [40, 83, 17, 89, 55], ⟨48, true, (527/2500)⟩⟩, ⟨.polynomial 60, [2, 84, 16, 90, 56], ⟨248, true, (8033/50000)⟩⟩, ⟨.polynomial 6, [92, 85, 91, 10, 57], ⟨148, true, (223509/1000000)⟩⟩, ⟨.polynomial 61, [92, 85, 40, 86, 58], ⟨489, true, (4737/31250)⟩⟩, ⟨.polynomial 62, [92, 87, 4, 12, 60], ⟨345, true, (68997/500000)⟩⟩, ⟨.polynomial 63, [5, 87, 55, 88, 60], ⟨589, true, (146941/1000000)⟩⟩, ⟨.polynomial 8, [112, 13, 108, 103, 70], ⟨14, true, (31847/250000)⟩⟩, ⟨.polynomial 78, [113, 11, 109, 45, 71], ⟨18, true, (25569/200000)⟩⟩]
def state58 : List Endpoint := [⟨18, true, (25569/200000)⟩, ⟨14, true, (31847/250000)⟩, ⟨589, true, (146941/1000000)⟩, ⟨345, true, (68997/500000)⟩, ⟨489, true, (4737/31250)⟩, ⟨148, true, (223509/1000000)⟩, ⟨248, true, (8033/50000)⟩, ⟨48, true, (527/2500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 94, [104, 85, 102, 14, 33], ⟨269, true, (142133/1000000)⟩⟩, ⟨.polynomial 79, [108, 83, 22, 93, 69], ⟨279, true, (9211/62500)⟩⟩, ⟨.polynomial 80, [12, 14, 112, 101, 78], ⟨129, true, (38901/250000)⟩⟩, ⟨.polynomial 64, [106, 85, 1, 7, 74], ⟨479, true, (19829/200000)⟩⟩, ⟨.polynomial 89, [10, 57, 8, 35, 107, 113, 75], ⟨46, true, (67267/500000)⟩⟩, ⟨.polynomial 81, [17, 36, 104, 43, 2, 114, 78], ⟨69, true, (42129/200000)⟩⟩, ⟨.polynomial 17, [17, 29, 8, 110, 91, 12, 80], ⟨568, true, (219449/1000000)⟩⟩, ⟨.polynomial 82, [103, 38, 69, 115, 68, 109, 86], ⟨126, true, (15689/125000)⟩⟩]
def state59 : List Endpoint := [⟨126, true, (15689/125000)⟩, ⟨568, true, (219449/1000000)⟩, ⟨69, true, (42129/200000)⟩, ⟨46, true, (67267/500000)⟩, ⟨479, true, (19829/200000)⟩, ⟨129, true, (38901/250000)⟩, ⟨279, true, (9211/62500)⟩, ⟨269, true, (142133/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 67, [99, 116, 16, 112, 105, 110, 71], ⟨268, true, (52639/500000)⟩⟩, ⟨.polynomial 83, [15, 102, 13, 117, 112, 46, 80], ⟨346, true, (132011/1000000)⟩⟩, ⟨.polynomial 68, [123, 99, 72, 59, 71, 44, 53], ⟨47, true, (117317/1000000)⟩⟩, ⟨.polynomial 69, [17, 95, 15, 112, 110, 45, 85], ⟨578, true, (66031/500000)⟩⟩, ⟨.polynomial 70, [103, 32, 20, 101, 109, 100, 75], ⟨178, true, (35881/200000)⟩⟩, ⟨.polynomial 22, [109, 122, 75, 50, 74, 6, 92], ⟨168, true, (14569/125000)⟩⟩, ⟨.polynomial 91, [127, 53, 76, 106, 75, 98, 57], ⟨79, true, (24877/200000)⟩⟩, ⟨.polynomial 71, [24, 97, 37, 32, 122, 19, 86], ⟨347, true, (215109/1000000)⟩⟩]
def state60 : List Endpoint := [⟨347, true, (215109/1000000)⟩, ⟨79, true, (24877/200000)⟩, ⟨168, true, (14569/125000)⟩, ⟨178, true, (35881/200000)⟩, ⟨578, true, (66031/500000)⟩, ⟨47, true, (117317/1000000)⟩, ⟨346, true, (132011/1000000)⟩, ⟨268, true, (52639/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨347, true, (215109/1000000)⟩, ⟨79, true, (24877/200000)⟩, ⟨168, true, (14569/125000)⟩, ⟨178, true, (35881/200000)⟩, ⟨578, true, (66031/500000)⟩, ⟨47, true, (117317/1000000)⟩, ⟨346, true, (132011/1000000)⟩, ⟨268, true, (52639/500000)⟩, ⟨126, true, (15689/125000)⟩, ⟨69, true, (42129/200000)⟩, ⟨46, true, (67267/500000)⟩, ⟨479, true, (19829/200000)⟩, ⟨279, true, (9211/62500)⟩, ⟨269, true, (142133/1000000)⟩, ⟨18, true, (25569/200000)⟩, ⟨14, true, (31847/250000)⟩, ⟨345, true, (68997/500000)⟩, ⟨489, true, (4737/31250)⟩, ⟨148, true, (223509/1000000)⟩, ⟨248, true, (8033/50000)⟩, ⟨48, true, (527/2500)⟩, ⟨689, true, (84673/250000)⟩, ⟨156, true, (42113/125000)⟩, ⟨145, true, (4858/15625)⟩, ⟨389, true, (98697/250000)⟩, ⟨139, true, (97999/250000)⟩, ⟨137, true, (42113/125000)⟩, ⟨247, true, (21181/62500)⟩, ⟨245, true, (49387/125000)⟩, ⟨56, true, (41447/125000)⟩, ⟨25, true, (397157/1000000)⟩, ⟨678, true, (38173/250000)⟩, ⟨78, true, (95387/500000)⟩, ⟨17, true, (99851/1000000)⟩, ⟨26, true, (128931/1000000)⟩, ⟨27, true, (211157/1000000)⟩, ⟨456, true, (26137/125000)⟩, ⟨368, true, (7803/62500)⟩, ⟨179, true, (125569/1000000)⟩, ⟨467, true, (2389/15625)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 27, 29, 32, 33, 34, 36, 38, 39, 40, 43, 44, 45, 46, 47, 48, 51, 53, 55, 58, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 72, [34, 89, 7], ⟨28, true, (327209/1000000)⟩⟩, ⟨.polynomial 84, [93, 11, 7], ⟨34, true, (71909/200000)⟩⟩, ⟨.polynomial 92, [34, 3, 64], ⟨89, true, (408159/1000000)⟩⟩, ⟨.polynomial 95, [91, 16, 76], ⟨239, true, (328133/1000000)⟩⟩, ⟨.polynomial 85, [12, 11, 6], ⟨128, true, (173671/500000)⟩⟩, ⟨.polynomial 86, [85, 12, 36], ⟨278, true, (35097/100000)⟩⟩, ⟨.polynomial 73, [6, 78, 17], ⟨349, true, (203627/500000)⟩⟩, ⟨.polynomial 87, [46, 18, 70], ⟨469, true, (345041/1000000)⟩⟩]
def state61 : List Endpoint := [⟨469, true, (345041/1000000)⟩, ⟨349, true, (203627/500000)⟩, ⟨278, true, (35097/100000)⟩, ⟨128, true, (173671/500000)⟩, ⟨239, true, (328133/1000000)⟩, ⟨89, true, (408159/1000000)⟩, ⟨34, true, (71909/200000)⟩, ⟨28, true, (327209/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 74, [11, 46, 70], ⟨189, true, (198987/500000)⟩⟩, ⟨.polynomial 35, [32], ⟨134, false, (10767/15625)⟩⟩, ⟨.polynomial 36, [26], ⟨135, false, (431003/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [72, 92, 102, 46, 31, 30, 82], ⟨478, true, (29499/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [72, 19, 101, 46, 17, 39, 0], ⟨467, true, (153317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 54, 42, 105, 103, 38, 80], ⟨169, true, (206547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [72, 51, 103, 106, 47, 40, 17], ⟨167, true, (6041/40000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [72, 19, 47, 106, 105, 82, 6], ⟨179, true, (125601/1000000)⟩⟩]
def state62 : List Endpoint := [⟨179, true, (125601/1000000)⟩, ⟨167, true, (6041/40000)⟩, ⟨169, true, (206547/1000000)⟩, ⟨467, true, (153317/1000000)⟩, ⟨478, true, (29499/250000)⟩, ⟨135, false, (431003/500000)⟩, ⟨134, false, (10767/15625)⟩, ⟨189, true, (198987/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [72, 52, 98, 100, 110, 31, 60], ⟨16, true, (99817/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [72, 9, 30, 101, 103, 94, 41], ⟨368, true, (125027/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [73, 29, 30, 45, 104, 95, 42], ⟨378, true, (20971/100000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 40, 32, 26, 47, 90, 89], ⟨456, true, (209759/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [73, 82, 32, 14, 48, 91, 90], ⟨457, true, (6253/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 43, 96, 62, 66, 69], ⟨456, false, (408077/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 90, 48, 64, 117, 52, 116], ⟨27, true, (339/1600)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [75, 25, 5, 98, 118, 117, 22], ⟨26, true, (25793/200000)⟩⟩]
def state63 : List Endpoint := [⟨26, true, (25793/200000)⟩, ⟨27, true, (339/1600)⟩, ⟨456, false, (408077/1000000)⟩, ⟨457, true, (6253/50000)⟩, ⟨456, true, (209759/1000000)⟩, ⟨378, true, (20971/100000)⟩, ⟨368, true, (125027/1000000)⟩, ⟨16, true, (99817/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [75, 10, 97, 99, 101, 42, 41], ⟨468, true, (59243/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,1, true⟩, [74, 87, 97, 6, 68, 39, 115], ⟨17, true, (2497/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [73, 10, 37, 95, 46, 40, 23], ⟨78, true, (11953/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [74, 11, 38, 96, 2, 29, 48], ⟨678, true, (19109/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [74, 31, 32, 96, 57, 11, 117], ⟨67, true, (145709/1000000)⟩⟩, ⟨.polynomial 39, [6, 120, 110], ⟨25, true, (3183/8000)⟩⟩, ⟨.polynomial 43, [35, 121, 9], ⟨45, true, (335377/1000000)⟩⟩, ⟨.polynomial 44, [122, 2, 97], ⟨56, true, (331709/1000000)⟩⟩]
def state64 : List Endpoint := [⟨56, true, (331709/1000000)⟩, ⟨45, true, (335377/1000000)⟩, ⟨25, true, (3183/8000)⟩, ⟨67, true, (145709/1000000)⟩, ⟨678, true, (19109/125000)⟩, ⟨78, true, (11953/62500)⟩, ⟨17, true, (2497/25000)⟩, ⟨468, true, (59243/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨56, true, (331709/1000000)⟩, ⟨45, true, (335377/1000000)⟩, ⟨25, true, (3183/8000)⟩, ⟨678, true, (19109/125000)⟩, ⟨78, true, (11953/62500)⟩, ⟨17, true, (2497/25000)⟩, ⟨26, true, (25793/200000)⟩, ⟨27, true, (339/1600)⟩, ⟨456, false, (408077/1000000)⟩, ⟨457, true, (6253/50000)⟩, ⟨456, true, (209759/1000000)⟩, ⟨378, true, (20971/100000)⟩, ⟨368, true, (125027/1000000)⟩, ⟨179, true, (125601/1000000)⟩, ⟨167, true, (6041/40000)⟩, ⟨169, true, (206547/1000000)⟩, ⟨467, true, (153317/1000000)⟩, ⟨135, false, (431003/500000)⟩, ⟨134, false, (10767/15625)⟩, ⟨349, true, (203627/500000)⟩, ⟨128, true, (173671/500000)⟩, ⟨239, true, (328133/1000000)⟩, ⟨34, true, (71909/200000)⟩, ⟨347, true, (215109/1000000)⟩, ⟨168, true, (14569/125000)⟩, ⟨178, true, (35881/200000)⟩, ⟨268, true, (52639/500000)⟩, ⟨69, true, (42129/200000)⟩, ⟨479, true, (19829/200000)⟩, ⟨345, true, (68997/500000)⟩, ⟨248, true, (8033/50000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 25, 27, 28, 30, 32, 34, 35, 39, 41, 43, 48, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 47, [74, 72, 10], ⟨245, true, (395759/1000000)⟩⟩, ⟨.polynomial 48, [75, 71, 17], ⟨247, true, (339317/1000000)⟩⟩, ⟨.polynomial 75, [72, 28, 5], ⟨278, true, (7023/20000)⟩⟩, ⟨.polynomial 51, [68, 67, 17], ⟨137, true, (13481/40000)⟩⟩, ⟨.polynomial 52, [69, 16, 28], ⟨138, true, (334579/1000000)⟩⟩, ⟨.polynomial 53, [70, 68, 20], ⟨139, true, (392547/1000000)⟩⟩, ⟨.polynomial 54, [17, 68, 58], ⟨389, true, (39571/100000)⟩⟩, ⟨.polynomial 55, [16, 66, 65], ⟨145, true, (15553/50000)⟩⟩]
def state65 : List Endpoint := [⟨145, true, (15553/50000)⟩, ⟨389, true, (39571/100000)⟩, ⟨139, true, (392547/1000000)⟩, ⟨138, true, (334579/1000000)⟩, ⟨137, true, (13481/40000)⟩, ⟨278, true, (7023/20000)⟩, ⟨247, true, (339317/1000000)⟩, ⟨245, true, (395759/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 56, [67, 36, 21], ⟨149, true, (158873/500000)⟩⟩, ⟨.polynomial 93, [25, 37, 62], ⟨469, true, (172731/500000)⟩⟩, ⟨.polynomial 90, [68, 66, 24], ⟨156, true, (13481/40000)⟩⟩, ⟨.polynomial 76, [36, 24, 63], ⟨189, true, (199003/500000)⟩⟩, ⟨.polynomial 57, [15, 65, 64], ⟨689, true, (42359/125000)⟩⟩, ⟨.polynomial 77, [89, 86, 34, 43, 56], ⟨234, true, (133811/1000000)⟩⟩, ⟨.polynomial 58, [43, 9, 81, 80, 32], ⟨358, true, (20083/125000)⟩⟩, ⟨.polynomial 59, [37, 76, 16, 82, 51], ⟨48, true, (211201/1000000)⟩⟩]
def state66 : List Endpoint := [⟨48, true, (211201/1000000)⟩, ⟨358, true, (20083/125000)⟩, ⟨234, true, (133811/1000000)⟩, ⟨689, true, (42359/125000)⟩, ⟨189, true, (199003/500000)⟩, ⟨156, true, (13481/40000)⟩, ⟨469, true, (172731/500000)⟩, ⟨149, true, (158873/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 60, [2, 77, 15, 83, 52], ⟨248, true, (160947/1000000)⟩⟩, ⟨.polynomial 6, [85, 78, 84, 9, 53], ⟨148, true, (111777/500000)⟩⟩, ⟨.polynomial 61, [85, 78, 37, 79, 54], ⟨489, true, (152037/1000000)⟩⟩, ⟨.polynomial 62, [85, 80, 4, 11, 56], ⟨345, true, (69061/500000)⟩⟩, ⟨.polynomial 63, [5, 80, 51, 81, 56], ⟨589, true, (147021/1000000)⟩⟩, ⟨.polynomial 8, [105, 12, 101, 96, 65], ⟨14, true, (63711/500000)⟩⟩, ⟨.polynomial 78, [106, 10, 102, 42, 66], ⟨18, true, (63977/500000)⟩⟩, ⟨.polynomial 94, [97, 78, 95, 13, 31], ⟨269, true, (142313/1000000)⟩⟩]
def state67 : List Endpoint := [⟨269, true, (142313/1000000)⟩, ⟨18, true, (63977/500000)⟩, ⟨14, true, (63711/500000)⟩, ⟨589, true, (147021/1000000)⟩, ⟨345, true, (69061/500000)⟩, ⟨489, true, (152037/1000000)⟩, ⟨148, true, (111777/500000)⟩, ⟨248, true, (160947/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 79, [101, 76, 21, 86, 64], ⟨279, true, (2304/15625)⟩⟩, ⟨.polynomial 64, [98, 77, 0, 6, 68], ⟨479, true, (19847/200000)⟩⟩, ⟨.polynomial 89, [9, 53, 7, 32, 99, 105, 69], ⟨46, true, (26943/200000)⟩⟩, ⟨.polynomial 17, [14, 26, 6, 101, 82, 10, 72], ⟨568, true, (109943/500000)⟩⟩, ⟨.polynomial 67, [89, 106, 13, 102, 95, 100, 64], ⟨268, true, (52679/500000)⟩⟩, ⟨.polynomial 83, [12, 92, 10, 107, 102, 41, 72], ⟨346, true, (16529/125000)⟩⟩, ⟨.polynomial 68, [113, 89, 65, 53, 64, 39, 47], ⟨47, true, (117537/1000000)⟩⟩, ⟨.polynomial 69, [14, 85, 12, 102, 100, 40, 76], ⟨578, true, (66129/500000)⟩⟩]
def state68 : List Endpoint := [⟨578, true, (66129/500000)⟩, ⟨47, true, (117537/1000000)⟩, ⟨346, true, (16529/125000)⟩, ⟨268, true, (52679/500000)⟩, ⟨568, true, (109943/500000)⟩, ⟨46, true, (26943/200000)⟩, ⟨479, true, (19847/200000)⟩, ⟨279, true, (2304/15625)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 70, [93, 28, 17, 91, 99, 90, 68], ⟨178, true, (179523/1000000)⟩⟩, ⟨.polynomial 22, [99, 112, 68, 45, 67, 5, 82], ⟨168, true, (116629/1000000)⟩⟩, ⟨.polynomial 91, [117, 47, 69, 96, 68, 88, 51], ⟨79, true, (3889/31250)⟩⟩, ⟨.polynomial 71, [21, 87, 33, 28, 112, 16, 78], ⟨347, true, (21583/100000)⟩⟩, ⟨.polynomial 72, [42, 115, 7], ⟨28, true, (327323/1000000)⟩⟩, ⟨.polynomial 84, [119, 10, 7], ⟨34, true, (359947/1000000)⟩⟩, ⟨.polynomial 92, [42, 3, 90], ⟨89, true, (51087/125000)⟩⟩, ⟨.polynomial 95, [117, 15, 102], ⟨239, true, (328313/1000000)⟩⟩]
def state69 : List Endpoint := [⟨239, true, (328313/1000000)⟩, ⟨89, true, (51087/125000)⟩, ⟨34, true, (359947/1000000)⟩, ⟨28, true, (327323/1000000)⟩, ⟨347, true, (21583/100000)⟩, ⟨79, true, (3889/31250)⟩, ⟨168, true, (116629/1000000)⟩, ⟨178, true, (179523/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨239, true, (328313/1000000)⟩, ⟨89, true, (51087/125000)⟩, ⟨34, true, (359947/1000000)⟩, ⟨28, true, (327323/1000000)⟩, ⟨347, true, (21583/100000)⟩, ⟨168, true, (116629/1000000)⟩, ⟨178, true, (179523/1000000)⟩, ⟨578, true, (66129/500000)⟩, ⟨47, true, (117537/1000000)⟩, ⟨268, true, (52679/500000)⟩, ⟨479, true, (19847/200000)⟩, ⟨279, true, (2304/15625)⟩, ⟨269, true, (142313/1000000)⟩, ⟨18, true, (63977/500000)⟩, ⟨14, true, (63711/500000)⟩, ⟨345, true, (69061/500000)⟩, ⟨489, true, (152037/1000000)⟩, ⟨148, true, (111777/500000)⟩, ⟨248, true, (160947/1000000)⟩, ⟨48, true, (211201/1000000)⟩, ⟨689, true, (42359/125000)⟩, ⟨156, true, (13481/40000)⟩, ⟨145, true, (15553/50000)⟩, ⟨389, true, (39571/100000)⟩, ⟨139, true, (392547/1000000)⟩, ⟨137, true, (13481/40000)⟩, ⟨247, true, (339317/1000000)⟩, ⟨245, true, (395759/1000000)⟩, ⟨56, true, (331709/1000000)⟩, ⟨25, true, (3183/8000)⟩, ⟨678, true, (19109/125000)⟩, ⟨78, true, (11953/62500)⟩, ⟨17, true, (2497/25000)⟩, ⟨26, true, (25793/200000)⟩, ⟨27, true, (339/1600)⟩, ⟨456, true, (209759/1000000)⟩, ⟨368, true, (125027/1000000)⟩, ⟨179, true, (125601/1000000)⟩, ⟨467, true, (153317/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨357, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨145, false, (575493/1000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 27, 29, 32, 33, 34, 36, 38, 39, 40, 42, 43, 44, 45, 46, 47, 50, 52, 53, 56, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 86, [78, 9, 30], ⟨278, true, (35123/100000)⟩⟩, ⟨.polynomial 73, [5, 71, 11], ⟨349, true, (81613/200000)⟩⟩, ⟨.polynomial 87, [40, 12, 63], ⟨469, true, (21597/62500)⟩⟩, ⟨.polynomial 74, [9, 40, 63], ⟨189, true, (99531/250000)⟩⟩, ⟨.polynomial 35, [26], ⟨134, false, (34447/50000)⟩⟩, ⟨.polynomial 36, [20], ⟨135, false, (430939/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [65, 85, 95, 40, 25, 24, 75], ⟨478, true, (118089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [65, 16, 94, 40, 15, 33, 0], ⟨467, true, (76771/500000)⟩⟩]
def state70 : List Endpoint := [⟨467, true, (76771/500000)⟩, ⟨478, true, (118089/1000000)⟩, ⟨135, false, (430939/500000)⟩, ⟨134, false, (34447/50000)⟩, ⟨189, true, (99531/250000)⟩, ⟨469, true, (21597/62500)⟩, ⟨349, true, (81613/200000)⟩, ⟨278, true, (35123/100000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 48, 36, 98, 96, 32, 73], ⟨169, true, (103401/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [65, 45, 96, 99, 41, 34, 15], ⟨167, true, (151083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [65, 17, 41, 99, 98, 75, 6], ⟨179, true, (125617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [65, 46, 91, 93, 103, 25, 54], ⟨16, true, (49911/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [65, 9, 24, 94, 96, 87, 35], ⟨368, true, (1001/8000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 23, 24, 39, 97, 88, 36], ⟨378, true, (52553/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [65, 34, 26, 23, 41, 83, 82], ⟨456, true, (105039/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [66, 75, 26, 14, 42, 84, 83], ⟨457, true, (12513/100000)⟩⟩]
def state71 : List Endpoint := [⟨457, true, (12513/100000)⟩, ⟨456, true, (105039/500000)⟩, ⟨378, true, (52553/250000)⟩, ⟨368, true, (1001/8000)⟩, ⟨16, true, (49911/500000)⟩, ⟨179, true, (125617/1000000)⟩, ⟨167, true, (151083/1000000)⟩, ⟨169, true, (103401/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 37, 89, 56, 60, 63], ⟨456, false, (204007/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [11, 83, 42, 58, 110, 46, 109], ⟨27, true, (26527/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [68, 23, 5, 91, 111, 110, 21], ⟨26, true, (128983/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [68, 10, 90, 92, 94, 36, 35], ⟨468, true, (118553/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [66, 9, 30, 87, 39, 33, 21], ⟨78, true, (47873/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [67, 10, 31, 88, 1, 26, 41], ⟨678, true, (152963/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [67, 28, 29, 88, 50, 10, 109], ⟨67, true, (5831/40000)⟩⟩, ⟨.polynomial 43, [31, 112, 7], ⟨45, true, (335667/1000000)⟩⟩]
def state72 : List Endpoint := [⟨45, true, (335667/1000000)⟩, ⟨67, true, (5831/40000)⟩, ⟨678, true, (152963/1000000)⟩, ⟨78, true, (47873/250000)⟩, ⟨468, true, (118553/1000000)⟩, ⟨26, true, (128983/1000000)⟩, ⟨27, true, (26527/125000)⟩, ⟨456, false, (204007/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨45, true, (335667/1000000)⟩, ⟨67, true, (5831/40000)⟩, ⟨678, true, (152963/1000000)⟩, ⟨78, true, (47873/250000)⟩, ⟨26, true, (128983/1000000)⟩, ⟨27, true, (26527/125000)⟩, ⟨456, false, (204007/500000)⟩, ⟨457, true, (12513/100000)⟩, ⟨456, true, (105039/500000)⟩, ⟨378, true, (52553/250000)⟩, ⟨368, true, (1001/8000)⟩, ⟨179, true, (125617/1000000)⟩, ⟨167, true, (151083/1000000)⟩, ⟨169, true, (103401/500000)⟩, ⟨467, true, (76771/500000)⟩, ⟨135, false, (430939/500000)⟩, ⟨134, false, (34447/50000)⟩, ⟨349, true, (81613/200000)⟩, ⟨239, true, (328313/1000000)⟩, ⟨34, true, (359947/1000000)⟩, ⟨347, true, (21583/100000)⟩, ⟨168, true, (116629/1000000)⟩, ⟨268, true, (52679/500000)⟩, ⟨479, true, (19847/200000)⟩, ⟨345, true, (69061/500000)⟩, ⟨248, true, (160947/1000000)⟩, ⟨359, true, (64617/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨13, true, (10811/100000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 22, 24, 26, 28, 29, 33, 34, 39, 42, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 44, [73, 1, 48], ⟨56, true, (13271/40000)⟩⟩, ⟨.polynomial 47, [67, 65, 9], ⟨245, true, (198039/500000)⟩⟩, ⟨.polynomial 48, [68, 64, 16], ⟨247, true, (169771/500000)⟩⟩, ⟨.polynomial 75, [65, 25, 5], ⟨278, true, (351321/1000000)⟩⟩, ⟨.polynomial 51, [61, 60, 16], ⟨137, true, (337083/1000000)⟩⟩, ⟨.polynomial 52, [62, 15, 26], ⟨138, true, (167377/500000)⟩⟩, ⟨.polynomial 53, [63, 61, 19], ⟨139, true, (196401/500000)⟩⟩, ⟨.polynomial 54, [16, 61, 51], ⟨389, true, (99053/250000)⟩⟩]
def state73 : List Endpoint := [⟨389, true, (99053/250000)⟩, ⟨139, true, (196401/500000)⟩, ⟨138, true, (167377/500000)⟩, ⟨137, true, (337083/1000000)⟩, ⟨278, true, (351321/1000000)⟩, ⟨247, true, (169771/500000)⟩, ⟨245, true, (198039/500000)⟩, ⟨56, true, (13271/40000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 55, [15, 59, 58], ⟨145, true, (31113/100000)⟩⟩, ⟨.polynomial 56, [60, 32, 20], ⟨149, true, (79463/250000)⟩⟩, ⟨.polynomial 93, [24, 33, 55], ⟨469, true, (345777/1000000)⟩⟩, ⟨.polynomial 57, [13, 56, 55], ⟨689, true, (338963/1000000)⟩⟩, ⟨.polynomial 77, [80, 77, 30, 37, 48], ⟨234, true, (133951/1000000)⟩⟩, ⟨.polynomial 58, [37, 7, 72, 71, 29], ⟨358, true, (40199/250000)⟩⟩, ⟨.polynomial 59, [33, 67, 14, 73, 44], ⟨48, true, (52853/250000)⟩⟩, ⟨.polynomial 60, [2, 68, 13, 74, 45], ⟨248, true, (161087/1000000)⟩⟩]
def state74 : List Endpoint := [⟨248, true, (161087/1000000)⟩, ⟨48, true, (52853/250000)⟩, ⟨358, true, (40199/250000)⟩, ⟨234, true, (133951/1000000)⟩, ⟨689, true, (338963/1000000)⟩, ⟨469, true, (345777/1000000)⟩, ⟨149, true, (79463/250000)⟩, ⟨145, true, (31113/100000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 6, [76, 69, 75, 7, 46], ⟨148, true, (8943/40000)⟩⟩, ⟨.polynomial 61, [76, 69, 34, 70, 47], ⟨489, true, (38071/250000)⟩⟩, ⟨.polynomial 62, [76, 71, 4, 9, 49], ⟨345, true, (27637/200000)⟩⟩, ⟨.polynomial 63, [5, 71, 45, 72, 49], ⟨589, true, (147061/1000000)⟩⟩, ⟨.polynomial 8, [96, 10, 92, 87, 57], ⟨14, true, (127441/1000000)⟩⟩, ⟨.polynomial 94, [87, 68, 85, 10, 27], ⟨269, true, (142407/1000000)⟩⟩, ⟨.polynomial 79, [91, 66, 18, 76, 55], ⟨279, true, (18437/125000)⟩⟩, ⟨.polynomial 64, [88, 67, 0, 5, 59], ⟨479, true, (99283/1000000)⟩⟩]
def state75 : List Endpoint := [⟨479, true, (99283/1000000)⟩, ⟨279, true, (18437/125000)⟩, ⟨269, true, (142407/1000000)⟩, ⟨14, true, (127441/1000000)⟩, ⟨589, true, (147061/1000000)⟩, ⟨345, true, (27637/200000)⟩, ⟨489, true, (38071/250000)⟩, ⟨148, true, (8943/40000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 17, [12, 22, 4, 90, 71, 8, 62], ⟨568, true, (2201/10000)⟩⟩, ⟨.polynomial 67, [78, 95, 11, 91, 84, 89, 55], ⟨268, true, (52699/500000)⟩⟩, ⟨.polynomial 68, [101, 77, 55, 46, 54, 33, 41], ⟨47, true, (117653/1000000)⟩⟩, ⟨.polynomial 69, [11, 73, 9, 90, 88, 34, 65], ⟨578, true, (66177/500000)⟩⟩, ⟨.polynomial 70, [81, 23, 14, 79, 87, 78, 58], ⟨178, true, (8979/50000)⟩⟩, ⟨.polynomial 22, [87, 100, 58, 39, 57, 4, 70], ⟨168, true, (116667/1000000)⟩⟩, ⟨.polynomial 71, [17, 74, 27, 22, 99, 12, 66], ⟨347, true, (216219/1000000)⟩⟩, ⟨.polynomial 72, [35, 102, 5], ⟨28, true, (327381/1000000)⟩⟩]
def state76 : List Endpoint := [⟨28, true, (327381/1000000)⟩, ⟨347, true, (216219/1000000)⟩, ⟨168, true, (116667/1000000)⟩, ⟨178, true, (8979/50000)⟩, ⟨578, true, (66177/500000)⟩, ⟨47, true, (117653/1000000)⟩, ⟨268, true, (52699/500000)⟩, ⟨568, true, (2201/10000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨28, true, (327381/1000000)⟩, ⟨347, true, (216219/1000000)⟩, ⟨168, true, (116667/1000000)⟩, ⟨178, true, (8979/50000)⟩, ⟨578, true, (66177/500000)⟩, ⟨47, true, (117653/1000000)⟩, ⟨268, true, (52699/500000)⟩, ⟨479, true, (99283/1000000)⟩, ⟨279, true, (18437/125000)⟩, ⟨269, true, (142407/1000000)⟩, ⟨14, true, (127441/1000000)⟩, ⟨345, true, (27637/200000)⟩, ⟨489, true, (38071/250000)⟩, ⟨148, true, (8943/40000)⟩, ⟨248, true, (161087/1000000)⟩, ⟨48, true, (52853/250000)⟩, ⟨689, true, (338963/1000000)⟩, ⟨145, true, (31113/100000)⟩, ⟨389, true, (99053/250000)⟩, ⟨139, true, (196401/500000)⟩, ⟨247, true, (169771/500000)⟩, ⟨245, true, (198039/500000)⟩, ⟨56, true, (13271/40000)⟩, ⟨678, true, (152963/1000000)⟩, ⟨78, true, (47873/250000)⟩, ⟨26, true, (128983/1000000)⟩, ⟨27, true, (26527/125000)⟩, ⟨456, true, (105039/500000)⟩, ⟨179, true, (125617/1000000)⟩, ⟨467, true, (76771/500000)⟩, ⟨356, true, (27417/200000)⟩, ⟨15, true, (10811/100000)⟩, ⟨345, false, (153/500)⟩, ⟨158, false, (414551902119/500000000000)⟩, ⟨149, false, (575493/1000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (75702480293/125000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 23, 24, 25, 29, 30, 31, 34, 35, 36, 37, 40, 43, 46, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 86, [62, 6, 23], ⟨278, true, (351361/1000000)⟩⟩, ⟨.polynomial 73, [2, 55, 8], ⟨349, true, (204251/500000)⟩⟩, ⟨.polynomial 87, [31, 9, 49], ⟨469, true, (13833/40000)⟩⟩, ⟨.polynomial 74, [6, 31, 49], ⟨189, true, (398197/1000000)⟩⟩, ⟨.polynomial 35, [21], ⟨134, false, (68887/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [50, 68, 78, 31, 20, 19, 58], ⟨478, true, (14767/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [50, 12, 77, 31, 11, 26, 0], ⟨467, true, (7683/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 37, 29, 81, 79, 26, 56], ⟨169, true, (206921/1000000)⟩⟩]
def state77 : List Endpoint := [⟨169, true, (206921/1000000)⟩, ⟨467, true, (7683/50000)⟩, ⟨478, true, (14767/125000)⟩, ⟨134, false, (68887/100000)⟩, ⟨189, true, (398197/1000000)⟩, ⟨469, true, (13833/40000)⟩, ⟨349, true, (204251/500000)⟩, ⟨278, true, (351361/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [50, 12, 32, 81, 80, 57, 4], ⟨179, true, (201/1600)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [50, 36, 73, 75, 85, 19, 40], ⟨16, true, (3993/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [50, 7, 19, 76, 78, 69, 28], ⟨368, true, (62589/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [49, 57, 19, 10, 32, 64, 63], ⟨457, true, (31291/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [49, 14, 1, 69, 89, 88, 12], ⟨26, true, (128991/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [49, 5, 68, 70, 72, 26, 25], ⟨468, true, (118589/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [48, 5, 21, 65, 0, 16, 30], ⟨678, true, (153009/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [48, 18, 19, 65, 37, 5, 86], ⟨67, true, (145807/1000000)⟩⟩]
def state78 : List Endpoint := [⟨67, true, (145807/1000000)⟩, ⟨678, true, (153009/1000000)⟩, ⟨468, true, (118589/1000000)⟩, ⟨26, true, (128991/1000000)⟩, ⟨457, true, (31291/250000)⟩, ⟨368, true, (62589/500000)⟩, ⟨16, true, (3993/40000)⟩, ⟨179, true, (201/1600)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨67, true, (145807/1000000)⟩, ⟨678, true, (153009/1000000)⟩, ⟨26, true, (128991/1000000)⟩, ⟨457, true, (31291/250000)⟩, ⟨368, true, (62589/500000)⟩, ⟨179, true, (201/1600)⟩, ⟨169, true, (206921/1000000)⟩, ⟨467, true, (7683/50000)⟩, ⟨134, false, (68887/100000)⟩, ⟨349, true, (204251/500000)⟩, ⟨168, true, (116667/1000000)⟩, ⟨268, true, (52699/500000)⟩, ⟨479, true, (99283/1000000)⟩, ⟨345, true, (27637/200000)⟩, ⟨356, true, (27417/200000)⟩, ⟨345, false, (153/500)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (69/100)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (270867879723/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (424507/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (424507/1000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 3, 4, 5, 7, 8, 9, 11, 14, 18, 22, 23, 27, 46, 48, 51, 52, 54, 55, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 42, [48, 45, 4], ⟨38, true, (155589/500000)⟩⟩, ⟨.polynomial 44, [48, 1, 24], ⟨56, true, (331807/1000000)⟩⟩, ⟨.polynomial 48, [43, 39, 9], ⟨247, true, (16983/50000)⟩⟩, ⟨.polynomial 75, [40, 14, 4], ⟨278, true, (351407/1000000)⟩⟩, ⟨.polynomial 52, [36, 8, 14], ⟨138, true, (66969/200000)⟩⟩, ⟨.polynomial 53, [37, 35, 11], ⟨139, true, (392921/1000000)⟩⟩, ⟨.polynomial 55, [9, 32, 31], ⟨145, true, (77791/250000)⟩⟩, ⟨.polynomial 56, [33, 19, 12], ⟨149, true, (79477/250000)⟩⟩]
def state79 : List Endpoint := [⟨149, true, (79477/250000)⟩, ⟨145, true, (77791/250000)⟩, ⟨139, true, (392921/1000000)⟩, ⟨138, true, (66969/200000)⟩, ⟨278, true, (351407/1000000)⟩, ⟨247, true, (16983/50000)⟩, ⟨56, true, (331807/1000000)⟩, ⟨38, true, (155589/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 58, [21, 3, 42, 41, 16], ⟨358, true, (160861/1000000)⟩⟩, ⟨.polynomial 6, [44, 37, 43, 2, 24], ⟨148, true, (111793/500000)⟩⟩, ⟨.polynomial 61, [44, 37, 19, 38, 25], ⟨489, true, (152417/1000000)⟩⟩, ⟨.polynomial 8, [61, 3, 57, 53, 30], ⟨14, true, (2549/20000)⟩⟩, ⟨.polynomial 79, [55, 34, 8, 41, 28], ⟨279, true, (36879/250000)⟩⟩, ⟨.polynomial 64, [53, 35, 0, 2, 31], ⟨479, true, (99309/1000000)⟩⟩, ⟨.polynomial 67, [42, 58, 5, 55, 48, 53, 29], ⟨268, true, (52709/500000)⟩⟩, ⟨.polynomial 72, [17, 60, 0], ⟨28, true, (327409/1000000)⟩⟩]
def state80 : List Endpoint := [⟨28, true, (327409/1000000)⟩, ⟨268, true, (52709/500000)⟩, ⟨479, true, (99309/1000000)⟩, ⟨279, true, (36879/250000)⟩, ⟨14, true, (2549/20000)⟩, ⟨489, true, (152417/1000000)⟩, ⟨148, true, (111793/500000)⟩, ⟨358, true, (160861/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 35, [9], ⟨134, false, (172209/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [38, 2, 62, 19, 5, 59, 7], ⟨146, true, (98541/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [38, 32, 16, 66, 64, 12, 42], ⟨169, true, (103489/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [36, 0, 49, 51, 53, 9, 8], ⟨468, true, (118609/1000000)⟩⟩]
def state81 : List Endpoint := [⟨468, true, (118609/1000000)⟩, ⟨169, true, (103489/500000)⟩, ⟨146, true, (98541/500000)⟩, ⟨134, false, (172209/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-155589/500000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((172209/250000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-99309/1000000),[])]
def factor14 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-16983/50000),[])]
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
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor27 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-327409/1000000),[])]
def factor28 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-347/500),[])]
def factor29 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-118609/1000000),[])]
def factor30 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-98541/500000),[])]
def factor32 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
namespace CoordinateRelation36
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation36
def factor36 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (2,3,5,7) [6] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[2]), (1,[4, 9]), (-1,[1, 9]), (-1,[8]), ((-449/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (2,6,5,9) [7] false
end CoordinateRelation38
def factor38 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (1,[4, 13]), (-1,[1, 13]), (-1,[12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (155589/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((155589/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (172209/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((172209/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (99309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((99309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (16983/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((16983/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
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
  · have hr := signed_clause hs CoordinateRelation26.terms (by simpa [CoordinateRelation26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (327409/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((327409/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (118609/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((118609/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (98541/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((98541/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have hr := signed_clause hs CoordinateRelation36.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (5,2,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := false) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation36.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,5,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,6,5,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((86323/250000),(362281/1000000)), ((300917/1000000),(323/1000)), ((139893/200000),(751917/1000000)), ((582877/1000000),(299933/500000)), ((348803/500000),(719689/1000000)), ((594219/1000000),(325103/500000)), ((461981/1000000),(15127/31250)), ((17409/62500),(35427/125000)), ((6597/12500),(549843/1000000)), ((65729/100000),(331081/500000)), ((482209/500000),1), ((68833/250000),(342661/1000000)), ((135209/500000),(33719/100000)), ((951229/1000000),1)]

def box0 : Box := [((24819/200000),(14953/31250)), ((2762/15625),(481261/1000000)), ((149369/250000),(436557/500000)), ((424507/1000000),(43349/50000)), ((149369/250000),(436557/500000)), ((424507/1000000),(325103/500000)), ((57793/200000),(147231/200000)), ((62041/500000),(482171/1000000)), ((198269/400000),(181961/250000)), ((567691/1000000),(42089/50000)), ((54423/62500),1), ((198407/1000000),(31657/55000)), ((2762/15625),(67701/125000)), ((395979/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(24819/200000)⟩, ⟨1,0,false,(239283/500000)⟩, ⟨1,1,true,(2762/15625)⟩, ⟨2,11,true,(198407/1000000)⟩, ⟨3,0,false,(14953/31250)⟩, ⟨3,12,true,(2762/15625)⟩, ⟨4,1,false,(481261/1000000)⟩, ⟨4,10,true,(54423/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((24819/200000),(14953/31250)), ((2762/15625),(481261/1000000)), ((149369/250000),(430449/500000)), ((429449/1000000),(866917/1000000)), ((149369/250000),(436557/500000)), ((424507/1000000),(325103/500000)), ((84687/250000),(728931/1000000)), ((135939/1000000),(482171/1000000)), ((198269/400000),(181961/250000)), ((567691/1000000),(42089/50000)), ((54423/62500),1), ((198407/1000000),(31657/55000)), ((2762/15625),(481197/1000000)), ((421509/500000),1)]
def cutGroup1 : List Cut := [⟨4,13,true,(421509/500000)⟩, ⟨5,12,false,(481197/1000000)⟩, ⟨6,2,false,(430449/500000)⟩, ⟨6,3,true,(429449/1000000)⟩, ⟨7,3,false,(866917/1000000)⟩, ⟨8,7,true,(135939/1000000)⟩, ⟨9,6,true,(84687/250000)⟩, ⟨10,6,false,(728931/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((24819/200000),(14953/31250)), ((2762/15625),(481261/1000000)), ((149369/250000),(430449/500000)), ((429449/1000000),(325103/500000)), ((19189/31250),(436557/500000)), ((424507/1000000),(325103/500000)), ((84687/250000),(358141/500000)), ((135939/1000000),(91253/200000)), ((198269/400000),(705231/1000000)), ((578953/1000000),(8089/10000)), ((54423/62500),1), ((198407/1000000),(31657/55000)), ((2762/15625),(481197/1000000)), ((421509/500000),1)]
def cutGroup2 : List Cut := [⟨11,7,false,(91253/200000)⟩, ⟨12,6,false,(358141/500000)⟩, ⟨13,9,false,(413907/500000)⟩, ⟨14,9,false,(8089/10000)⟩, ⟨15,9,true,(578953/1000000)⟩, ⟨16,4,true,(19189/31250)⟩, ⟨16,8,false,(705231/1000000)⟩, ⟨17,3,false,(325103/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((135939/1000000),(14953/31250)), ((2762/15625),(481261/1000000)), ((19189/31250),(794157/1000000)), ((439369/1000000),(325103/500000)), ((19189/31250),(794157/1000000)), ((429449/1000000),(325103/500000)), ((84687/250000),(358141/500000)), ((135939/1000000),(91253/200000)), ((198269/400000),(705231/1000000)), ((578953/1000000),(8089/10000)), ((54423/62500),1), ((198407/1000000),(102311/250000)), ((2762/15625),(481197/1000000)), ((421509/500000),1)]
def cutGroup3 : List Cut := [⟨17,5,true,(429449/1000000)⟩, ⟨18,2,true,(19189/31250)⟩, ⟨18,4,false,(430449/500000)⟩, ⟨19,0,true,(135939/1000000)⟩, ⟨20,2,false,(794157/1000000)⟩, ⟨20,3,true,(439369/1000000)⟩, ⟨20,11,false,(102311/250000)⟩, ⟨21,4,false,(794157/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((75817/500000),(228469/500000)), ((180839/1000000),(213937/500000)), ((19189/31250),(794157/1000000)), ((454123/1000000),(325103/500000)), ((19189/31250),(794157/1000000)), ((454123/1000000),(325103/500000)), ((84687/250000),(358141/500000)), ((135939/1000000),(91253/200000)), ((198269/400000),(705231/1000000)), ((578953/1000000),(8089/10000)), ((54423/62500),1), ((198407/1000000),(102311/250000)), ((180839/1000000),(481197/1000000)), ((421509/500000),1)]
def cutGroup4 : List Cut := [⟨22,0,false,(228469/500000)⟩, ⟨22,12,true,(180839/1000000)⟩, ⟨23,1,true,(180839/1000000)⟩, ⟨24,1,false,(213937/500000)⟩, ⟨24,3,true,(454123/1000000)⟩, ⟨25,0,true,(151369/1000000)⟩, ⟨26,5,true,(454123/1000000)⟩, ⟨0,0,true,(75817/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((266207/1000000),(432853/1000000)), ((60547/250000),(175103/500000)), ((617559/1000000),(794157/1000000)), ((454123/1000000),(325103/500000)), ((19189/31250),(794157/1000000)), ((12089/25000),(325103/500000)), ((84687/250000),(358141/500000)), ((135939/1000000),(91253/200000)), ((198269/400000),(705231/1000000)), ((578953/1000000),(8089/10000)), ((54423/62500),1), ((2347/10000),(102311/250000)), ((60547/250000),(481197/1000000)), ((421509/500000),1)]
def cutGroup5 : List Cut := [⟨27,0,true,(266207/1000000)⟩, ⟨1,0,false,(432853/1000000)⟩, ⟨1,1,true,(60547/250000)⟩, ⟨1,5,true,(12089/25000)⟩, ⟨2,11,true,(2347/10000)⟩, ⟨28,2,true,(617559/1000000)⟩, ⟨3,12,true,(60547/250000)⟩, ⟨4,1,false,(175103/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((266207/1000000),(432853/1000000)), ((60547/250000),(175103/500000)), ((617559/1000000),(776177/1000000)), ((238937/500000),(325103/500000)), ((19189/31250),(794157/1000000)), ((12089/25000),(325103/500000)), ((84687/250000),(44659/62500)), ((2177/12500),(91253/200000)), ((198269/400000),(705231/1000000)), ((578953/1000000),(8089/10000)), ((234047/250000),1), ((2347/10000),(50879/125000)), ((60547/250000),(76541/200000)), ((457897/500000),1)]
def cutGroup6 : List Cut := [⟨4,10,true,(234047/250000)⟩, ⟨4,13,true,(457897/500000)⟩, ⟨5,12,false,(76541/200000)⟩, ⟨6,2,false,(776177/1000000)⟩, ⟨6,3,true,(238937/500000)⟩, ⟨6,11,false,(50879/125000)⟩, ⟨8,7,true,(2177/12500)⟩, ⟨29,6,false,(44659/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((266207/1000000),(432853/1000000)), ((60547/250000),(175103/500000)), ((617559/1000000),(776177/1000000)), ((238937/500000),(325103/500000)), ((19189/31250),(794157/1000000)), ((12089/25000),(325103/500000)), ((82347/200000),(603257/1000000)), ((47093/250000),(164611/500000)), ((198269/400000),(323623/500000)), ((578953/1000000),(775109/1000000)), ((234047/250000),1), ((2347/10000),(50879/125000)), ((60547/250000),(76541/200000)), ((457897/500000),1)]
def cutGroup7 : List Cut := [⟨9,6,true,(82347/200000)⟩, ⟨10,6,false,(161483/250000)⟩, ⟨30,8,false,(323623/500000)⟩, ⟨31,7,false,(113281/250000)⟩, ⟨11,7,false,(164611/500000)⟩, ⟨32,6,false,(603257/1000000)⟩, ⟨32,7,true,(47093/250000)⟩, ⟨13,9,false,(775109/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((266207/1000000),(432853/1000000)), ((60547/250000),(175103/500000)), ((672097/1000000),(776177/1000000)), ((6479/12500),(325103/500000)), ((672097/1000000),(776177/1000000)), ((12089/25000),(325103/500000)), ((82347/200000),(603257/1000000)), ((47093/250000),(164611/500000)), ((198269/400000),(293049/500000)), ((304029/500000),(185207/250000)), ((234047/250000),1), ((2347/10000),(183293/500000)), ((60547/250000),(76541/200000)), ((457897/500000),1)]
def cutGroup8 : List Cut := [⟨14,9,false,(185207/250000)⟩, ⟨15,9,true,(304029/500000)⟩, ⟨16,4,true,(672097/1000000)⟩, ⟨16,8,false,(293049/500000)⟩, ⟨18,2,true,(672097/1000000)⟩, ⟨18,4,false,(776177/1000000)⟩, ⟨20,3,true,(6479/12500)⟩, ⟨20,11,false,(183293/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((153147/500000),(384649/1000000)), ((135209/500000),(175103/500000)), ((672097/1000000),(776177/1000000)), ((6479/12500),(325103/500000)), ((672097/1000000),(776177/1000000)), ((571851/1000000),(325103/500000)), ((82347/200000),(603257/1000000)), ((47093/250000),(164611/500000)), ((198269/400000),(293049/500000)), ((304029/500000),(185207/250000)), ((234047/250000),1), ((68833/250000),(183293/500000)), ((60547/250000),(76541/200000)), ((457897/500000),1)]
def cutGroup9 : List Cut := [⟨22,0,false,(407199/1000000)⟩, ⟨22,5,true,(254607/500000)⟩, ⟨23,0,false,(384649/1000000)⟩, ⟨23,5,true,(132941/250000)⟩, ⟨27,0,true,(153147/500000)⟩, ⟨1,1,true,(135209/500000)⟩, ⟨1,5,true,(571851/1000000)⟩, ⟨2,11,true,(68833/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((153147/500000),(384649/1000000)), ((135209/500000),(326593/1000000)), ((672097/1000000),(751917/1000000)), ((69869/125000),(325103/500000)), ((672097/1000000),(776177/1000000)), ((571851/1000000),(325103/500000)), ((82347/200000),(603257/1000000)), ((96573/500000),(164611/500000)), ((198269/400000),(293049/500000)), ((304029/500000),(185207/250000)), ((482209/500000),1), ((68833/250000),(183293/500000)), ((135209/500000),(339067/1000000)), ((951229/1000000),1)]
def cutGroup10 : List Cut := [⟨3,12,true,(135209/500000)⟩, ⟨4,1,false,(326593/1000000)⟩, ⟨4,10,true,(482209/500000)⟩, ⟨4,13,true,(951229/1000000)⟩, ⟨5,12,false,(339067/1000000)⟩, ⟨6,2,false,(751917/1000000)⟩, ⟨6,3,true,(69869/125000)⟩, ⟨8,7,true,(96573/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((153147/500000),(384649/1000000)), ((135209/500000),(326593/1000000)), ((672097/1000000),(751917/1000000)), ((69869/125000),(325103/500000)), ((672097/1000000),(776177/1000000)), ((571851/1000000),(325103/500000)), ((91167/200000),(501661/1000000)), ((245379/1000000),(35427/125000)), ((198269/400000),(293049/500000)), ((65729/100000),(185207/250000)), ((482209/500000),1), ((68833/250000),(183293/500000)), ((135209/500000),(339067/1000000)), ((951229/1000000),1)]
def cutGroup11 : List Cut := [⟨33,6,true,(447791/1000000)⟩, ⟨33,7,true,(39389/200000)⟩, ⟨9,6,true,(91167/200000)⟩, ⟨10,6,false,(5823/10000)⟩, ⟨34,9,true,(65729/100000)⟩, ⟨11,7,false,(35427/125000)⟩, ⟨32,6,false,(501661/1000000)⟩, ⟨32,7,true,(245379/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((153147/500000),(384649/1000000)), ((135209/500000),(323/1000)), ((348803/500000),(751917/1000000)), ((582877/1000000),(325103/500000)), ((348803/500000),(751917/1000000)), ((571851/1000000),(325103/500000)), ((461981/1000000),(501661/1000000)), ((245379/1000000),(35427/125000)), ((198269/400000),(549843/1000000)), ((65729/100000),(141841/200000)), ((482209/500000),1), ((68833/250000),(183293/500000)), ((135209/500000),(339067/1000000)), ((951229/1000000),1)]
def cutGroup12 : List Cut := [⟨35,1,false,(323/1000)⟩, ⟨35,6,true,(461981/1000000)⟩, ⟨14,8,false,(549843/1000000)⟩, ⟨14,9,false,(141841/200000)⟩, ⟨16,4,true,(348803/500000)⟩, ⟨18,2,true,(348803/500000)⟩, ⟨18,4,false,(751917/1000000)⟩, ⟨20,3,true,(582877/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((86323/250000),(362281/1000000)), ((300917/1000000),(323/1000)), ((348803/500000),(751917/1000000)), ((582877/1000000),(299933/500000)), ((348803/500000),(751917/1000000)), ((594219/1000000),(325103/500000)), ((461981/1000000),(501661/1000000)), ((245379/1000000),(35427/125000)), ((198269/400000),(549843/1000000)), ((65729/100000),(141841/200000)), ((482209/500000),1), ((68833/250000),(342661/1000000)), ((135209/500000),(339067/1000000)), ((951229/1000000),1)]
def cutGroup13 : List Cut := [⟨20,11,false,(342661/1000000)⟩, ⟨22,0,false,(93981/250000)⟩, ⟨22,5,true,(18143/31250)⟩, ⟨23,0,false,(362281/1000000)⟩, ⟨23,5,true,(594219/1000000)⟩, ⟨36,0,true,(86323/250000)⟩, ⟨36,1,true,(300917/1000000)⟩, ⟨36,3,false,(299933/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def cutGroup14 : List Cut := [⟨36,4,false,(719689/1000000)⟩, ⟨36,6,false,(15127/31250)⟩, ⟨36,7,true,(17409/62500)⟩, ⟨36,8,true,(6597/12500)⟩, ⟨36,9,false,(331081/500000)⟩, ⟨37,2,true,(139893/200000)⟩, ⟨38,12,false,(33719/100000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state81, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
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
  have hr := clauses_hold p hbox hs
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
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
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
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  exact coordinate_bounds p hbox hs hstate81


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-1631307263/15625000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-79509178149/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((-34327151177/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-32874910169/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-146704650779/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-147433320481/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-20970632209/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-154454963481/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  exact ht8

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
  have hp := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
      [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((28956190809/500000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hn := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
      [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-1181371281/100000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hm := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change (93/1000:ℝ) ≤ |sarea (W 2) (W 5) (W 7)| at hm
  norm_num [vertices,sixConfig,nConfig] at hm hp hn
  rw [le_abs] at hm
  rcases hm with h | h <;> linarith only [h,hp,hn]


end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(198269/400000),false⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨5,(325103/500000),true⟩)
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
  have hbox := BoundsRpmmmppmmmph.bounds_hold p hc hcut0 hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  have hbox := CoordinateCut.sound hbox hcut1 (by decide +kernel)
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  exact Stage1.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmphl
