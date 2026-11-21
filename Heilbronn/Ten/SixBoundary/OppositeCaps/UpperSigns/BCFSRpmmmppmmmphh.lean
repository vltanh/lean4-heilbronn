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

/-! The scalar contradiction of the BC/FS route Rpmmmppmmmphh. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmphh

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

def splitBox : Box := [((62041/500000),(573939/1000000)), ((123691/1000000),(54183/100000)), ((149369/250000),(436557/500000)), ((424507/1000000),(43349/50000)), ((149369/250000),(436557/500000)), ((325103/500000),(175181/200000)), ((57793/200000),(147231/200000)), ((62041/500000),(482171/1000000)), ((198269/400000),(181961/250000)), ((567691/1000000),(42089/50000)), ((817691/1000000),1), ((3351/25000),(31657/55000)), ((123691/1000000),(67701/125000)), ((395979/500000),1)]

namespace Stage0

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-106864971797/400000000000))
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
  let tb18 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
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
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((164391702441/250000000000))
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

def seeds : List Endpoint := [⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨389, false, (7427486349/11000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100631/250000)⟩, ⟨135, false, (436557/500000)⟩, ⟨345, false, (100631/250000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨247, false, (1159501278799/2000000000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨235, false, (749423/1000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨345, true, (63443/500000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (106864971797/400000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (161009726543/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (29093618991/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (39334602183/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((39334602183/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (200116440231/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((200116440231/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (59004297999/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((59004297999/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (273427478343/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((273427478343/500000000000))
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
    cap_seed hs (3,1,9) false (164391702441/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((164391702441/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (2,1,9) false (135421413567/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((135421413567/250000000000))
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
    cap_seed hs (0,5,8) false (108746041749/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((108746041749/125000000000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,1) true (226572521657/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-226572521657/500000000000))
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (106864971797/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-106864971797/400000000000))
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
    floor_seed hs (2,4,1) true (52791551083/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-52791551083/100000000000))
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
    floor_seed hs (0,2,7) true (29093618991/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) splitBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-29093618991/250000000000))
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
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 5 6 8 9
def clause : Clause := [[(1,[568, 249]), (-1,[689, 245]), (-1,[589, 246]), (-1,[569, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 2 6 8
def clause : Clause := [[(-1,[26, 148]), (-1,[268, 14]), (-1,[68, 124]), (1,[28, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 5 6 7
def clause : Clause := [[(-1,[56, 147]), (-1,[567, 14]), (1,[67, 145]), (-1,[57, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 1 7 2 4 8 9
def clause : Clause := [[(-1,[248, 179]), (-1,[489, 127]), (-1,[289, 147]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(1,[35, 168]), (-1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (-1,[137, 489]), (1,[347, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (8,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (0,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [[(1,[578, 149]), (-1,[789, 145]), (-1,[589, 147]), (-1,[579, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 8 9 2 3 4 7
def clause : Clause := [[(-1,[234, 789]), (1,[347, 289]), (-1,[247, 389]), (-1,[237, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (3,4,1,9)
def clause : Clause := [[(1,[134]), (-1,[139]), (-1,[349]), (1,[149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 6 2 4 8 9
def clause : Clause := [[(-1,[248, 69]), (-1,[489, 26]), (1,[289, 46]), (-1,[249, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C46.terms (by simpa [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C47.terms (by
      have h := p.upper_area.1
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have h := p.upper_area.2
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 0 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [82, 76, 59], ⟨25, true, (151187/500000)⟩⟩, ⟨.polynomial 1, [60, 58, 33], ⟨125, true, (226581/500000)⟩⟩, ⟨.polynomial 2, [87, 80, 86, 83, 24], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [68, 63, 67, 1, 18], ⟨126, true, (135133/1000000)⟩⟩, ⟨.polynomial 4, [54, 47, 53, 52, 10], ⟨356, true, (137611/1000000)⟩⟩, ⟨.polynomial 5, [67, 42, 66, 43, 20], ⟨489, true, (108401/1000000)⟩⟩, ⟨.polynomial 6, [58, 44, 57, 46, 16], ⟨148, true, (42289/250000)⟩⟩, ⟨.polynomial 7, [88, 66, 83, 78, 29], ⟨357, true, (131143/1000000)⟩⟩]
def state0 : List Endpoint := [⟨357, true, (131143/1000000)⟩, ⟨148, true, (42289/250000)⟩, ⟨489, true, (108401/1000000)⟩, ⟨356, true, (137611/1000000)⟩, ⟨126, true, (135133/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨125, true, (226581/500000)⟩, ⟨25, true, (151187/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 43, 81, 73, 20], ⟨14, true, (17317/125000)⟩⟩, ⟨.polynomial 9, [6, 40, 82, 59, 15], ⟨15, true, (56577/500000)⟩⟩, ⟨.polynomial 10, [89, 48, 85, 61, 18], ⟨48, true, (6943/50000)⟩⟩, ⟨.polynomial 11, [79, 5, 65, 62, 15], ⟨248, true, (27629/250000)⟩⟩, ⟨.polynomial 12, [79, 36, 66, 54, 16], ⟨279, true, (33503/250000)⟩⟩, ⟨.polynomial 13, [71, 7, 67, 50, 26], ⟨589, true, (27041/250000)⟩⟩, ⟨.polynomial 14, [67, 86, 52, 94, 65, 91, 22], ⟨46, true, (115263/1000000)⟩⟩, ⟨.polynomial 15, [81, 87, 75, 4, 79, 90, 36], ⟨456, true, (119703/1000000)⟩⟩]
def state1 : List Endpoint := [⟨456, true, (119703/1000000)⟩, ⟨46, true, (115263/1000000)⟩, ⟨589, true, (27041/250000)⟩, ⟨279, true, (33503/250000)⟩, ⟨248, true, (27629/250000)⟩, ⟨48, true, (6943/50000)⟩, ⟨15, true, (56577/500000)⟩, ⟨14, true, (17317/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [41, 82, 2, 80, 45, 4, 29], ⟨568, true, (135493/1000000)⟩⟩, ⟨.polynomial 17, [65, 76, 62, 15, 64, 77, 33], ⟨167, true, (51199/500000)⟩⟩, ⟨.polynomial 18, [66, 76, 61, 16, 64, 78, 34], ⟨169, true, (3137/25000)⟩⟩, ⟨.polynomial 19, [10, 11, 55, 100, 93, 72, 28], ⟨47, true, (21649/200000)⟩⟩, ⟨.polynomial 20, [19, 56, 79, 11, 96, 85, 23], ⟨27, true, (164761/1000000)⟩⟩, ⟨.polynomial 21, [104, 14, 76, 12, 93, 86, 42], ⟨146, true, (13519/100000)⟩⟩, ⟨.polynomial 22, [99, 58, 52, 13, 98, 0, 25], ⟨67, true, (46999/500000)⟩⟩, ⟨.polynomial 23, [47, 75, 64, 59, 65, 16, 25], ⟨378, true, (177573/1000000)⟩⟩]
def state2 : List Endpoint := [⟨378, true, (177573/1000000)⟩, ⟨67, true, (46999/500000)⟩, ⟨146, true, (13519/100000)⟩, ⟨27, true, (164761/1000000)⟩, ⟨47, true, (21649/200000)⟩, ⟨169, true, (3137/25000)⟩, ⟨167, true, (51199/500000)⟩, ⟨568, true, (135493/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [48, 2, 49, 60, 50, 17, 26], ⟨678, true, (11493/100000)⟩⟩, ⟨.polynomial 25, [13, 52, 19, 82, 79, 61, 38], ⟨178, true, (118429/1000000)⟩⟩, ⟨.polynomial 26, [76, 98, 16, 70, 23, 9, 46], ⟨168, true, (20487/200000)⟩⟩, ⟨.polynomial 27, [79, 51, 63, 68, 74, 21, 27], ⟨347, true, (31249/200000)⟩⟩, ⟨.polynomial 28, [7, 104, 87], ⟨25, true, (350761/1000000)⟩⟩, ⟨.polynomial 29, [9, 105, 68], ⟨45, true, (58849/200000)⟩⟩, ⟨.polynomial 30, [106, 7, 60], ⟨56, true, (139999/500000)⟩⟩, ⟨.polynomial 31, [101, 91, 26], ⟨235, true, (323611/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (323611/1000000)⟩, ⟨56, true, (139999/500000)⟩, ⟨45, true, (58849/200000)⟩, ⟨25, true, (350761/1000000)⟩, ⟨347, true, (31249/200000)⟩, ⟨168, true, (20487/200000)⟩, ⟨178, true, (118429/1000000)⟩, ⟨678, true, (11493/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [96, 92, 16], ⟨245, true, (305703/1000000)⟩⟩, ⟨.polynomial 33, [92, 20, 61], ⟨259, true, (80003/250000)⟩⟩, ⟨.polynomial 34, [90, 89, 9], ⟨278, true, (30093/100000)⟩⟩, ⟨.polynomial 35, [7, 77, 68], ⟨349, true, (68449/200000)⟩⟩, ⟨.polynomial 36, [28, 78, 64], ⟨359, true, (317143/1000000)⟩⟩, ⟨.polynomial 37, [85, 82, 19], ⟨137, true, (144199/500000)⟩⟩, ⟨.polynomial 38, [86, 82, 11], ⟨138, true, (57687/200000)⟩⟩, ⟨.polynomial 39, [87, 82, 20], ⟨139, true, (7787/25000)⟩⟩]
def state4 : List Endpoint := [⟨139, true, (7787/25000)⟩, ⟨138, true, (57687/200000)⟩, ⟨137, true, (144199/500000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨349, true, (68449/200000)⟩, ⟨278, true, (30093/100000)⟩, ⟨259, true, (80003/250000)⟩, ⟨245, true, (305703/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨139, true, (7787/25000)⟩, ⟨138, true, (57687/200000)⟩, ⟨137, true, (144199/500000)⟩, ⟨359, true, (317143/1000000)⟩, ⟨349, true, (68449/200000)⟩, ⟨278, true, (30093/100000)⟩, ⟨259, true, (80003/250000)⟩, ⟨245, true, (305703/1000000)⟩, ⟨235, true, (323611/1000000)⟩, ⟨56, true, (139999/500000)⟩, ⟨45, true, (58849/200000)⟩, ⟨25, true, (350761/1000000)⟩, ⟨178, true, (118429/1000000)⟩, ⟨678, true, (11493/100000)⟩, ⟨378, true, (177573/1000000)⟩, ⟨27, true, (164761/1000000)⟩, ⟨47, true, (21649/200000)⟩, ⟨167, true, (51199/500000)⟩, ⟨46, true, (115263/1000000)⟩, ⟨279, true, (33503/250000)⟩, ⟨248, true, (27629/250000)⟩, ⟨48, true, (6943/50000)⟩, ⟨15, true, (56577/500000)⟩, ⟨14, true, (17317/125000)⟩, ⟨148, true, (42289/250000)⟩, ⟨356, true, (137611/1000000)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (100631/250000)⟩, ⟨135, false, (436557/500000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨247, false, (1159501278799/2000000000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨345, true, (63443/500000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 19, 20, 22, 25, 27, 28, 29, 30, 31, 33, 35, 36, 40, 41, 42, 43, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 88, 90, 91, 92, 93, 94, 95, 96, 99, 100, 101, 103, 104, 105, 108, 109, 110, 112, 113, 114, 116, 119, 120, 121, 123, 124, 125] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [14, 63, 48], ⟨389, true, (363573/1000000)⟩⟩, ⟨.polynomial 41, [55, 53, 18], ⟨156, true, (144199/500000)⟩⟩, ⟨.polynomial 42, [15, 51, 50], ⟨689, true, (30093/100000)⟩⟩, ⟨.polynomial 43, [0, 30], ⟨168, true, (28949/250000)⟩⟩, ⟨.polynomial 44, [85, 43], ⟨234, true, (60443/500000)⟩⟩, ⟨.polynomial 45, [0], ⟨123, true, (60443/500000)⟩⟩, ⟨.polynomial 46, [28], ⟨13, true, (56577/500000)⟩⟩, ⟨.polynomial 47, [69], ⟨134, false, (721/1000)⟩⟩]
def state5 : List Endpoint := [⟨134, false, (721/1000)⟩, ⟨13, true, (56577/500000)⟩, ⟨123, true, (60443/500000)⟩, ⟨234, true, (60443/500000)⟩, ⟨168, true, (28949/250000)⟩, ⟨689, true, (30093/100000)⟩, ⟨156, true, (144199/500000)⟩, ⟨389, true, (363573/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [75], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [56, 87, 27, 99, 96, 89, 77], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [56, 84, 96, 25, 99, 18], ⟨357, true, (34289/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [57, 85, 97, 26, 32, 31, 71], ⟨478, true, (101541/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [57, 84, 95, 102, 22, 19, 72], ⟨456, true, (159971/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [58, 85, 96, 103, 36, 92, 37], ⟨146, true, (103243/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 86, 97, 104, 30, 91, 2], ⟨467, true, (16417/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 40, 24, 103, 99, 15, 68], ⟨169, true, (20383/125000)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (20383/125000)⟩, ⟨467, true, (16417/125000)⟩, ⟨146, true, (103243/500000)⟩, ⟨456, true, (159971/1000000)⟩, ⟨478, true, (101541/1000000)⟩, ⟨357, true, (34289/250000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨345, false, (153/500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [59, 6, 99, 104, 101, 18, 28], ⟨167, true, (128693/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [59, 78, 103, 33, 101, 74, 70], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [58, 5, 93, 96, 109, 41, 40], ⟨16, true, (3189/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [59, 6, 94, 97, 95, 25], ⟨269, true, (13967/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [60, 7, 95, 98, 58, 79], ⟨469, false, (311047/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [59, 77, 1, 99, 101, 89, 20], ⟨368, true, (24343/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [58, 19, 2, 94, 29, 82, 81], ⟨456, true, (166043/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 3,1, false⟩, [59, 71, 42, 28, 17, 56, 55], ⟨137, false, (296403/500000)⟩⟩]
def state7 : List Endpoint := [⟨137, false, (296403/500000)⟩, ⟨456, true, (166043/1000000)⟩, ⟨368, true, (24343/200000)⟩, ⟨469, false, (311047/500000)⟩, ⟨269, true, (13967/100000)⟩, ⟨16, true, (3189/31250)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (128693/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [60, 72, 43, 29, 31, 84, 83], ⟨457, true, (115573/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [60, 23, 91, 50, 117, 36, 116], ⟨26, true, (24091/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 80, 28, 15, 118, 37, 117], ⟨27, true, (8907/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [62, 81, 29, 16, 95, 87, 51], ⟨478, true, (104963/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 11, 93, 94, 96, 52, 0], ⟨468, true, (13353/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [61, 13, 93, 95, 98, 33], ⟨346, true, (28123/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [62, 14, 94, 96, 97, 33], ⟨356, true, (71503/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [63, 15, 95, 97, 66, 84], ⟨156, false, (9578/15625)⟩⟩]
def state8 : List Endpoint := [⟨156, false, (9578/15625)⟩, ⟨356, true, (71503/500000)⟩, ⟨346, true, (28123/250000)⟩, ⟨468, true, (13353/125000)⟩, ⟨478, true, (104963/1000000)⟩, ⟨27, true, (8907/50000)⟩, ⟨26, true, (24091/200000)⟩, ⟨457, true, (115573/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨156, false, (9578/15625)⟩, ⟨356, true, (71503/500000)⟩, ⟨346, true, (28123/250000)⟩, ⟨468, true, (13353/125000)⟩, ⟨27, true, (8907/50000)⟩, ⟨26, true, (24091/200000)⟩, ⟨457, true, (115573/1000000)⟩, ⟨456, true, (166043/1000000)⟩, ⟨368, true, (24343/200000)⟩, ⟨469, false, (311047/500000)⟩, ⟨16, true, (3189/31250)⟩, ⟨179, true, (118069/1000000)⟩, ⟨167, true, (128693/1000000)⟩, ⟨169, true, (20383/125000)⟩, ⟨467, true, (16417/125000)⟩, ⟨146, true, (103243/500000)⟩, ⟨357, true, (34289/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (56577/500000)⟩, ⟨234, true, (60443/500000)⟩, ⟨168, true, (28949/250000)⟩, ⟨689, true, (30093/100000)⟩, ⟨389, true, (363573/1000000)⟩, ⟨138, true, (57687/200000)⟩, ⟨56, true, (139999/500000)⟩, ⟨178, true, (118429/1000000)⟩, ⟨47, true, (21649/200000)⟩, ⟨46, true, (115263/1000000)⟩, ⟨14, true, (17317/125000)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨358, false, (100631/250000)⟩, ⟨135, false, (436557/500000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨345, true, (63443/500000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 23, 24, 25, 27, 28, 29, 31, 33, 41, 44, 48, 50, 55, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 118, 120, 121, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [34, 56, 58, 6, 28, 25, 10], ⟨67, true, (67279/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [34, 12, 58, 59, 19, 37], ⟨137, false, (141613/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [35, 13, 59, 60, 69, 26, 25], ⟨378, true, (46203/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [36, 14, 60, 61, 6, 24, 25], ⟨678, true, (73417/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [13, 55, 61, 18, 33, 14, 86], ⟨17, true, (2529/25000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [5, 17, 59, 61, 74, 73, 7], ⟨347, true, (41799/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [37, 56, 17, 32, 67, 66, 65], ⟨457, true, (24097/200000)⟩⟩, ⟨.polynomial 49, [92, 51], ⟨34, true, (322933/1000000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (322933/1000000)⟩, ⟨457, true, (24097/200000)⟩, ⟨347, true, (41799/250000)⟩, ⟨17, true, (2529/25000)⟩, ⟨678, true, (73417/500000)⟩, ⟨378, true, (46203/250000)⟩, ⟨137, false, (141613/250000)⟩, ⟨67, true, (67279/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [12, 91, 81], ⟨25, true, (18207/50000)⟩⟩, ⟨.polynomial 50, [93, 8, 73], ⟨37, true, (160279/500000)⟩⟩, ⟨.polynomial 51, [94, 91, 18], ⟨38, true, (61543/200000)⟩⟩, ⟨.polynomial 52, [38, 94, 4], ⟨45, true, (32173/100000)⟩⟩, ⟨.polynomial 53, [95, 11, 66], ⟨56, true, (160279/500000)⟩⟩, ⟨.polynomial 54, [93, 87, 14], ⟨235, true, (164503/500000)⟩⟩, ⟨.polynomial 55, [90, 88, 21], ⟨245, true, (352043/1000000)⟩⟩, ⟨.polynomial 56, [91, 87, 29], ⟨247, true, (39667/125000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (39667/125000)⟩, ⟨245, true, (352043/1000000)⟩, ⟨235, true, (164503/500000)⟩, ⟨56, true, (160279/500000)⟩, ⟨45, true, (32173/100000)⟩, ⟨38, true, (61543/200000)⟩, ⟨37, true, (160279/500000)⟩, ⟨25, true, (18207/50000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [88, 87, 12], ⟨278, true, (166417/500000)⟩⟩, ⟨.polynomial 58, [11, 79, 74], ⟨349, true, (88299/250000)⟩⟩, ⟨.polynomial 59, [34, 80, 70], ⟨359, true, (80789/250000)⟩⟩, ⟨.polynomial 60, [84, 83, 31], ⟨137, true, (314693/1000000)⟩⟩, ⟨.polynomial 61, [85, 28, 41], ⟨138, true, (330511/1000000)⟩⟩, ⟨.polynomial 62, [86, 84, 34], ⟨139, true, (43633/125000)⟩⟩, ⟨.polynomial 63, [19, 84, 72], ⟨389, true, (92703/250000)⟩⟩, ⟨.polynomial 64, [16, 81, 79], ⟨145, true, (61297/200000)⟩⟩]
def state11 : List Endpoint := [⟨145, true, (61297/200000)⟩, ⟨389, true, (92703/250000)⟩, ⟨139, true, (43633/125000)⟩, ⟨138, true, (330511/1000000)⟩, ⟨137, true, (314693/1000000)⟩, ⟨359, true, (80789/250000)⟩, ⟨349, true, (88299/250000)⟩, ⟨278, true, (166417/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [82, 81, 35], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 66, [81, 79, 37], ⟨156, true, (314693/1000000)⟩⟩, ⟨.polynomial 67, [22, 77, 76], ⟨689, true, (166417/500000)⟩⟩, ⟨.polynomial 68, [96, 6, 94, 93, 45], ⟨358, true, (73841/500000)⟩⟩, ⟨.polynomial 4, [94, 91, 9, 93, 64], ⟨356, true, (8991/62500)⟩⟩, ⟨.polynomial 69, [21, 89, 17, 96, 46], ⟨48, true, (97963/500000)⟩⟩, ⟨.polynomial 70, [50, 90, 15, 97, 47], ⟨248, true, (143733/1000000)⟩⟩, ⟨.polynomial 6, [99, 91, 98, 7, 48], ⟨148, true, (230867/1000000)⟩⟩]
def state12 : List Endpoint := [⟨148, true, (230867/1000000)⟩, ⟨248, true, (143733/1000000)⟩, ⟨48, true, (97963/500000)⟩, ⟨356, true, (8991/62500)⟩, ⟨358, true, (73841/500000)⟩, ⟨689, true, (166417/500000)⟩, ⟨156, true, (314693/1000000)⟩, ⟨149, true, (304069/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [99, 91, 14, 92, 49], ⟨489, true, (16951/125000)⟩⟩, ⟨.polynomial 7, [118, 106, 116, 19, 81], ⟨357, true, (137883/1000000)⟩⟩, ⟨.polynomial 72, [100, 94, 6, 10, 66], ⟨345, true, (5487/40000)⟩⟩, ⟨.polynomial 73, [7, 94, 16, 95, 52], ⟨589, true, (143097/1000000)⟩⟩, ⟨.polynomial 8, [122, 11, 118, 113, 76], ⟨14, true, (3571/25000)⟩⟩, ⟨.polynomial 9, [56, 92, 119, 103, 73], ⟨15, true, (28539/250000)⟩⟩, ⟨.polynomial 74, [117, 88, 21, 100, 73], ⟨279, true, (14317/100000)⟩⟩, ⟨.polynomial 75, [114, 89, 0, 6, 78], ⟨479, true, (95807/1000000)⟩⟩]
def state13 : List Endpoint := [⟨479, true, (95807/1000000)⟩, ⟨279, true, (14317/100000)⟩, ⟨15, true, (28539/250000)⟩, ⟨14, true, (3571/25000)⟩, ⟨589, true, (143097/1000000)⟩, ⟨345, true, (5487/40000)⟩, ⟨357, true, (137883/1000000)⟩, ⟨489, true, (16951/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨479, true, (95807/1000000)⟩, ⟨279, true, (14317/100000)⟩, ⟨15, true, (28539/250000)⟩, ⟨14, true, (3571/25000)⟩, ⟨589, true, (143097/1000000)⟩, ⟨345, true, (5487/40000)⟩, ⟨357, true, (137883/1000000)⟩, ⟨489, true, (16951/125000)⟩, ⟨148, true, (230867/1000000)⟩, ⟨248, true, (143733/1000000)⟩, ⟨48, true, (97963/500000)⟩, ⟨356, true, (8991/62500)⟩, ⟨358, true, (73841/500000)⟩, ⟨689, true, (166417/500000)⟩, ⟨156, true, (314693/1000000)⟩, ⟨145, true, (61297/200000)⟩, ⟨389, true, (92703/250000)⟩, ⟨139, true, (43633/125000)⟩, ⟨137, true, (314693/1000000)⟩, ⟨247, true, (39667/125000)⟩, ⟨245, true, (352043/1000000)⟩, ⟨56, true, (160279/500000)⟩, ⟨38, true, (61543/200000)⟩, ⟨37, true, (160279/500000)⟩, ⟨25, true, (18207/50000)⟩, ⟨457, true, (24097/200000)⟩, ⟨17, true, (2529/25000)⟩, ⟨378, true, (46203/250000)⟩, ⟨137, false, (141613/250000)⟩, ⟨27, true, (8907/50000)⟩, ⟨26, true, (24091/200000)⟩, ⟨368, true, (24343/200000)⟩, ⟨469, false, (311047/500000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨467, true, (16417/125000)⟩, ⟨146, true, (103243/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨234, true, (60443/500000)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨358, false, (100631/250000)⟩, ⟨135, false, (436557/500000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 24, 25, 27, 29, 30, 31, 33, 35, 37, 38, 44, 45, 48, 49, 51, 54, 55, 57, 58, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [5, 85, 67, 88, 73, 21, 46], ⟨46, true, (63621/500000)⟩⟩, ⟨.polynomial 76, [68, 85, 13, 81, 74, 79, 37], ⟨268, true, (101413/1000000)⟩⟩, ⟨.polynomial 19, [5, 8, 67, 91, 28, 7, 49], ⟨47, true, (28093/250000)⟩⟩, ⟨.polynomial 77, [12, 72, 10, 87, 82, 34, 51], ⟨346, true, (63019/500000)⟩⟩, ⟨.polynomial 78, [27, 12, 31, 7, 26, 69, 41], ⟨78, true, (178949/1000000)⟩⟩, ⟨.polynomial 23, [63, 79, 21, 70, 73, 13, 47], ⟨378, true, (10391/50000)⟩⟩, ⟨.polynomial 79, [64, 21, 10, 71, 66, 14, 48], ⟨578, true, (134061/1000000)⟩⟩, ⟨.polynomial 24, [65, 42, 20, 72, 66, 15, 49], ⟨678, true, (151741/1000000)⟩⟩]
def state14 : List Endpoint := [⟨678, true, (151741/1000000)⟩, ⟨578, true, (134061/1000000)⟩, ⟨378, true, (10391/50000)⟩, ⟨78, true, (178949/1000000)⟩, ⟨346, true, (63019/500000)⟩, ⟨47, true, (28093/250000)⟩, ⟨268, true, (101413/1000000)⟩, ⟨46, true, (63621/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [75, 26, 20, 73, 81, 72, 44], ⟨178, true, (16879/100000)⟩⟩, ⟨.polynomial 81, [47, 67, 28, 25, 92, 16, 57], ⟨347, true, (38057/200000)⟩⟩, ⟨.polynomial 82, [40, 9, 90], ⟨24, true, (340697/1000000)⟩⟩, ⟨.polynomial 29, [8, 98, 36], ⟨45, true, (325857/1000000)⟩⟩, ⟨.polynomial 31, [96, 90, 23], ⟨235, true, (5154/15625)⟩⟩, ⟨.polynomial 33, [90, 14, 73], ⟨259, true, (32917/100000)⟩⟩, ⟨.polynomial 34, [90, 12, 6], ⟨278, true, (173077/500000)⟩⟩, ⟨.polynomial 35, [5, 83, 15], ⟨349, true, (94773/250000)⟩⟩]
def state15 : List Endpoint := [⟨349, true, (94773/250000)⟩, ⟨278, true, (173077/500000)⟩, ⟨259, true, (32917/100000)⟩, ⟨235, true, (5154/15625)⟩, ⟨45, true, (325857/1000000)⟩, ⟨24, true, (340697/1000000)⟩, ⟨347, true, (38057/200000)⟩, ⟨178, true, (16879/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [22, 84, 76], ⟨359, true, (323883/1000000)⟩⟩, ⟨.polynomial 40, [11, 85, 75], ⟨389, true, (19691/50000)⟩⟩, ⟨.polynomial 83, [52, 18, 77], ⟨469, true, (320143/1000000)⟩⟩, ⟨.polynomial 84, [10, 52, 77], ⟨189, true, (379859/1000000)⟩⟩, ⟨.polynomial 42, [12, 79, 78], ⟨689, true, (337741/1000000)⟩⟩, ⟨.polynomial 43, [0, 61], ⟨168, true, (129961/1000000)⟩⟩, ⟨.polynomial 46, [24], ⟨13, true, (28539/250000)⟩⟩, ⟨.polynomial 47, [38], ⟨134, false, (138703/200000)⟩⟩]
def state16 : List Endpoint := [⟨134, false, (138703/200000)⟩, ⟨13, true, (28539/250000)⟩, ⟨168, true, (129961/1000000)⟩, ⟨689, true, (337741/1000000)⟩, ⟨189, true, (379859/1000000)⟩, ⟨469, true, (320143/1000000)⟩, ⟨389, true, (19691/50000)⟩, ⟨359, true, (323883/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [29], ⟨135, false, (34513/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [82, 105, 24, 55, 47, 107, 98], ⟨368, true, (121939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [82, 103, 113, 55, 115, 13], ⟨357, true, (137997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [83, 104, 114, 56, 37, 36, 94], ⟨478, true, (11371/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [83, 26, 113, 58, 16, 48, 95], ⟨456, true, (175991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [84, 27, 114, 59, 32, 110, 37], ⟨146, true, (111793/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [85, 28, 115, 60, 27, 49, 2], ⟨467, true, (36453/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [85, 42, 52, 119, 117, 48, 94], ⟨169, true, (46753/250000)⟩⟩]
def state17 : List Endpoint := [⟨169, true, (46753/250000)⟩, ⟨467, true, (36453/250000)⟩, ⟨146, true, (111793/500000)⟩, ⟨456, true, (175991/1000000)⟩, ⟨478, true, (11371/100000)⟩, ⟨357, true, (137997/1000000)⟩, ⟨368, true, (121939/1000000)⟩, ⟨135, false, (34513/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [85, 6, 117, 120, 58, 50, 23], ⟨167, true, (29321/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [85, 26, 28, 120, 119, 96, 13], ⟨179, true, (24733/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [85, 5, 112, 114, 124, 37, 36], ⟨16, true, (102779/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [86, 6, 113, 115, 114, 21], ⟨269, true, (140931/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [86, 17, 0, 116, 118, 109, 18], ⟨368, true, (4997/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [85, 16, 1, 35, 57, 104, 103], ⟨456, true, (96419/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [86, 96, 39, 23, 58, 105, 104], ⟨457, true, (120491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [15, 9, 110, 35, 130, 28, 129], ⟨26, true, (15777/125000)⟩⟩]
def state18 : List Endpoint := [⟨26, true, (15777/125000)⟩, ⟨457, true, (120491/1000000)⟩, ⟨456, true, (96419/500000)⟩, ⟨368, true, (4997/40000)⟩, ⟨269, true, (140931/1000000)⟩, ⟨16, true, (102779/1000000)⟩, ⟨179, true, (24733/200000)⟩, ⟨167, true, (29321/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨26, true, (15777/125000)⟩, ⟨457, true, (120491/1000000)⟩, ⟨456, true, (96419/500000)⟩, ⟨368, true, (4997/40000)⟩, ⟨269, true, (140931/1000000)⟩, ⟨16, true, (102779/1000000)⟩, ⟨179, true, (24733/200000)⟩, ⟨167, true, (29321/200000)⟩, ⟨169, true, (46753/250000)⟩, ⟨467, true, (36453/250000)⟩, ⟨146, true, (111793/500000)⟩, ⟨357, true, (137997/1000000)⟩, ⟨135, false, (34513/40000)⟩, ⟨134, false, (138703/200000)⟩, ⟨13, true, (28539/250000)⟩, ⟨168, true, (129961/1000000)⟩, ⟨689, true, (337741/1000000)⟩, ⟨389, true, (19691/50000)⟩, ⟨359, true, (323883/1000000)⟩, ⟨349, true, (94773/250000)⟩, ⟨347, true, (38057/200000)⟩, ⟨178, true, (16879/100000)⟩, ⟨378, true, (10391/50000)⟩, ⟨346, true, (63019/500000)⟩, ⟨47, true, (28093/250000)⟩, ⟨268, true, (101413/1000000)⟩, ⟨46, true, (63621/500000)⟩, ⟨479, true, (95807/1000000)⟩, ⟨14, true, (3571/25000)⟩, ⟨345, true, (5487/40000)⟩, ⟨148, true, (230867/1000000)⟩, ⟨248, true, (143733/1000000)⟩, ⟨356, true, (8991/62500)⟩, ⟨156, true, (314693/1000000)⟩, ⟨145, true, (61297/200000)⟩, ⟨137, true, (314693/1000000)⟩, ⟨56, true, (160279/500000)⟩, ⟨25, true, (18207/50000)⟩, ⟨137, false, (141613/250000)⟩, ⟨469, false, (311047/500000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨358, false, (100631/250000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 19, 22, 23, 24, 30, 31, 34, 36, 37, 38, 39, 40, 43, 45, 48, 49, 51, 54, 55, 58, 61, 64, 68, 72, 76, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130, 131] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [13, 10, 71, 23, 40, 45], ⟨456, false, (12371/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [13, 34, 72, 33, 89, 15], ⟨36, true, (18767/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 66, 37, 13, 92, 39, 91], ⟨27, true, (191891/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [15, 67, 38, 14, 76, 70, 33], ⟨478, true, (115049/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [42, 11, 74, 75, 77, 34, 0], ⟨468, true, (59627/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [52, 13, 74, 76, 77, 23], ⟨356, true, (143959/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [53, 14, 75, 77, 18, 69], ⟨156, false, (605613/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 71, 72, 8, 33, 43, 12], ⟨67, true, (5759/40000)⟩⟩]
def state19 : List Endpoint := [⟨67, true, (5759/40000)⟩, ⟨156, false, (605613/1000000)⟩, ⟨356, true, (143959/1000000)⟩, ⟨468, true, (59627/500000)⟩, ⟨478, true, (115049/1000000)⟩, ⟨27, true, (191891/1000000)⟩, ⟨36, true, (18767/200000)⟩, ⟨456, false, (12371/31250)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [52, 14, 35, 73, 21, 55], ⟨137, false, (545673/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [53, 15, 36, 74, 4, 24, 25], ⟨678, true, (164473/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [49, 69, 37, 19, 38, 15, 96], ⟨17, true, (25489/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 18, 73, 75, 78, 41, 6], ⟨478, true, (59101/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [54, 70, 18, 33, 46, 79, 78], ⟨457, true, (62273/500000)⟩⟩, ⟨.polynomial 0, [10, 100, 90], ⟨25, true, (377891/1000000)⟩⟩, ⟨.polynomial 85, [12, 40, 37], ⟨34, true, (69423/200000)⟩⟩, ⟨.polynomial 50, [13, 7, 85], ⟨37, true, (33081/100000)⟩⟩]
def state20 : List Endpoint := [⟨37, true, (33081/100000)⟩, ⟨34, true, (69423/200000)⟩, ⟨25, true, (377891/1000000)⟩, ⟨457, true, (62273/500000)⟩, ⟨478, true, (59101/500000)⟩, ⟨17, true, (25489/250000)⟩, ⟨678, true, (164473/1000000)⟩, ⟨137, false, (545673/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 51, [14, 101, 19], ⟨38, true, (3897/12500)⟩⟩, ⟨.polynomial 52, [41, 104, 4], ⟨45, true, (164959/500000)⟩⟩, ⟨.polynomial 53, [105, 10, 80], ⟨56, true, (13199/40000)⟩⟩, ⟨.polynomial 54, [103, 97, 13], ⟨235, true, (329959/1000000)⟩⟩, ⟨.polynomial 86, [104, 24, 89], ⟨239, true, (326931/1000000)⟩⟩, ⟨.polynomial 55, [101, 99, 23], ⟨245, true, (189419/500000)⟩⟩, ⟨.polynomial 56, [102, 98, 31], ⟨247, true, (82953/250000)⟩⟩, ⟨.polynomial 87, [64, 48, 38], ⟨128, true, (366507/1000000)⟩⟩]
def state21 : List Endpoint := [⟨128, true, (366507/1000000)⟩, ⟨247, true, (82953/250000)⟩, ⟨245, true, (189419/500000)⟩, ⟨239, true, (326931/1000000)⟩, ⟨235, true, (329959/1000000)⟩, ⟨56, true, (13199/40000)⟩, ⟨45, true, (164959/500000)⟩, ⟨38, true, (3897/12500)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 57, [100, 49, 14], ⟨278, true, (179443/500000)⟩⟩, ⟨.polynomial 59, [36, 93, 85], ⟨359, true, (323997/1000000)⟩⟩, ⟨.polynomial 60, [97, 96, 33], ⟨137, true, (66521/200000)⟩⟩, ⟨.polynomial 61, [98, 30, 42], ⟨138, true, (173943/500000)⟩⟩, ⟨.polynomial 62, [99, 97, 36], ⟨139, true, (93253/250000)⟩⟩, ⟨.polynomial 64, [16, 94, 93], ⟨145, true, (155273/500000)⟩⟩, ⟨.polynomial 65, [95, 57, 36], ⟨149, true, (39059/125000)⟩⟩, ⟨.polynomial 88, [40, 58, 90], ⟨469, true, (334619/1000000)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (334619/1000000)⟩, ⟨149, true, (39059/125000)⟩, ⟨145, true, (155273/500000)⟩, ⟨139, true, (93253/250000)⟩, ⟨138, true, (173943/500000)⟩, ⟨137, true, (66521/200000)⟩, ⟨359, true, (323997/1000000)⟩, ⟨278, true, (179443/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [96, 94, 39], ⟨156, true, (66521/200000)⟩⟩, ⟨.polynomial 89, [54, 39, 91], ⟨189, true, (77091/200000)⟩⟩, ⟨.polynomial 67, [24, 93, 92], ⟨689, true, (350473/1000000)⟩⟩, ⟨.polynomial 90, [117, 114, 14, 66, 84], ⟨234, true, (5091/40000)⟩⟩, ⟨.polynomial 91, [124, 107, 50, 30, 48], ⟨36, true, (93849/1000000)⟩⟩, ⟨.polynomial 68, [66, 9, 110, 109, 50], ⟨358, true, (259/1600)⟩⟩, ⟨.polynomial 4, [110, 107, 12, 109, 85], ⟨356, true, (5759/40000)⟩⟩, ⟨.polynomial 69, [24, 106, 21, 112, 79], ⟨48, true, (51441/250000)⟩⟩]
def state23 : List Endpoint := [⟨48, true, (51441/250000)⟩, ⟨356, true, (5759/40000)⟩, ⟨358, true, (259/1600)⟩, ⟨36, true, (93849/1000000)⟩, ⟨234, true, (5091/40000)⟩, ⟨689, true, (350473/1000000)⟩, ⟨189, true, (77091/200000)⟩, ⟨156, true, (66521/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨48, true, (51441/250000)⟩, ⟨356, true, (5759/40000)⟩, ⟨358, true, (259/1600)⟩, ⟨36, true, (93849/1000000)⟩, ⟨234, true, (5091/40000)⟩, ⟨689, true, (350473/1000000)⟩, ⟨189, true, (77091/200000)⟩, ⟨156, true, (66521/200000)⟩, ⟨469, true, (334619/1000000)⟩, ⟨149, true, (39059/125000)⟩, ⟨145, true, (155273/500000)⟩, ⟨139, true, (93253/250000)⟩, ⟨137, true, (66521/200000)⟩, ⟨359, true, (323997/1000000)⟩, ⟨278, true, (179443/500000)⟩, ⟨128, true, (366507/1000000)⟩, ⟨247, true, (82953/250000)⟩, ⟨245, true, (189419/500000)⟩, ⟨235, true, (329959/1000000)⟩, ⟨56, true, (13199/40000)⟩, ⟨38, true, (3897/12500)⟩, ⟨37, true, (33081/100000)⟩, ⟨25, true, (377891/1000000)⟩, ⟨457, true, (62273/500000)⟩, ⟨478, true, (59101/500000)⟩, ⟨17, true, (25489/250000)⟩, ⟨137, false, (545673/1000000)⟩, ⟨27, true, (191891/1000000)⟩, ⟨456, false, (12371/31250)⟩, ⟨26, true, (15777/125000)⟩, ⟨456, true, (96419/500000)⟩, ⟨368, true, (4997/40000)⟩, ⟨179, true, (24733/200000)⟩, ⟨467, true, (36453/250000)⟩, ⟨135, false, (34513/40000)⟩, ⟨134, false, (138703/200000)⟩, ⟨13, true, (28539/250000)⟩, ⟨389, true, (19691/50000)⟩, ⟨349, true, (94773/250000)⟩, ⟨347, true, (38057/200000)⟩, ⟨378, true, (10391/50000)⟩, ⟨469, false, (311047/500000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨358, false, (100631/250000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 26, 27, 28, 29, 31, 37, 39, 40, 42, 43, 46, 49, 52, 53, 54, 57, 59, 60, 62, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 70, [4, 69, 17, 75, 42], ⟨248, true, (76909/500000)⟩⟩, ⟨.polynomial 6, [77, 70, 76, 11, 43], ⟨148, true, (116051/500000)⟩⟩, ⟨.polynomial 71, [77, 70, 40, 71, 44], ⟨489, true, (71739/500000)⟩⟩, ⟨.polynomial 7, [93, 82, 92, 21, 62], ⟨357, true, (138011/1000000)⟩⟩, ⟨.polynomial 72, [78, 73, 6, 14, 49], ⟨345, true, (143431/1000000)⟩⟩, ⟨.polynomial 73, [7, 73, 18, 74, 47], ⟨589, true, (73833/500000)⟩⟩, ⟨.polynomial 8, [97, 15, 94, 89, 58], ⟨14, true, (144283/1000000)⟩⟩, ⟨.polynomial 92, [98, 13, 95, 22, 59], ⟨18, true, (129101/1000000)⟩⟩]
def state24 : List Endpoint := [⟨18, true, (129101/1000000)⟩, ⟨14, true, (144283/1000000)⟩, ⟨589, true, (73833/500000)⟩, ⟨345, true, (143431/1000000)⟩, ⟨357, true, (138011/1000000)⟩, ⟨489, true, (71739/500000)⟩, ⟨148, true, (116051/500000)⟩, ⟨248, true, (76909/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 9, [44, 73, 96, 82, 57], ⟨15, true, (114297/1000000)⟩⟩, ⟨.polynomial 93, [91, 72, 89, 17, 37], ⟨269, true, (72077/500000)⟩⟩, ⟨.polynomial 74, [95, 70, 24, 80, 58], ⟨279, true, (74633/500000)⟩⟩, ⟨.polynomial 75, [92, 71, 0, 8, 62], ⟨479, true, (98091/1000000)⟩⟩, ⟨.polynomial 14, [7, 99, 81, 15, 87, 31, 62], ⟨46, true, (131059/1000000)⟩⟩, ⟨.polynomial 76, [82, 99, 15, 95, 88, 93, 55], ⟨268, true, (52863/500000)⟩⟩, ⟨.polynomial 77, [13, 85, 11, 100, 95, 45, 65], ⟨346, true, (65243/500000)⟩⟩, ⟨.polynomial 78, [36, 13, 55, 8, 35, 82, 50], ⟨78, true, (48939/250000)⟩⟩]
def state25 : List Endpoint := [⟨78, true, (48939/250000)⟩, ⟨346, true, (65243/500000)⟩, ⟨268, true, (52863/500000)⟩, ⟨46, true, (131059/1000000)⟩, ⟨479, true, (98091/1000000)⟩, ⟨279, true, (74633/500000)⟩, ⟨269, true, (72077/500000)⟩, ⟨15, true, (114297/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [76, 92, 53, 83, 86, 14, 62], ⟨378, true, (212597/1000000)⟩⟩, ⟨.polynomial 79, [77, 27, 11, 84, 79, 15, 63], ⟨578, true, (27201/200000)⟩⟩, ⟨.polynomial 94, [108, 85, 9, 57, 54, 41, 52], ⟨47, true, (116487/1000000)⟩⟩, ⟨.polynomial 80, [88, 31, 21, 86, 94, 85, 61], ⟨178, true, (178547/1000000)⟩⟩, ⟨.polynomial 95, [110, 52, 11, 90, 56, 82, 54], ⟨79, true, (124091/1000000)⟩⟩, ⟨.polynomial 81, [25, 81, 37, 58, 106, 18, 72], ⟨347, true, (104153/500000)⟩⟩, ⟨.polynomial 82, [51, 9, 104], ⟨24, true, (14011/40000)⟩⟩, ⟨.polynomial 96, [7, 2, 83], ⟨89, true, (412847/1000000)⟩⟩]
def state26 : List Endpoint := [⟨89, true, (412847/1000000)⟩, ⟨24, true, (14011/40000)⟩, ⟨347, true, (104153/500000)⟩, ⟨79, true, (124091/1000000)⟩, ⟨178, true, (178547/1000000)⟩, ⟨47, true, (116487/1000000)⟩, ⟨578, true, (27201/200000)⟩, ⟨378, true, (212597/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 31, [110, 104, 25], ⟨235, true, (13199/40000)⟩⟩, ⟨.polynomial 97, [111, 15, 96], ⟨239, true, (165077/500000)⟩⟩, ⟨.polynomial 35, [4, 96, 14], ⟨349, true, (399397/1000000)⟩⟩, ⟨.polynomial 36, [23, 97, 89], ⟨359, true, (324011/1000000)⟩⟩, ⟨.polynomial 40, [11, 98, 88], ⟨389, true, (398597/1000000)⟩⟩, ⟨.polynomial 83, [62, 17, 90], ⟨469, true, (336903/1000000)⟩⟩, ⟨.polynomial 84, [10, 62, 90], ⟨189, true, (98803/250000)⟩⟩, ⟨.polynomial 43, [36, 75], ⟨168, true, (6743/50000)⟩⟩]
def state27 : List Endpoint := [⟨168, true, (6743/50000)⟩, ⟨189, true, (98803/250000)⟩, ⟨469, true, (336903/1000000)⟩, ⟨389, true, (398597/1000000)⟩, ⟨359, true, (324011/1000000)⟩, ⟨349, true, (399397/1000000)⟩, ⟨239, true, (165077/500000)⟩, ⟨235, true, (13199/40000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 46, [23], ⟨13, true, (114297/1000000)⟩⟩, ⟨.polynomial 47, [43], ⟨134, false, (344727/500000)⟩⟩, ⟨.polynomial 48, [29], ⟨135, false, (856569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [94, 114, 124, 62, 125, 10], ⟨357, true, (69007/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [94, 22, 123, 65, 29, 119, 34], ⟨146, true, (7051/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [95, 23, 124, 66, 18, 53, 61], ⟨467, true, (1517/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [95, 39, 57, 41, 126, 49, 103], ⟨169, true, (24853/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [95, 70, 126, 42, 64, 51, 19], ⟨167, true, (151729/1000000)⟩⟩]
def state28 : List Endpoint := [⟨167, true, (151729/1000000)⟩, ⟨169, true, (24853/125000)⟩, ⟨467, true, (1517/10000)⟩, ⟨146, true, (7051/31250)⟩, ⟨357, true, (69007/500000)⟩, ⟨135, false, (856569/1000000)⟩, ⟨134, false, (344727/500000)⟩, ⟨13, true, (114297/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨167, true, (151729/1000000)⟩, ⟨169, true, (24853/125000)⟩, ⟨467, true, (1517/10000)⟩, ⟨146, true, (7051/31250)⟩, ⟨357, true, (69007/500000)⟩, ⟨135, false, (856569/1000000)⟩, ⟨134, false, (344727/500000)⟩, ⟨13, true, (114297/1000000)⟩, ⟨168, true, (6743/50000)⟩, ⟨189, true, (98803/250000)⟩, ⟨469, true, (336903/1000000)⟩, ⟨389, true, (398597/1000000)⟩, ⟨359, true, (324011/1000000)⟩, ⟨349, true, (399397/1000000)⟩, ⟨239, true, (165077/500000)⟩, ⟨89, true, (412847/1000000)⟩, ⟨24, true, (14011/40000)⟩, ⟨347, true, (104153/500000)⟩, ⟨178, true, (178547/1000000)⟩, ⟨47, true, (116487/1000000)⟩, ⟨578, true, (27201/200000)⟩, ⟨78, true, (48939/250000)⟩, ⟨346, true, (65243/500000)⟩, ⟨268, true, (52863/500000)⟩, ⟨46, true, (131059/1000000)⟩, ⟨479, true, (98091/1000000)⟩, ⟨269, true, (72077/500000)⟩, ⟨15, true, (114297/1000000)⟩, ⟨18, true, (129101/1000000)⟩, ⟨14, true, (144283/1000000)⟩, ⟨345, true, (143431/1000000)⟩, ⟨148, true, (116051/500000)⟩, ⟨248, true, (76909/500000)⟩, ⟨48, true, (51441/250000)⟩, ⟨356, true, (5759/40000)⟩, ⟨689, true, (350473/1000000)⟩, ⟨156, true, (66521/200000)⟩, ⟨145, true, (155273/500000)⟩, ⟨137, true, (66521/200000)⟩, ⟨245, true, (189419/500000)⟩, ⟨56, true, (13199/40000)⟩, ⟨25, true, (377891/1000000)⟩, ⟨478, true, (59101/500000)⟩, ⟨137, false, (545673/1000000)⟩, ⟨456, true, (96419/500000)⟩, ⟨469, false, (311047/500000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨358, false, (100631/250000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 38, 39, 40, 41, 45, 47, 50, 52, 57, 59, 62, 64, 66, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [59, 20, 21, 93, 92, 69, 9], ⟨179, true, (62653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [59, 45, 85, 87, 96, 30, 28], ⟨16, true, (102997/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [59, 12, 28, 88, 90, 81, 13], ⟨368, true, (15679/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [58, 38, 29, 26, 42, 76, 75], ⟨456, true, (103659/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 7, 81, 26, 100, 20, 99], ⟨26, true, (127703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 41, 82, 39, 99, 12], ⟨36, true, (591/6250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 42, 83, 40, 52, 57], ⟨456, false, (196979/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 77, 45, 11, 103, 48, 102], ⟨27, true, (101811/500000)⟩⟩]
def state29 : List Endpoint := [⟨27, true, (101811/500000)⟩, ⟨456, false, (196979/500000)⟩, ⟨36, true, (591/6250)⟩, ⟨26, true, (127703/1000000)⟩, ⟨456, true, (103659/500000)⟩, ⟨368, true, (15679/125000)⟩, ⟨16, true, (102997/1000000)⟩, ⟨179, true, (62653/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [51, 8, 84, 85, 87, 39, 50], ⟨468, true, (60501/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [62, 10, 84, 86, 87, 21], ⟨356, true, (143977/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [63, 11, 85, 87, 15, 79], ⟨156, false, (601127/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 10, 36, 82, 44, 39, 26], ⟨78, true, (41071/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [62, 11, 37, 83, 18, 65], ⟨137, false, (5399/10000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [63, 12, 38, 84, 4, 21, 48], ⟨678, true, (42273/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [59, 79, 39, 16, 43, 12, 106], ⟨17, true, (51121/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 15, 83, 85, 88, 46, 6], ⟨478, true, (29713/250000)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (29713/250000)⟩, ⟨17, true, (51121/500000)⟩, ⟨678, true, (42273/250000)⟩, ⟨137, false, (5399/10000)⟩, ⟨78, true, (41071/200000)⟩, ⟨156, false, (601127/1000000)⟩, ⟨356, true, (143977/1000000)⟩, ⟨468, true, (60501/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [65, 34, 36, 86, 56, 14, 107], ⟨67, true, (36889/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [65, 81, 16, 35, 54, 90, 89], ⟨457, true, (62573/500000)⟩⟩, ⟨.polynomial 0, [10, 111, 101], ⟨25, true, (194811/500000)⟩⟩, ⟨.polynomial 85, [13, 43, 41], ⟨34, true, (71221/200000)⟩⟩, ⟨.polynomial 50, [14, 3, 96], ⟨37, true, (83779/250000)⟩⟩, ⟨.polynomial 52, [40, 114, 3], ⟨45, true, (334633/1000000)⟩⟩, ⟨.polynomial 53, [115, 5, 90], ⟨56, true, (83389/250000)⟩⟩, ⟨.polynomial 55, [109, 107, 19], ⟨245, true, (196659/500000)⟩⟩]
def state31 : List Endpoint := [⟨245, true, (196659/500000)⟩, ⟨56, true, (83389/250000)⟩, ⟨45, true, (334633/1000000)⟩, ⟨37, true, (83779/250000)⟩, ⟨34, true, (71221/200000)⟩, ⟨25, true, (194811/500000)⟩, ⟨457, true, (62573/500000)⟩, ⟨67, true, (36889/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨245, true, (196659/500000)⟩, ⟨56, true, (83389/250000)⟩, ⟨45, true, (334633/1000000)⟩, ⟨37, true, (83779/250000)⟩, ⟨34, true, (71221/200000)⟩, ⟨25, true, (194811/500000)⟩, ⟨457, true, (62573/500000)⟩, ⟨478, true, (29713/250000)⟩, ⟨17, true, (51121/500000)⟩, ⟨678, true, (42273/250000)⟩, ⟨137, false, (5399/10000)⟩, ⟨78, true, (41071/200000)⟩, ⟨356, true, (143977/1000000)⟩, ⟨456, false, (196979/500000)⟩, ⟨26, true, (127703/1000000)⟩, ⟨456, true, (103659/500000)⟩, ⟨368, true, (15679/125000)⟩, ⟨179, true, (62653/500000)⟩, ⟨167, true, (151729/1000000)⟩, ⟨169, true, (24853/125000)⟩, ⟨467, true, (1517/10000)⟩, ⟨357, true, (69007/500000)⟩, ⟨135, false, (856569/1000000)⟩, ⟨134, false, (344727/500000)⟩, ⟨13, true, (114297/1000000)⟩, ⟨168, true, (6743/50000)⟩, ⟨389, true, (398597/1000000)⟩, ⟨349, true, (399397/1000000)⟩, ⟨239, true, (165077/500000)⟩, ⟨347, true, (104153/500000)⟩, ⟨178, true, (178547/1000000)⟩, ⟨268, true, (52863/500000)⟩, ⟨479, true, (98091/1000000)⟩, ⟨345, true, (143431/1000000)⟩, ⟨248, true, (76909/500000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨358, false, (100631/250000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 17, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 35, 37, 38, 41, 42, 47, 49, 54, 56, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 56, [75, 71, 20], ⟨247, true, (3377/10000)⟩⟩, ⟨.polynomial 87, [37, 32, 26], ⟨128, true, (375719/1000000)⟩⟩, ⟨.polynomial 57, [73, 33, 11], ⟨278, true, (183909/500000)⟩⟩, ⟨.polynomial 59, [24, 66, 58], ⟨359, true, (162007/500000)⟩⟩, ⟨.polynomial 60, [70, 69, 22], ⟨137, true, (337729/1000000)⟩⟩, ⟨.polynomial 61, [71, 21, 30], ⟨138, true, (88323/250000)⟩⟩, ⟨.polynomial 62, [72, 70, 25], ⟨139, true, (48103/125000)⟩⟩, ⟨.polynomial 64, [13, 67, 66], ⟨145, true, (155573/500000)⟩⟩]
def state32 : List Endpoint := [⟨145, true, (155573/500000)⟩, ⟨139, true, (48103/125000)⟩, ⟨138, true, (88323/250000)⟩, ⟨137, true, (337729/1000000)⟩, ⟨359, true, (162007/500000)⟩, ⟨278, true, (183909/500000)⟩, ⟨128, true, (375719/1000000)⟩, ⟨247, true, (3377/10000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 65, [68, 40, 25], ⟨149, true, (316397/1000000)⟩⟩, ⟨.polynomial 88, [29, 41, 63], ⟨469, true, (342791/1000000)⟩⟩, ⟨.polynomial 66, [69, 67, 28], ⟨156, true, (337729/1000000)⟩⟩, ⟨.polynomial 89, [41, 28, 64], ⟨189, true, (396853/1000000)⟩⟩, ⟨.polynomial 67, [21, 66, 65], ⟨689, true, (88773/250000)⟩⟩, ⟨.polynomial 90, [90, 87, 41, 47, 57], ⟨234, true, (131603/1000000)⟩⟩, ⟨.polynomial 91, [97, 80, 38, 26, 36], ⟨36, true, (94561/1000000)⟩⟩, ⟨.polynomial 68, [48, 9, 83, 82, 38], ⟨358, true, (16711/100000)⟩⟩]
def state33 : List Endpoint := [⟨358, true, (16711/100000)⟩, ⟨36, true, (94561/1000000)⟩, ⟨234, true, (131603/1000000)⟩, ⟨689, true, (88773/250000)⟩, ⟨189, true, (396853/1000000)⟩, ⟨156, true, (337729/1000000)⟩, ⟨469, true, (342791/1000000)⟩, ⟨149, true, (316397/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 4, [83, 80, 12, 82, 58], ⟨356, true, (71989/500000)⟩⟩, ⟨.polynomial 69, [21, 79, 19, 85, 52], ⟨48, true, (20993/100000)⟩⟩, ⟨.polynomial 70, [4, 80, 18, 86, 53], ⟨248, true, (79767/500000)⟩⟩, ⟨.polynomial 6, [88, 81, 87, 11, 54], ⟨148, true, (58071/250000)⟩⟩, ⟨.polynomial 71, [88, 81, 47, 82, 55], ⟨489, true, (2993/20000)⟩⟩, ⟨.polynomial 72, [88, 83, 5, 13, 59], ⟨345, true, (145587/1000000)⟩⟩, ⟨.polynomial 73, [6, 83, 18, 84, 57], ⟨589, true, (149263/1000000)⟩⟩, ⟨.polynomial 8, [107, 14, 104, 99, 68], ⟨14, true, (36239/250000)⟩⟩]
def state34 : List Endpoint := [⟨14, true, (36239/250000)⟩, ⟨589, true, (149263/1000000)⟩, ⟨345, true, (145587/1000000)⟩, ⟨489, true, (2993/20000)⟩, ⟨148, true, (58071/250000)⟩, ⟨248, true, (79767/500000)⟩, ⟨48, true, (20993/100000)⟩, ⟨356, true, (71989/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 92, [108, 12, 105, 22, 69], ⟨18, true, (829/6250)⟩⟩, ⟨.polynomial 9, [49, 83, 106, 92, 67], ⟨15, true, (114317/1000000)⟩⟩, ⟨.polynomial 93, [101, 82, 99, 16, 39], ⟨269, true, (146783/1000000)⟩⟩, ⟨.polynomial 98, [30, 80, 38, 90, 68], ⟨79, true, (126471/1000000)⟩⟩, ⟨.polynomial 74, [106, 81, 25, 91, 69], ⟨279, true, (37839/250000)⟩⟩, ⟨.polynomial 75, [103, 82, 0, 8, 73], ⟨479, true, (99499/1000000)⟩⟩, ⟨.polynomial 14, [8, 110, 92, 15, 98, 31, 73], ⟨46, true, (132549/1000000)⟩⟩, ⟨.polynomial 76, [93, 110, 15, 106, 99, 104, 66], ⟨268, true, (107317/1000000)⟩⟩]
def state35 : List Endpoint := [⟨268, true, (107317/1000000)⟩, ⟨46, true, (132549/1000000)⟩, ⟨479, true, (99499/1000000)⟩, ⟨279, true, (37839/250000)⟩, ⟨79, true, (126471/1000000)⟩, ⟨269, true, (146783/1000000)⟩, ⟨15, true, (114317/1000000)⟩, ⟨18, true, (829/6250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 77, [13, 96, 11, 111, 106, 48, 76], ⟨346, true, (132149/1000000)⟩⟩, ⟨.polynomial 23, [86, 102, 59, 93, 96, 13, 72], ⟨378, true, (106787/500000)⟩⟩, ⟨.polynomial 79, [87, 26, 11, 94, 89, 14, 73], ⟨578, true, (68237/500000)⟩⟩, ⟨.polynomial 94, [118, 95, 9, 64, 59, 41, 57], ⟨47, true, (14981/125000)⟩⟩, ⟨.polynomial 80, [98, 31, 20, 96, 104, 95, 71], ⟨178, true, (2839/15625)⟩⟩, ⟨.polynomial 81, [23, 90, 36, 63, 115, 16, 81], ⟨347, true, (107609/500000)⟩⟩, ⟨.polynomial 82, [52, 7, 113], ⟨24, true, (88313/250000)⟩⟩, ⟨.polynomial 96, [50, 11, 92], ⟨89, true, (212413/500000)⟩⟩]
def state36 : List Endpoint := [⟨89, true, (212413/500000)⟩, ⟨24, true, (88313/250000)⟩, ⟨347, true, (107609/500000)⟩, ⟨178, true, (2839/15625)⟩, ⟨47, true, (14981/125000)⟩, ⟨578, true, (68237/500000)⟩, ⟨378, true, (106787/500000)⟩, ⟨346, true, (132149/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨89, true, (212413/500000)⟩, ⟨24, true, (88313/250000)⟩, ⟨347, true, (107609/500000)⟩, ⟨178, true, (2839/15625)⟩, ⟨47, true, (14981/125000)⟩, ⟨578, true, (68237/500000)⟩, ⟨378, true, (106787/500000)⟩, ⟨346, true, (132149/1000000)⟩, ⟨268, true, (107317/1000000)⟩, ⟨46, true, (132549/1000000)⟩, ⟨479, true, (99499/1000000)⟩, ⟨269, true, (146783/1000000)⟩, ⟨15, true, (114317/1000000)⟩, ⟨18, true, (829/6250)⟩, ⟨14, true, (36239/250000)⟩, ⟨345, true, (145587/1000000)⟩, ⟨148, true, (58071/250000)⟩, ⟨248, true, (79767/500000)⟩, ⟨48, true, (20993/100000)⟩, ⟨356, true, (71989/500000)⟩, ⟨36, true, (94561/1000000)⟩, ⟨689, true, (88773/250000)⟩, ⟨156, true, (337729/1000000)⟩, ⟨145, true, (155573/500000)⟩, ⟨139, true, (48103/125000)⟩, ⟨137, true, (337729/1000000)⟩, ⟨359, true, (162007/500000)⟩, ⟨247, true, (3377/10000)⟩, ⟨245, true, (196659/500000)⟩, ⟨56, true, (83389/250000)⟩, ⟨25, true, (194811/500000)⟩, ⟨478, true, (29713/250000)⟩, ⟨17, true, (51121/500000)⟩, ⟨137, false, (5399/10000)⟩, ⟨78, true, (41071/200000)⟩, ⟨26, true, (127703/1000000)⟩, ⟨456, true, (103659/500000)⟩, ⟨368, true, (15679/125000)⟩, ⟨179, true, (62653/500000)⟩, ⟨467, true, (1517/10000)⟩, ⟨357, true, (69007/500000)⟩, ⟨134, false, (344727/500000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨358, false, (100631/250000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 20, 21, 22, 23, 25, 27, 29, 32, 33, 35, 36, 39, 40, 41, 45, 47, 48, 50, 51, 54, 55, 56, 57, 60, 61, 63, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 97, [86, 11, 71], ⟨239, true, (332783/1000000)⟩⟩, ⟨.polynomial 99, [42, 25, 47], ⟨349, false, (155333/200000)⟩⟩, ⟨.polynomial 35, [4, 72, 12], ⟨349, true, (407717/1000000)⟩⟩, ⟨.polynomial 40, [9, 73, 63], ⟨389, true, (199787/500000)⟩⟩, ⟨.polynomial 83, [43, 14, 65], ⟨469, true, (344199/1000000)⟩⟩, ⟨.polynomial 84, [8, 43, 65], ⟨189, true, (200001/500000)⟩⟩, ⟨.polynomial 43, [27, 50], ⟨168, true, (68319/500000)⟩⟩, ⟨.polynomial 46, [19], ⟨13, true, (114317/1000000)⟩⟩]
def state37 : List Endpoint := [⟨13, true, (114317/1000000)⟩, ⟨168, true, (68319/500000)⟩, ⟨189, true, (200001/500000)⟩, ⟨469, true, (344199/1000000)⟩, ⟨389, true, (199787/500000)⟩, ⟨349, true, (407717/1000000)⟩, ⟨349, false, (155333/200000)⟩, ⟨239, true, (332783/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 47, [31], ⟨134, false, (344427/500000)⟩⟩, ⟨.polynomial 48, [24], ⟨135, false, (854413/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [68, 18, 97, 45, 24, 93, 26], ⟨146, true, (113157/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [69, 19, 98, 46, 15, 38, 42], ⟨467, true, (38611/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [69, 31, 41, 32, 100, 36, 77], ⟨169, true, (40897/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [69, 50, 100, 33, 45, 38, 16], ⟨167, true, (76681/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [69, 19, 48, 103, 102, 79, 8], ⟨179, true, (62909/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [69, 51, 95, 97, 106, 29, 27], ⟨16, true, (25773/250000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (25773/250000)⟩, ⟨179, true, (62909/500000)⟩, ⟨167, true, (76681/500000)⟩, ⟨169, true, (40897/200000)⟩, ⟨467, true, (38611/250000)⟩, ⟨146, true, (113157/500000)⟩, ⟨135, false, (854413/1000000)⟩, ⟨134, false, (344427/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [69, 11, 27, 98, 100, 91, 12], ⟨368, true, (25107/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [68, 38, 28, 25, 45, 86, 85], ⟨456, true, (53673/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 7, 91, 25, 110, 19, 109], ⟨26, true, (25627/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [10, 8, 92, 26, 17, 65], ⟨469, false, (61337/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [10, 42, 93, 39, 110, 12], ⟨36, true, (94803/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [11, 43, 94, 40, 63, 68], ⟨456, false, (6127/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 88, 47, 62, 114, 52, 113], ⟨27, true, (210247/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [56, 9, 95, 96, 98, 39, 54], ⟨468, true, (24289/200000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (24289/200000)⟩, ⟨27, true, (210247/1000000)⟩, ⟨456, false, (6127/15625)⟩, ⟨36, true, (94803/1000000)⟩, ⟨469, false, (61337/100000)⟩, ⟨26, true, (25627/200000)⟩, ⟨456, true, (53673/250000)⟩, ⟨368, true, (25107/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [73, 11, 95, 97, 14, 89], ⟨156, false, (29979/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [71, 10, 35, 92, 43, 38, 25], ⟨78, true, (210807/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [72, 11, 36, 93, 17, 75], ⟨137, false, (33593/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [73, 12, 37, 94, 3, 20, 48], ⟨678, true, (4267/25000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 89, 38, 16, 42, 12, 116], ⟨17, true, (51257/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 15, 93, 95, 98, 45, 5], ⟨478, true, (14877/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [75, 33, 35, 96, 59, 14, 117], ⟨67, true, (149323/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [75, 91, 16, 34, 54, 100, 99], ⟨457, true, (25047/200000)⟩⟩]
def state40 : List Endpoint := [⟨457, true, (25047/200000)⟩, ⟨67, true, (149323/1000000)⟩, ⟨478, true, (14877/125000)⟩, ⟨17, true, (51257/500000)⟩, ⟨678, true, (4267/25000)⟩, ⟨137, false, (33593/62500)⟩, ⟨78, true, (210807/1000000)⟩, ⟨156, false, (29979/50000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨457, true, (25047/200000)⟩, ⟨67, true, (149323/1000000)⟩, ⟨478, true, (14877/125000)⟩, ⟨17, true, (51257/500000)⟩, ⟨678, true, (4267/25000)⟩, ⟨137, false, (33593/62500)⟩, ⟨78, true, (210807/1000000)⟩, ⟨27, true, (210247/1000000)⟩, ⟨456, false, (6127/15625)⟩, ⟨36, true, (94803/1000000)⟩, ⟨26, true, (25627/200000)⟩, ⟨456, true, (53673/250000)⟩, ⟨368, true, (25107/200000)⟩, ⟨179, true, (62909/500000)⟩, ⟨167, true, (76681/500000)⟩, ⟨169, true, (40897/200000)⟩, ⟨467, true, (38611/250000)⟩, ⟨135, false, (854413/1000000)⟩, ⟨134, false, (344427/500000)⟩, ⟨13, true, (114317/1000000)⟩, ⟨168, true, (68319/500000)⟩, ⟨389, true, (199787/500000)⟩, ⟨349, true, (407717/1000000)⟩, ⟨239, true, (332783/1000000)⟩, ⟨347, true, (107609/500000)⟩, ⟨178, true, (2839/15625)⟩, ⟨47, true, (14981/125000)⟩, ⟨346, true, (132149/1000000)⟩, ⟨268, true, (107317/1000000)⟩, ⟨46, true, (132549/1000000)⟩, ⟨479, true, (99499/1000000)⟩, ⟨15, true, (114317/1000000)⟩, ⟨345, true, (145587/1000000)⟩, ⟨248, true, (79767/500000)⟩, ⟨356, true, (71989/500000)⟩, ⟨359, true, (162007/500000)⟩, ⟨357, true, (69007/500000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨358, false, (100631/250000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 28, 29, 31, 34, 35, 36, 39, 40, 41, 42, 44, 47, 49, 51, 58, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 0, [7, 84, 74], ⟨25, true, (396247/1000000)⟩⟩, ⟨.polynomial 85, [10, 30, 28], ⟨34, true, (359501/1000000)⟩⟩, ⟨.polynomial 50, [11, 3, 69], ⟨37, true, (168563/500000)⟩⟩, ⟨.polynomial 52, [29, 87, 3], ⟨45, true, (338083/1000000)⟩⟩, ⟨.polynomial 53, [88, 5, 63], ⟨56, true, (335323/1000000)⟩⟩, ⟨.polynomial 55, [82, 80, 16], ⟨245, true, (100173/250000)⟩⟩, ⟨.polynomial 56, [83, 79, 22], ⟨247, true, (85111/250000)⟩⟩, ⟨.polynomial 87, [45, 35, 27], ⟨128, true, (23693/62500)⟩⟩]
def state41 : List Endpoint := [⟨128, true, (23693/62500)⟩, ⟨247, true, (85111/250000)⟩, ⟨245, true, (100173/250000)⟩, ⟨56, true, (335323/1000000)⟩, ⟨45, true, (338083/1000000)⟩, ⟨37, true, (168563/500000)⟩, ⟨34, true, (359501/1000000)⟩, ⟨25, true, (396247/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 57, [81, 36, 12], ⟨278, true, (370997/1000000)⟩⟩, ⟨.polynomial 60, [77, 76, 23], ⟨137, true, (169681/500000)⟩⟩, ⟨.polynomial 61, [78, 22, 30], ⟨138, true, (355173/1000000)⟩⟩, ⟨.polynomial 62, [79, 77, 26], ⟨139, true, (78097/200000)⟩⟩, ⟨.polynomial 64, [12, 74, 73], ⟨145, true, (62247/200000)⟩⟩, ⟨.polynomial 65, [75, 43, 26], ⟨149, true, (318317/1000000)⟩⟩, ⟨.polynomial 88, [30, 44, 70], ⟨469, true, (346943/1000000)⟩⟩, ⟨.polynomial 66, [76, 74, 29], ⟨156, true, (169681/500000)⟩⟩]
def state42 : List Endpoint := [⟨156, true, (169681/500000)⟩, ⟨469, true, (346943/1000000)⟩, ⟨149, true, (318317/1000000)⟩, ⟨145, true, (62247/200000)⟩, ⟨139, true, (78097/200000)⟩, ⟨138, true, (355173/1000000)⟩, ⟨137, true, (169681/500000)⟩, ⟨278, true, (370997/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 89, [41, 29, 71], ⟨189, true, (200257/500000)⟩⟩, ⟨.polynomial 67, [21, 73, 72], ⟨689, true, (8917/25000)⟩⟩, ⟨.polynomial 90, [97, 94, 41, 51, 64], ⟨234, true, (26847/200000)⟩⟩, ⟨.polynomial 68, [51, 8, 89, 88, 37], ⟨358, true, (168759/1000000)⟩⟩, ⟨.polynomial 69, [18, 84, 16, 90, 57], ⟨48, true, (21201/100000)⟩⟩, ⟨.polynomial 70, [2, 85, 15, 91, 58], ⟨248, true, (6503/40000)⟩⟩, ⟨.polynomial 6, [93, 86, 92, 9, 59], ⟨148, true, (232311/1000000)⟩⟩, ⟨.polynomial 71, [93, 86, 45, 87, 60], ⟨489, true, (76089/500000)⟩⟩]
def state43 : List Endpoint := [⟨489, true, (76089/500000)⟩, ⟨148, true, (232311/1000000)⟩, ⟨248, true, (6503/40000)⟩, ⟨48, true, (21201/100000)⟩, ⟨358, true, (168759/1000000)⟩, ⟨234, true, (26847/200000)⟩, ⟨689, true, (8917/25000)⟩, ⟨189, true, (200257/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 100, [109, 84, 55, 59, 41], ⟨59, true, (118891/1000000)⟩⟩, ⟨.polynomial 72, [94, 89, 5, 12, 65], ⟨345, true, (73123/500000)⟩⟩, ⟨.polynomial 73, [6, 89, 61, 90, 63], ⟨589, true, (37441/250000)⟩⟩, ⟨.polynomial 8, [113, 13, 110, 105, 74], ⟨14, true, (72643/500000)⟩⟩, ⟨.polynomial 92, [114, 11, 111, 20, 75], ⟨18, true, (66923/500000)⟩⟩, ⟨.polynomial 9, [48, 89, 112, 98, 73], ⟨15, true, (1429/12500)⟩⟩, ⟨.polynomial 93, [107, 88, 105, 15, 38], ⟨269, true, (148453/1000000)⟩⟩, ⟨.polynomial 98, [28, 86, 37, 96, 74], ⟨79, true, (128217/1000000)⟩⟩]
def state44 : List Endpoint := [⟨79, true, (128217/1000000)⟩, ⟨269, true, (148453/1000000)⟩, ⟨15, true, (1429/12500)⟩, ⟨18, true, (66923/500000)⟩, ⟨14, true, (72643/500000)⟩, ⟨589, true, (37441/250000)⟩, ⟨345, true, (73123/500000)⟩, ⟨59, true, (118891/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 74, [112, 87, 23, 97, 75], ⟨279, true, (1521/10000)⟩⟩, ⟨.polynomial 75, [109, 88, 0, 9, 79], ⟨479, true, (20013/200000)⟩⟩, ⟨.polynomial 14, [8, 116, 98, 43, 104, 29, 79], ⟨46, true, (66583/500000)⟩⟩, ⟨.polynomial 76, [99, 116, 15, 112, 105, 110, 72], ⟨268, true, (53909/500000)⟩⟩, ⟨.polynomial 101, [31, 24, 94, 55, 11, 104, 53], ⟨69, true, (203519/1000000)⟩⟩, ⟨.polynomial 77, [15, 103, 13, 118, 113, 49, 83], ⟨346, true, (66411/500000)⟩⟩, ⟨.polynomial 23, [93, 109, 59, 100, 103, 15, 79], ⟨378, true, (53443/250000)⟩⟩, ⟨.polynomial 79, [94, 26, 12, 101, 96, 16, 80], ⟨578, true, (27319/200000)⟩⟩]
def state45 : List Endpoint := [⟨578, true, (27319/200000)⟩, ⟨378, true, (53443/250000)⟩, ⟨346, true, (66411/500000)⟩, ⟨69, true, (203519/1000000)⟩, ⟨268, true, (53909/500000)⟩, ⟨46, true, (66583/500000)⟩, ⟨479, true, (20013/200000)⟩, ⟨279, true, (1521/10000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 94, [125, 102, 10, 64, 59, 40, 57], ⟨47, true, (121091/1000000)⟩⟩, ⟨.polynomial 80, [105, 31, 21, 103, 111, 102, 78], ⟨178, true, (182693/1000000)⟩⟩, ⟨.polynomial 81, [23, 97, 35, 63, 122, 18, 88], ⟨347, true, (21793/100000)⟩⟩, ⟨.polynomial 82, [53, 8, 120], ⟨24, true, (354301/1000000)⟩⟩, ⟨.polynomial 96, [50, 12, 99], ⟨89, true, (54003/125000)⟩⟩, ⟨.polynomial 97, [126, 14, 111], ⟨239, true, (334453/1000000)⟩⟩, ⟨.polynomial 34, [119, 10, 50], ⟨278, true, (185749/500000)⟩⟩, ⟨.polynomial 99, [65, 35, 88], ⟨349, false, (192601/250000)⟩⟩]
def state46 : List Endpoint := [⟨349, false, (192601/250000)⟩, ⟨278, true, (185749/500000)⟩, ⟨239, true, (334453/1000000)⟩, ⟨89, true, (54003/125000)⟩, ⟨24, true, (354301/1000000)⟩, ⟨347, true, (21793/100000)⟩, ⟨178, true, (182693/1000000)⟩, ⟨47, true, (121091/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨349, false, (192601/250000)⟩, ⟨278, true, (185749/500000)⟩, ⟨239, true, (334453/1000000)⟩, ⟨89, true, (54003/125000)⟩, ⟨24, true, (354301/1000000)⟩, ⟨347, true, (21793/100000)⟩, ⟨178, true, (182693/1000000)⟩, ⟨47, true, (121091/1000000)⟩, ⟨578, true, (27319/200000)⟩, ⟨378, true, (53443/250000)⟩, ⟨346, true, (66411/500000)⟩, ⟨69, true, (203519/1000000)⟩, ⟨268, true, (53909/500000)⟩, ⟨46, true, (66583/500000)⟩, ⟨479, true, (20013/200000)⟩, ⟨279, true, (1521/10000)⟩, ⟨269, true, (148453/1000000)⟩, ⟨15, true, (1429/12500)⟩, ⟨18, true, (66923/500000)⟩, ⟨14, true, (72643/500000)⟩, ⟨345, true, (73123/500000)⟩, ⟨148, true, (232311/1000000)⟩, ⟨248, true, (6503/40000)⟩, ⟨48, true, (21201/100000)⟩, ⟨689, true, (8917/25000)⟩, ⟨156, true, (169681/500000)⟩, ⟨145, true, (62247/200000)⟩, ⟨139, true, (78097/200000)⟩, ⟨137, true, (169681/500000)⟩, ⟨247, true, (85111/250000)⟩, ⟨245, true, (100173/250000)⟩, ⟨56, true, (335323/1000000)⟩, ⟨25, true, (396247/1000000)⟩, ⟨478, true, (14877/125000)⟩, ⟨17, true, (51257/500000)⟩, ⟨137, false, (33593/62500)⟩, ⟨78, true, (210807/1000000)⟩, ⟨36, true, (94803/1000000)⟩, ⟨26, true, (25627/200000)⟩, ⟨456, true, (53673/250000)⟩, ⟨368, true, (25107/200000)⟩, ⟨179, true, (62909/500000)⟩, ⟨467, true, (38611/250000)⟩, ⟨356, true, (71989/500000)⟩, ⟨359, true, (162007/500000)⟩, ⟨357, true, (69007/500000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 25, 26, 27, 30, 32, 35, 36, 38, 41, 42, 43, 47, 50, 51, 53, 54, 57, 58, 59, 60, 61, 64, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 35, [5, 73, 14], ⟨349, true, (82199/200000)⟩⟩, ⟨.polynomial 40, [10, 74, 64], ⟨389, true, (99943/250000)⟩⟩, ⟨.polynomial 83, [44, 16, 66], ⟨469, true, (347509/1000000)⟩⟩, ⟨.polynomial 84, [9, 44, 66], ⟨189, true, (401511/1000000)⟩⟩, ⟨.polynomial 43, [28, 52], ⟨168, true, (137249/1000000)⟩⟩, ⟨.polynomial 46, [22], ⟨13, true, (1429/12500)⟩⟩, ⟨.polynomial 47, [32], ⟨134, false, (137753/200000)⟩⟩, ⟨.polynomial 48, [27], ⟨135, false, (426877/500000)⟩⟩]
def state47 : List Endpoint := [⟨135, false, (426877/500000)⟩, ⟨134, false, (137753/200000)⟩, ⟨13, true, (1429/12500)⟩, ⟨168, true, (137249/1000000)⟩, ⟨189, true, (401511/1000000)⟩, ⟨469, true, (347509/1000000)⟩, ⟨389, true, (99943/250000)⟩, ⟨349, true, (82199/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [69, 20, 98, 46, 27, 94, 29], ⟨146, true, (226589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [70, 21, 99, 47, 16, 38, 42], ⟨467, true, (155229/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 53, 41, 47, 101, 37, 78], ⟨169, true, (829/4000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [70, 51, 101, 48, 45, 39, 17], ⟨167, true, (154007/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 20, 48, 104, 103, 80, 8], ⟨179, true, (125979/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [70, 52, 96, 98, 107, 32, 30], ⟨16, true, (51569/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [70, 11, 30, 99, 101, 92, 12], ⟨368, true, (31389/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [69, 39, 31, 27, 45, 87, 86], ⟨456, true, (109119/500000)⟩⟩]
def state48 : List Endpoint := [⟨456, true, (109119/500000)⟩, ⟨368, true, (31389/250000)⟩, ⟨16, true, (51569/500000)⟩, ⟨179, true, (125979/1000000)⟩, ⟨167, true, (154007/1000000)⟩, ⟨169, true, (829/4000)⟩, ⟨467, true, (155229/1000000)⟩, ⟨146, true, (226589/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [70, 79, 31, 17, 46, 88, 87], ⟨457, true, (62827/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 8, 93, 27, 112, 21, 111], ⟨26, true, (128281/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [11, 9, 94, 28, 18, 68], ⟨469, false, (608843/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 44, 95, 62, 112, 13], ⟨36, true, (23719/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [12, 45, 96, 63, 66, 71], ⟨456, false, (97887/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [13, 90, 49, 66, 116, 53, 115], ⟨27, true, (106769/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [57, 10, 97, 98, 100, 43, 55], ⟨468, true, (60803/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [76, 12, 97, 99, 15, 91], ⟨156, false, (149777/250000)⟩⟩]
def state49 : List Endpoint := [⟨156, false, (149777/250000)⟩, ⟨468, true, (60803/500000)⟩, ⟨27, true, (106769/500000)⟩, ⟨456, false, (97887/250000)⟩, ⟨36, true, (23719/250000)⟩, ⟨469, false, (608843/1000000)⟩, ⟨26, true, (128281/1000000)⟩, ⟨457, true, (62827/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [74, 11, 38, 94, 47, 42, 27], ⟨78, true, (213453/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [75, 12, 39, 95, 18, 78], ⟨137, false, (53661/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [76, 13, 40, 96, 3, 21, 50], ⟨678, true, (42809/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 91, 41, 17, 46, 13, 118], ⟨17, true, (25663/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 16, 95, 97, 100, 49, 5], ⟨478, true, (23813/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [78, 35, 37, 98, 60, 15, 119], ⟨67, true, (37509/250000)⟩⟩, ⟨.polynomial 0, [8, 122, 112], ⟨25, true, (199769/500000)⟩⟩, ⟨.polynomial 85, [11, 44, 41], ⟨34, true, (11277/31250)⟩⟩]
def state50 : List Endpoint := [⟨34, true, (11277/31250)⟩, ⟨25, true, (199769/500000)⟩, ⟨67, true, (37509/250000)⟩, ⟨478, true, (23813/200000)⟩, ⟨17, true, (25663/250000)⟩, ⟨678, true, (42809/250000)⟩, ⟨137, false, (53661/100000)⟩, ⟨78, true, (213453/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨34, true, (11277/31250)⟩, ⟨25, true, (199769/500000)⟩, ⟨67, true, (37509/250000)⟩, ⟨478, true, (23813/200000)⟩, ⟨17, true, (25663/250000)⟩, ⟨678, true, (42809/250000)⟩, ⟨137, false, (53661/100000)⟩, ⟨78, true, (213453/1000000)⟩, ⟨27, true, (106769/500000)⟩, ⟨456, false, (97887/250000)⟩, ⟨36, true, (23719/250000)⟩, ⟨26, true, (128281/1000000)⟩, ⟨457, true, (62827/500000)⟩, ⟨456, true, (109119/500000)⟩, ⟨368, true, (31389/250000)⟩, ⟨179, true, (125979/1000000)⟩, ⟨167, true, (154007/1000000)⟩, ⟨169, true, (829/4000)⟩, ⟨467, true, (155229/1000000)⟩, ⟨135, false, (426877/500000)⟩, ⟨134, false, (137753/200000)⟩, ⟨13, true, (1429/12500)⟩, ⟨168, true, (137249/1000000)⟩, ⟨389, true, (99943/250000)⟩, ⟨349, true, (82199/200000)⟩, ⟨239, true, (334453/1000000)⟩, ⟨347, true, (21793/100000)⟩, ⟨178, true, (182693/1000000)⟩, ⟨47, true, (121091/1000000)⟩, ⟨69, true, (203519/1000000)⟩, ⟨268, true, (53909/500000)⟩, ⟨479, true, (20013/200000)⟩, ⟨15, true, (1429/12500)⟩, ⟨345, true, (73123/500000)⟩, ⟨248, true, (6503/40000)⟩, ⟨359, true, (162007/500000)⟩, ⟨357, true, (69007/500000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 34, 37, 38, 39, 43, 44, 46, 49, 52, 54, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 50, [10, 2, 66], ⟨37, true, (42239/125000)⟩⟩, ⟨.polynomial 52, [29, 84, 13], ⟨45, true, (67949/200000)⟩⟩, ⟨.polynomial 53, [85, 4, 60], ⟨56, true, (84009/250000)⟩⟩, ⟨.polynomial 55, [79, 77, 16], ⟨245, true, (202119/500000)⟩⟩, ⟨.polynomial 56, [80, 76, 22], ⟨247, true, (341229/1000000)⟩⟩, ⟨.polynomial 87, [43, 35, 27], ⟨128, true, (1901/5000)⟩⟩, ⟨.polynomial 57, [78, 36, 11], ⟨278, true, (186027/500000)⟩⟩, ⟨.polynomial 60, [74, 73, 23], ⟨137, true, (340007/1000000)⟩⟩]
def state51 : List Endpoint := [⟨137, true, (340007/1000000)⟩, ⟨278, true, (186027/500000)⟩, ⟨128, true, (1901/5000)⟩, ⟨247, true, (341229/1000000)⟩, ⟨245, true, (202119/500000)⟩, ⟨56, true, (84009/250000)⟩, ⟨45, true, (67949/200000)⟩, ⟨37, true, (42239/125000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 61, [75, 22, 30], ⟨138, true, (71161/200000)⟩⟩, ⟨.polynomial 62, [76, 74, 26], ⟨139, true, (1573/4000)⟩⟩, ⟨.polynomial 64, [22, 71, 70], ⟨145, true, (155827/500000)⟩⟩, ⟨.polynomial 65, [72, 42, 26], ⟨149, true, (79761/250000)⟩⟩, ⟨.polynomial 88, [30, 43, 67], ⟨469, true, (174147/500000)⟩⟩, ⟨.polynomial 66, [73, 71, 29], ⟨156, true, (340007/1000000)⟩⟩, ⟨.polynomial 89, [41, 29, 68], ⟨189, true, (50209/125000)⟩⟩, ⟨.polynomial 67, [20, 70, 69], ⟨689, true, (89309/250000)⟩⟩]
def state52 : List Endpoint := [⟨689, true, (89309/250000)⟩, ⟨189, true, (50209/125000)⟩, ⟨156, true, (340007/1000000)⟩, ⟨469, true, (174147/500000)⟩, ⟨149, true, (79761/250000)⟩, ⟨145, true, (155827/500000)⟩, ⟨139, true, (1573/4000)⟩, ⟨138, true, (71161/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 90, [94, 91, 41, 50, 61], ⟨234, true, (1357/10000)⟩⟩, ⟨.polynomial 68, [50, 8, 86, 85, 37], ⟨358, true, (33851/200000)⟩⟩, ⟨.polynomial 102, [86, 84, 54, 85, 24], ⟨356, true, (36049/250000)⟩⟩, ⟨.polynomial 69, [19, 82, 17, 88, 56], ⟨48, true, (21293/100000)⟩⟩, ⟨.polynomial 70, [3, 83, 16, 89, 57], ⟨248, true, (82049/500000)⟩⟩, ⟨.polynomial 6, [91, 84, 90, 10, 58], ⟨148, true, (116219/500000)⟩⟩, ⟨.polynomial 71, [91, 84, 46, 85, 59], ⟨489, true, (76587/500000)⟩⟩, ⟨.polynomial 100, [107, 82, 55, 58, 42], ⟨59, true, (14873/125000)⟩⟩]
def state53 : List Endpoint := [⟨59, true, (14873/125000)⟩, ⟨489, true, (76587/500000)⟩, ⟨148, true, (116219/500000)⟩, ⟨248, true, (82049/500000)⟩, ⟨48, true, (21293/100000)⟩, ⟨356, true, (36049/250000)⟩, ⟨358, true, (33851/200000)⟩, ⟨234, true, (1357/10000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 72, [92, 87, 6, 13, 64], ⟨345, true, (4579/31250)⟩⟩, ⟨.polynomial 73, [7, 87, 60, 88, 62], ⟨589, true, (29983/200000)⟩⟩, ⟨.polynomial 8, [111, 14, 108, 103, 72], ⟨14, true, (145411/1000000)⟩⟩, ⟨.polynomial 92, [112, 12, 109, 21, 73], ⟨18, true, (33559/250000)⟩⟩, ⟨.polynomial 9, [49, 87, 110, 96, 72], ⟨15, true, (114321/1000000)⟩⟩, ⟨.polynomial 93, [105, 86, 103, 16, 38], ⟨269, true, (74497/500000)⟩⟩, ⟨.polynomial 98, [29, 84, 37, 94, 73], ⟨79, true, (6451/50000)⟩⟩, ⟨.polynomial 74, [110, 85, 24, 95, 74], ⟨279, true, (152347/1000000)⟩⟩]
def state54 : List Endpoint := [⟨279, true, (152347/1000000)⟩, ⟨79, true, (6451/50000)⟩, ⟨269, true, (74497/500000)⟩, ⟨15, true, (114321/1000000)⟩, ⟨18, true, (33559/250000)⟩, ⟨14, true, (145411/1000000)⟩, ⟨589, true, (29983/200000)⟩, ⟨345, true, (4579/31250)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 75, [107, 86, 0, 9, 77], ⟨479, true, (100281/1000000)⟩⟩, ⟨.polynomial 103, [12, 62, 10, 44, 108, 114, 78], ⟨46, true, (26837/200000)⟩⟩, ⟨.polynomial 76, [97, 114, 16, 110, 103, 108, 71], ⟨268, true, (107969/1000000)⟩⟩, ⟨.polynomial 101, [32, 25, 92, 56, 11, 102, 54], ⟨69, true, (102551/500000)⟩⟩, ⟨.polynomial 77, [15, 101, 13, 116, 111, 50, 81], ⟨346, true, (66553/500000)⟩⟩, ⟨.polynomial 23, [91, 107, 60, 98, 101, 15, 78], ⟨378, true, (53459/250000)⟩⟩, ⟨.polynomial 79, [92, 27, 12, 99, 94, 16, 79], ⟨578, true, (34183/250000)⟩⟩, ⟨.polynomial 94, [123, 100, 10, 65, 60, 51, 58], ⟨47, true, (30401/250000)⟩⟩]
def state55 : List Endpoint := [⟨47, true, (30401/250000)⟩, ⟨578, true, (34183/250000)⟩, ⟨378, true, (53459/250000)⟩, ⟨346, true, (66553/500000)⟩, ⟨69, true, (102551/500000)⟩, ⟨268, true, (107969/1000000)⟩, ⟨46, true, (26837/200000)⟩, ⟨479, true, (100281/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨47, true, (30401/250000)⟩, ⟨578, true, (34183/250000)⟩, ⟨378, true, (53459/250000)⟩, ⟨346, true, (66553/500000)⟩, ⟨69, true, (102551/500000)⟩, ⟨268, true, (107969/1000000)⟩, ⟨46, true, (26837/200000)⟩, ⟨479, true, (100281/1000000)⟩, ⟨279, true, (152347/1000000)⟩, ⟨79, true, (6451/50000)⟩, ⟨269, true, (74497/500000)⟩, ⟨15, true, (114321/1000000)⟩, ⟨18, true, (33559/250000)⟩, ⟨14, true, (145411/1000000)⟩, ⟨345, true, (4579/31250)⟩, ⟨489, true, (76587/500000)⟩, ⟨148, true, (116219/500000)⟩, ⟨248, true, (82049/500000)⟩, ⟨48, true, (21293/100000)⟩, ⟨356, true, (36049/250000)⟩, ⟨358, true, (33851/200000)⟩, ⟨234, true, (1357/10000)⟩, ⟨689, true, (89309/250000)⟩, ⟨156, true, (340007/1000000)⟩, ⟨145, true, (155827/500000)⟩, ⟨139, true, (1573/4000)⟩, ⟨137, true, (340007/1000000)⟩, ⟨247, true, (341229/1000000)⟩, ⟨245, true, (202119/500000)⟩, ⟨56, true, (84009/250000)⟩, ⟨25, true, (199769/500000)⟩, ⟨478, true, (23813/200000)⟩, ⟨17, true, (25663/250000)⟩, ⟨678, true, (42809/250000)⟩, ⟨137, false, (53661/100000)⟩, ⟨78, true, (213453/1000000)⟩, ⟨27, true, (106769/500000)⟩, ⟨36, true, (23719/250000)⟩, ⟨26, true, (128281/1000000)⟩, ⟨456, true, (109119/500000)⟩, ⟨368, true, (31389/250000)⟩, ⟨179, true, (125979/1000000)⟩, ⟨467, true, (155229/1000000)⟩, ⟨134, false, (137753/200000)⟩, ⟨389, true, (99943/250000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 30, 32, 35, 36, 37, 41, 43, 44, 45, 46, 47, 48, 50, 51, 53, 54, 55, 58, 60, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 80, [71, 26, 20, 69, 77, 68, 45], ⟨178, true, (572/3125)⟩⟩, ⟨.polynomial 81, [22, 63, 28, 45, 88, 16, 54], ⟨347, true, (218837/1000000)⟩⟩, ⟨.polynomial 82, [40, 8, 86], ⟨24, true, (177733/500000)⟩⟩, ⟨.polynomial 96, [38, 12, 65], ⟨89, true, (435473/1000000)⟩⟩, ⟨.polynomial 31, [92, 86, 23], ⟨235, true, (82549/250000)⟩⟩, ⟨.polynomial 97, [93, 15, 78], ⟨239, true, (167497/500000)⟩⟩, ⟨.polynomial 34, [86, 11, 39], ⟨278, true, (74441/200000)⟩⟩, ⟨.polynomial 99, [50, 32, 56], ⟨349, false, (15351/20000)⟩⟩]
def state56 : List Endpoint := [⟨349, false, (15351/20000)⟩, ⟨278, true, (74441/200000)⟩, ⟨239, true, (167497/500000)⟩, ⟨235, true, (82549/250000)⟩, ⟨89, true, (435473/1000000)⟩, ⟨24, true, (177733/500000)⟩, ⟨347, true, (218837/1000000)⟩, ⟨178, true, (572/3125)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 35, [6, 80, 15], ⟨349, true, (206059/500000)⟩⟩, ⟨.polynomial 40, [11, 81, 71], ⟨389, true, (99959/250000)⟩⟩, ⟨.polynomial 83, [52, 17, 73], ⟨469, true, (34851/100000)⟩⟩, ⟨.polynomial 84, [10, 52, 73], ⟨189, true, (402019/1000000)⟩⟩, ⟨.polynomial 43, [34, 59], ⟨168, true, (137463/1000000)⟩⟩, ⟨.polynomial 46, [24], ⟨13, true, (114321/1000000)⟩⟩, ⟨.polynomial 47, [38], ⟨134, false, (344173/500000)⟩⟩, ⟨.polynomial 48, [29], ⟨135, false, (26671/31250)⟩⟩]
def state57 : List Endpoint := [⟨135, false, (26671/31250)⟩, ⟨134, false, (344173/500000)⟩, ⟨13, true, (114321/1000000)⟩, ⟨168, true, (137463/1000000)⟩, ⟨189, true, (402019/1000000)⟩, ⟨469, true, (34851/100000)⟩, ⟨389, true, (99959/250000)⟩, ⟨349, true, (206059/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [77, 97, 107, 52, 108, 11], ⟨357, true, (138043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [77, 22, 106, 55, 30, 102, 33], ⟨146, true, (56679/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [78, 23, 107, 56, 18, 45, 49], ⟨467, true, (31097/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [78, 38, 48, 56, 109, 44, 86], ⟨169, true, (208557/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [78, 60, 109, 57, 52, 46, 19], ⟨167, true, (4821/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [78, 22, 56, 112, 111, 88, 9], ⟨179, true, (63017/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [78, 61, 104, 106, 115, 35, 33], ⟨16, true, (20631/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [78, 12, 33, 107, 109, 100, 13], ⟨368, true, (125563/1000000)⟩⟩]
def state58 : List Endpoint := [⟨368, true, (125563/1000000)⟩, ⟨16, true, (20631/200000)⟩, ⟨179, true, (63017/500000)⟩, ⟨167, true, (4821/31250)⟩, ⟨169, true, (208557/1000000)⟩, ⟨467, true, (31097/200000)⟩, ⟨146, true, (56679/250000)⟩, ⟨357, true, (138043/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [77, 46, 34, 29, 52, 95, 94], ⟨456, true, (219879/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [78, 87, 33, 18, 53, 96, 95], ⟨457, true, (12603/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 8, 101, 29, 120, 23, 119], ⟨26, true, (6423/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [12, 9, 102, 30, 19, 76], ⟨469, false, (121341/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 51, 103, 47, 120, 14], ⟨36, true, (94937/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 52, 104, 48, 74, 79], ⟨456, false, (195657/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 98, 56, 13, 124, 60, 123], ⟨27, true, (107559/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [65, 10, 105, 106, 107, 14], ⟨356, true, (144201/1000000)⟩⟩]
def state59 : List Endpoint := [⟨356, true, (144201/1000000)⟩, ⟨27, true, (107559/500000)⟩, ⟨456, false, (195657/500000)⟩, ⟨36, true, (94937/1000000)⟩, ⟨469, false, (121341/200000)⟩, ⟨26, true, (6423/50000)⟩, ⟨457, true, (12603/100000)⟩, ⟨456, true, (219879/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨356, true, (144201/1000000)⟩, ⟨27, true, (107559/500000)⟩, ⟨456, false, (195657/500000)⟩, ⟨36, true, (94937/1000000)⟩, ⟨469, false, (121341/200000)⟩, ⟨26, true, (6423/50000)⟩, ⟨457, true, (12603/100000)⟩, ⟨456, true, (219879/1000000)⟩, ⟨368, true, (125563/1000000)⟩, ⟨16, true, (20631/200000)⟩, ⟨179, true, (63017/500000)⟩, ⟨167, true, (4821/31250)⟩, ⟨169, true, (208557/1000000)⟩, ⟨467, true, (31097/200000)⟩, ⟨357, true, (138043/1000000)⟩, ⟨135, false, (26671/31250)⟩, ⟨134, false, (344173/500000)⟩, ⟨13, true, (114321/1000000)⟩, ⟨168, true, (137463/1000000)⟩, ⟨389, true, (99959/250000)⟩, ⟨349, true, (206059/500000)⟩, ⟨239, true, (167497/500000)⟩, ⟨89, true, (435473/1000000)⟩, ⟨347, true, (218837/1000000)⟩, ⟨178, true, (572/3125)⟩, ⟨47, true, (30401/250000)⟩, ⟨578, true, (34183/250000)⟩, ⟨346, true, (66553/500000)⟩, ⟨69, true, (102551/500000)⟩, ⟨268, true, (107969/1000000)⟩, ⟨46, true, (26837/200000)⟩, ⟨479, true, (100281/1000000)⟩, ⟨15, true, (114321/1000000)⟩, ⟨18, true, (33559/250000)⟩, ⟨14, true, (145411/1000000)⟩, ⟨345, true, (4579/31250)⟩, ⟨148, true, (116219/500000)⟩, ⟨248, true, (82049/500000)⟩, ⟨48, true, (21293/100000)⟩, ⟨689, true, (89309/250000)⟩, ⟨56, true, (84009/250000)⟩, ⟨478, true, (23813/200000)⟩, ⟨137, false, (53661/100000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 26, 28, 30, 31, 32, 33, 35, 36, 37, 38, 39, 43, 44, 45, 46, 48, 49, 50, 54, 61, 63, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [42, 11, 72, 73, 75, 36, 41], ⟨468, true, (121683/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [51, 13, 72, 74, 16, 66], ⟨156, false, (299453/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [49, 12, 33, 69, 40, 35, 24], ⟨78, true, (214597/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [50, 13, 34, 70, 19, 53], ⟨137, false, (536047/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [51, 14, 35, 71, 3, 22, 43], ⟨678, true, (171443/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [9, 66, 36, 18, 39, 14, 93], ⟨17, true, (12839/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 17, 70, 72, 75, 42, 5], ⟨478, true, (59553/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [53, 31, 33, 73, 47, 16, 94], ⟨67, true, (37577/250000)⟩⟩]
def state60 : List Endpoint := [⟨67, true, (37577/250000)⟩, ⟨478, true, (59553/500000)⟩, ⟨17, true, (12839/125000)⟩, ⟨678, true, (171443/1000000)⟩, ⟨137, false, (536047/1000000)⟩, ⟨78, true, (214597/1000000)⟩, ⟨156, false, (299453/500000)⟩, ⟨468, true, (121683/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 0, [9, 97, 87], ⟨25, true, (200559/500000)⟩⟩, ⟨.polynomial 85, [12, 39, 36], ⟨34, true, (90557/250000)⟩⟩, ⟨.polynomial 50, [13, 2, 82], ⟨37, true, (67649/200000)⟩⟩, ⟨.polynomial 52, [36, 100, 17], ⟨45, true, (170317/500000)⟩⟩, ⟨.polynomial 53, [101, 4, 76], ⟨56, true, (84077/250000)⟩⟩, ⟨.polynomial 55, [95, 93, 20], ⟨245, true, (405879/1000000)⟩⟩, ⟨.polynomial 56, [96, 92, 27], ⟨247, true, (68297/200000)⟩⟩, ⟨.polynomial 87, [59, 44, 33], ⟨128, true, (76113/200000)⟩⟩]
def state61 : List Endpoint := [⟨128, true, (76113/200000)⟩, ⟨247, true, (68297/200000)⟩, ⟨245, true, (405879/1000000)⟩, ⟨56, true, (84077/250000)⟩, ⟨45, true, (170317/500000)⟩, ⟨37, true, (67649/200000)⟩, ⟨34, true, (90557/250000)⟩, ⟨25, true, (200559/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 57, [94, 45, 11], ⟨278, true, (93103/250000)⟩⟩, ⟨.polynomial 59, [31, 87, 79], ⟨359, true, (324043/1000000)⟩⟩, ⟨.polynomial 60, [91, 90, 29], ⟨137, true, (21267/62500)⟩⟩, ⟨.polynomial 61, [92, 27, 37], ⟨138, true, (178013/500000)⟩⟩, ⟨.polynomial 62, [93, 91, 32], ⟨139, true, (394557/1000000)⟩⟩, ⟨.polynomial 64, [27, 88, 87], ⟨145, true, (31203/100000)⟩⟩, ⟨.polynomial 65, [89, 53, 32], ⟨149, true, (63863/200000)⟩⟩, ⟨.polynomial 88, [36, 54, 84], ⟨469, true, (174383/500000)⟩⟩]
def state62 : List Endpoint := [⟨469, true, (174383/500000)⟩, ⟨149, true, (63863/200000)⟩, ⟨145, true, (31203/100000)⟩, ⟨139, true, (394557/1000000)⟩, ⟨138, true, (178013/500000)⟩, ⟨137, true, (21267/62500)⟩, ⟨359, true, (324043/1000000)⟩, ⟨278, true, (93103/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 66, [90, 88, 35], ⟨156, true, (21267/62500)⟩⟩, ⟨.polynomial 89, [49, 35, 85], ⟨189, true, (201037/500000)⟩⟩, ⟨.polynomial 67, [21, 87, 86], ⟨689, true, (357443/1000000)⟩⟩, ⟨.polynomial 90, [111, 108, 48, 64, 78], ⟨234, true, (136383/1000000)⟩⟩, ⟨.polynomial 91, [118, 101, 45, 28, 43], ⟨36, true, (47469/500000)⟩⟩, ⟨.polynomial 68, [64, 9, 104, 103, 45], ⟨358, true, (169551/1000000)⟩⟩, ⟨.polynomial 102, [104, 102, 44, 103, 26], ⟨356, true, (144353/1000000)⟩⟩, ⟨.polynomial 69, [21, 100, 19, 106, 74], ⟨48, true, (106807/500000)⟩⟩]
def state63 : List Endpoint := [⟨48, true, (106807/500000)⟩, ⟨356, true, (144353/1000000)⟩, ⟨358, true, (169551/1000000)⟩, ⟨36, true, (47469/500000)⟩, ⟨234, true, (136383/1000000)⟩, ⟨689, true, (357443/1000000)⟩, ⟨189, true, (201037/500000)⟩, ⟨156, true, (21267/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨48, true, (106807/500000)⟩, ⟨356, true, (144353/1000000)⟩, ⟨358, true, (169551/1000000)⟩, ⟨36, true, (47469/500000)⟩, ⟨234, true, (136383/1000000)⟩, ⟨689, true, (357443/1000000)⟩, ⟨189, true, (201037/500000)⟩, ⟨156, true, (21267/62500)⟩, ⟨469, true, (174383/500000)⟩, ⟨149, true, (63863/200000)⟩, ⟨145, true, (31203/100000)⟩, ⟨139, true, (394557/1000000)⟩, ⟨137, true, (21267/62500)⟩, ⟨359, true, (324043/1000000)⟩, ⟨278, true, (93103/250000)⟩, ⟨128, true, (76113/200000)⟩, ⟨247, true, (68297/200000)⟩, ⟨245, true, (405879/1000000)⟩, ⟨56, true, (84077/250000)⟩, ⟨37, true, (67649/200000)⟩, ⟨25, true, (200559/500000)⟩, ⟨478, true, (59553/500000)⟩, ⟨17, true, (12839/125000)⟩, ⟨678, true, (171443/1000000)⟩, ⟨137, false, (536047/1000000)⟩, ⟨78, true, (214597/1000000)⟩, ⟨27, true, (107559/500000)⟩, ⟨456, false, (195657/500000)⟩, ⟨26, true, (6423/50000)⟩, ⟨457, true, (12603/100000)⟩, ⟨456, true, (219879/1000000)⟩, ⟨368, true, (125563/1000000)⟩, ⟨179, true, (63017/500000)⟩, ⟨467, true, (31097/200000)⟩, ⟨135, false, (26671/31250)⟩, ⟨134, false, (344173/500000)⟩, ⟨13, true, (114321/1000000)⟩, ⟨389, true, (99959/250000)⟩, ⟨349, true, (206059/500000)⟩, ⟨347, true, (218837/1000000)⟩, ⟨69, true, (102551/500000)⟩, ⟨15, true, (114321/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 26, 27, 28, 29, 33, 34, 37, 38, 39, 40, 42, 45, 47, 48, 49, 51, 52, 55, 60, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 70, [4, 68, 17, 74, 42], ⟨248, true, (32961/200000)⟩⟩, ⟨.polynomial 6, [76, 69, 75, 11, 43], ⟨148, true, (232553/1000000)⟩⟩, ⟨.polynomial 71, [76, 69, 40, 70, 44], ⟨489, true, (38379/250000)⟩⟩, ⟨.polynomial 100, [92, 67, 44, 16, 37], ⟨59, true, (119027/1000000)⟩⟩, ⟨.polynomial 72, [77, 72, 6, 14, 49], ⟨345, true, (146723/1000000)⟩⟩, ⟨.polynomial 73, [7, 72, 18, 73, 47], ⟨589, true, (150013/1000000)⟩⟩, ⟨.polynomial 8, [96, 15, 93, 88, 57], ⟨14, true, (145457/1000000)⟩⟩, ⟨.polynomial 92, [97, 13, 94, 22, 58], ⟨18, true, (4199/31250)⟩⟩]
def state64 : List Endpoint := [⟨18, true, (4199/31250)⟩, ⟨14, true, (145457/1000000)⟩, ⟨589, true, (150013/1000000)⟩, ⟨345, true, (146723/1000000)⟩, ⟨59, true, (119027/1000000)⟩, ⟨489, true, (38379/250000)⟩, ⟨148, true, (232553/1000000)⟩, ⟨248, true, (32961/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 93, [89, 70, 87, 16, 35], ⟨269, true, (29839/200000)⟩⟩, ⟨.polynomial 98, [28, 68, 34, 78, 57], ⟨79, true, (64683/500000)⟩⟩, ⟨.polynomial 74, [94, 69, 24, 79, 58], ⟨279, true, (152431/1000000)⟩⟩, ⟨.polynomial 75, [91, 70, 0, 8, 61], ⟨479, true, (20071/200000)⟩⟩, ⟨.polynomial 103, [11, 52, 9, 40, 92, 98, 62], ⟨46, true, (134729/1000000)⟩⟩, ⟨.polynomial 76, [81, 98, 15, 94, 87, 92, 55], ⟨268, true, (108059/1000000)⟩⟩, ⟨.polynomial 101, [32, 25, 76, 50, 10, 86, 48], ⟨69, true, (41163/200000)⟩⟩, ⟨.polynomial 77, [14, 85, 12, 100, 95, 46, 65], ⟨346, true, (133223/1000000)⟩⟩]
def state65 : List Endpoint := [⟨346, true, (133223/1000000)⟩, ⟨69, true, (41163/200000)⟩, ⟨268, true, (108059/1000000)⟩, ⟨46, true, (134729/1000000)⟩, ⟨479, true, (20071/200000)⟩, ⟨279, true, (152431/1000000)⟩, ⟨79, true, (64683/500000)⟩, ⟨269, true, (29839/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 23, [75, 91, 53, 82, 85, 14, 62], ⟨378, true, (213871/1000000)⟩⟩, ⟨.polynomial 79, [76, 27, 11, 83, 78, 15, 63], ⟨578, true, (8553/62500)⟩⟩, ⟨.polynomial 94, [107, 84, 59, 57, 54, 47, 52], ⟨47, true, (121817/1000000)⟩⟩, ⟨.polynomial 80, [87, 31, 21, 85, 93, 84, 61], ⟨178, true, (18321/100000)⟩⟩, ⟨.polynomial 81, [24, 79, 36, 57, 104, 17, 70], ⟨347, true, (5479/25000)⟩⟩, ⟨.polynomial 82, [49, 8, 102], ⟨24, true, (356189/1000000)⟩⟩, ⟨.polynomial 96, [47, 12, 81], ⟨89, true, (436963/1000000)⟩⟩, ⟨.polynomial 31, [108, 102, 24], ⟨235, true, (330353/1000000)⟩⟩]
def state66 : List Endpoint := [⟨235, true, (330353/1000000)⟩, ⟨89, true, (436963/1000000)⟩, ⟨24, true, (356189/1000000)⟩, ⟨347, true, (5479/25000)⟩, ⟨178, true, (18321/100000)⟩, ⟨47, true, (121817/1000000)⟩, ⟨578, true, (8553/62500)⟩, ⟨378, true, (213871/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 97, [109, 15, 94], ⟨239, true, (67039/200000)⟩⟩, ⟨.polynomial 34, [102, 11, 48], ⟨278, true, (186251/500000)⟩⟩, ⟨.polynomial 99, [61, 37, 72], ⟨349, false, (11966/15625)⟩⟩, ⟨.polynomial 35, [6, 96, 15], ⟨349, true, (82503/200000)⟩⟩, ⟨.polynomial 40, [11, 97, 87], ⟨389, true, (399871/1000000)⟩⟩, ⟨.polynomial 83, [62, 17, 89], ⟨469, true, (8721/25000)⟩⟩, ⟨.polynomial 84, [10, 62, 89], ⟨189, true, (100561/250000)⟩⟩, ⟨.polynomial 43, [36, 75], ⟨168, true, (68771/500000)⟩⟩]
def state67 : List Endpoint := [⟨168, true, (68771/500000)⟩, ⟨189, true, (100561/250000)⟩, ⟨469, true, (8721/25000)⟩, ⟨389, true, (399871/1000000)⟩, ⟨349, true, (82503/200000)⟩, ⟨349, false, (11966/15625)⟩, ⟨278, true, (186251/500000)⟩, ⟨239, true, (67039/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 47, [42], ⟨134, false, (68797/100000)⟩⟩, ⟨.polynomial 48, [28], ⟨135, false, (853277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [92, 112, 122, 60, 123, 10], ⟨357, true, (8629/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [92, 21, 121, 63, 28, 117, 33], ⟨146, true, (226797/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [93, 22, 122, 64, 17, 52, 57], ⟨467, true, (155593/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [93, 38, 55, 40, 124, 48, 101], ⟨169, true, (104577/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [93, 69, 124, 41, 60, 50, 18], ⟨167, true, (19299/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [93, 21, 64, 127, 126, 103, 8], ⟨179, true, (63029/500000)⟩⟩]
def state68 : List Endpoint := [⟨179, true, (63029/500000)⟩, ⟨167, true, (19299/125000)⟩, ⟨169, true, (104577/500000)⟩, ⟨467, true, (155593/1000000)⟩, ⟨146, true, (226797/1000000)⟩, ⟨357, true, (8629/62500)⟩, ⟨135, false, (853277/1000000)⟩, ⟨134, false, (68797/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨179, true, (63029/500000)⟩, ⟨167, true, (19299/125000)⟩, ⟨169, true, (104577/500000)⟩, ⟨467, true, (155593/1000000)⟩, ⟨146, true, (226797/1000000)⟩, ⟨357, true, (8629/62500)⟩, ⟨135, false, (853277/1000000)⟩, ⟨134, false, (68797/100000)⟩, ⟨168, true, (68771/500000)⟩, ⟨469, true, (8721/25000)⟩, ⟨389, true, (399871/1000000)⟩, ⟨349, true, (82503/200000)⟩, ⟨349, false, (11966/15625)⟩, ⟨278, true, (186251/500000)⟩, ⟨239, true, (67039/200000)⟩, ⟨89, true, (436963/1000000)⟩, ⟨24, true, (356189/1000000)⟩, ⟨347, true, (5479/25000)⟩, ⟨178, true, (18321/100000)⟩, ⟨47, true, (121817/1000000)⟩, ⟨578, true, (8553/62500)⟩, ⟨346, true, (133223/1000000)⟩, ⟨69, true, (41163/200000)⟩, ⟨268, true, (108059/1000000)⟩, ⟨46, true, (134729/1000000)⟩, ⟨479, true, (20071/200000)⟩, ⟨279, true, (152431/1000000)⟩, ⟨269, true, (29839/200000)⟩, ⟨18, true, (4199/31250)⟩, ⟨14, true, (145457/1000000)⟩, ⟨345, true, (146723/1000000)⟩, ⟨148, true, (232553/1000000)⟩, ⟨248, true, (32961/200000)⟩, ⟨48, true, (106807/500000)⟩, ⟨356, true, (144353/1000000)⟩, ⟨689, true, (357443/1000000)⟩, ⟨156, true, (21267/62500)⟩, ⟨137, true, (21267/62500)⟩, ⟨245, true, (405879/1000000)⟩, ⟨56, true, (84077/250000)⟩, ⟨25, true, (200559/500000)⟩, ⟨478, true, (59553/500000)⟩, ⟨137, false, (536047/1000000)⟩, ⟨456, true, (219879/1000000)⟩, ⟨13, true, (114321/1000000)⟩, ⟨15, true, (114321/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨126, true, (135133/1000000)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 38, 39, 40, 41, 45, 47, 52, 57, 58, 60, 61, 64, 70, 76, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [57, 43, 83, 85, 94, 29, 45], ⟨16, true, (51581/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 10, 28, 86, 88, 79, 11], ⟨368, true, (125567/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [56, 37, 29, 25, 40, 74, 73], ⟨456, true, (110311/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [57, 66, 29, 16, 41, 75, 74], ⟨457, true, (31551/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 8, 80, 25, 99, 20, 98], ⟨26, true, (128577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [12, 9, 81, 26, 17, 55], ⟨469, false, (605409/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 42, 82, 40, 99, 50], ⟨36, true, (4749/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [13, 43, 83, 41, 53, 58], ⟨456, false, (97801/250000)⟩⟩]
def state69 : List Endpoint := [⟨456, false, (97801/250000)⟩, ⟨36, true, (4749/50000)⟩, ⟨469, false, (605409/1000000)⟩, ⟨26, true, (128577/1000000)⟩, ⟨457, true, (31551/250000)⟩, ⟨456, true, (110311/500000)⟩, ⟨368, true, (125567/1000000)⟩, ⟨16, true, (51581/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [14, 77, 45, 13, 103, 48, 102], ⟨27, true, (3373/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [51, 10, 84, 85, 87, 40, 50], ⟨468, true, (6087/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [63, 12, 84, 86, 16, 78], ⟨156, false, (299383/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 11, 36, 81, 44, 39, 26], ⟨78, true, (215147/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [62, 12, 37, 82, 19, 65], ⟨137, false, (535717/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [63, 13, 38, 83, 3, 21, 48], ⟨678, true, (171537/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 78, 39, 17, 43, 13, 105], ⟨17, true, (51371/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 16, 82, 84, 87, 46, 5], ⟨478, true, (119139/1000000)⟩⟩]
def state70 : List Endpoint := [⟨478, true, (119139/1000000)⟩, ⟨17, true, (51371/500000)⟩, ⟨678, true, (171537/1000000)⟩, ⟨137, false, (535717/1000000)⟩, ⟨78, true, (215147/1000000)⟩, ⟨156, false, (299383/500000)⟩, ⟨468, true, (6087/50000)⟩, ⟨27, true, (3373/15625)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [65, 34, 36, 85, 55, 15, 106], ⟨67, true, (6017/40000)⟩⟩, ⟨.polynomial 0, [8, 109, 99], ⟨25, true, (25117/62500)⟩⟩, ⟨.polynomial 85, [11, 42, 39], ⟨34, true, (90733/250000)⟩⟩, ⟨.polynomial 50, [12, 2, 94], ⟨37, true, (67681/200000)⟩⟩, ⟨.polynomial 52, [39, 112, 16], ⟨45, true, (341021/1000000)⟩⟩, ⟨.polynomial 53, [113, 4, 88], ⟨56, true, (13457/40000)⟩⟩, ⟨.polynomial 55, [107, 105, 19], ⟨245, true, (203311/500000)⟩⟩, ⟨.polynomial 56, [108, 104, 26], ⟨247, true, (341593/1000000)⟩⟩]
def state71 : List Endpoint := [⟨247, true, (341593/1000000)⟩, ⟨245, true, (203311/500000)⟩, ⟨56, true, (13457/40000)⟩, ⟨45, true, (341021/1000000)⟩, ⟨37, true, (67681/200000)⟩, ⟨34, true, (90733/250000)⟩, ⟨25, true, (25117/62500)⟩, ⟨67, true, (6017/40000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 87, [71, 47, 32], ⟨128, true, (190367/500000)⟩⟩, ⟨.polynomial 57, [106, 48, 11], ⟨278, true, (93149/250000)⟩⟩, ⟨.polynomial 59, [31, 99, 91], ⟨359, true, (10127/31250)⟩⟩, ⟨.polynomial 60, [103, 102, 28], ⟨137, true, (42549/125000)⟩⟩, ⟨.polynomial 61, [104, 26, 36], ⟨138, true, (356109/1000000)⟩⟩, ⟨.polynomial 62, [105, 103, 31], ⟨139, true, (197577/500000)⟩⟩, ⟨.polynomial 64, [26, 100, 99], ⟨145, true, (78051/250000)⟩⟩, ⟨.polynomial 65, [101, 56, 31], ⟨149, true, (319413/1000000)⟩⟩]
def state72 : List Endpoint := [⟨149, true, (319413/1000000)⟩, ⟨145, true, (78051/250000)⟩, ⟨139, true, (197577/500000)⟩, ⟨138, true, (356109/1000000)⟩, ⟨137, true, (42549/125000)⟩, ⟨359, true, (10127/31250)⟩, ⟨278, true, (93149/250000)⟩, ⟨128, true, (190367/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨149, true, (319413/1000000)⟩, ⟨145, true, (78051/250000)⟩, ⟨139, true, (197577/500000)⟩, ⟨138, true, (356109/1000000)⟩, ⟨137, true, (42549/125000)⟩, ⟨359, true, (10127/31250)⟩, ⟨278, true, (93149/250000)⟩, ⟨128, true, (190367/500000)⟩, ⟨247, true, (341593/1000000)⟩, ⟨245, true, (203311/500000)⟩, ⟨56, true, (13457/40000)⟩, ⟨45, true, (341021/1000000)⟩, ⟨37, true, (67681/200000)⟩, ⟨34, true, (90733/250000)⟩, ⟨25, true, (25117/62500)⟩, ⟨478, true, (119139/1000000)⟩, ⟨17, true, (51371/500000)⟩, ⟨678, true, (171537/1000000)⟩, ⟨137, false, (535717/1000000)⟩, ⟨78, true, (215147/1000000)⟩, ⟨27, true, (3373/15625)⟩, ⟨456, false, (97801/250000)⟩, ⟨36, true, (4749/50000)⟩, ⟨26, true, (128577/1000000)⟩, ⟨457, true, (31551/250000)⟩, ⟨456, true, (110311/500000)⟩, ⟨368, true, (125567/1000000)⟩, ⟨179, true, (63029/500000)⟩, ⟨467, true, (155593/1000000)⟩, ⟨357, true, (8629/62500)⟩, ⟨135, false, (853277/1000000)⟩, ⟨134, false, (68797/100000)⟩, ⟨389, true, (399871/1000000)⟩, ⟨349, true, (82503/200000)⟩, ⟨239, true, (67039/200000)⟩, ⟨347, true, (5479/25000)⟩, ⟨178, true, (18321/100000)⟩, ⟨69, true, (41163/200000)⟩, ⟨479, true, (20071/200000)⟩, ⟨345, true, (146723/1000000)⟩, ⟨248, true, (32961/200000)⟩, ⟨13, true, (114321/1000000)⟩, ⟨15, true, (114321/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 30, 32, 35, 37, 38, 39, 42, 43, 46, 49, 50, 54, 57, 62, 64, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 88, [28, 38, 60], ⟨469, true, (87237/250000)⟩⟩, ⟨.polynomial 89, [37, 28, 60], ⟨189, true, (100567/250000)⟩⟩, ⟨.polynomial 67, [19, 62, 61], ⟨689, true, (357537/1000000)⟩⟩, ⟨.polynomial 90, [86, 83, 37, 43, 53], ⟨234, true, (136691/1000000)⟩⟩, ⟨.polynomial 68, [43, 7, 78, 77, 35], ⟨358, true, (84881/500000)⟩⟩, ⟨.polynomial 102, [78, 76, 34, 77, 23], ⟨356, true, (28889/200000)⟩⟩, ⟨.polynomial 69, [19, 74, 17, 80, 49], ⟨48, true, (106973/500000)⟩⟩, ⟨.polynomial 70, [3, 75, 16, 81, 50], ⟨248, true, (41281/250000)⟩⟩]
def state73 : List Endpoint := [⟨248, true, (41281/250000)⟩, ⟨48, true, (106973/500000)⟩, ⟨356, true, (28889/200000)⟩, ⟨358, true, (84881/500000)⟩, ⟨234, true, (136691/1000000)⟩, ⟨689, true, (357537/1000000)⟩, ⟨189, true, (100567/250000)⟩, ⟨469, true, (87237/250000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 6, [83, 76, 82, 9, 51], ⟨148, true, (116303/500000)⟩⟩, ⟨.polynomial 71, [83, 76, 42, 77, 52], ⟨489, true, (38409/250000)⟩⟩, ⟨.polynomial 100, [99, 74, 52, 15, 40], ⟨59, true, (119057/1000000)⟩⟩, ⟨.polynomial 72, [84, 79, 6, 12, 56], ⟨345, true, (73421/500000)⟩⟩, ⟨.polynomial 73, [7, 79, 17, 80, 55], ⟨589, true, (37521/250000)⟩⟩, ⟨.polynomial 8, [103, 13, 100, 95, 64], ⟨14, true, (72737/500000)⟩⟩, ⟨.polynomial 92, [104, 12, 101, 21, 65], ⟨18, true, (13443/100000)⟩⟩, ⟨.polynomial 93, [96, 77, 94, 14, 36], ⟨269, true, (933/6250)⟩⟩]
def state74 : List Endpoint := [⟨269, true, (933/6250)⟩, ⟨18, true, (13443/100000)⟩, ⟨14, true, (72737/500000)⟩, ⟨589, true, (37521/250000)⟩, ⟨345, true, (73421/500000)⟩, ⟨59, true, (119057/1000000)⟩, ⟨489, true, (38409/250000)⟩, ⟨148, true, (116303/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 98, [28, 75, 35, 85, 64], ⟨79, true, (32383/250000)⟩⟩, ⟨.polynomial 74, [101, 76, 23, 86, 65], ⟨279, true, (76237/500000)⟩⟩, ⟨.polynomial 75, [98, 77, 0, 8, 68], ⟨479, true, (3137/31250)⟩⟩, ⟨.polynomial 103, [11, 56, 9, 42, 99, 105, 69], ⟨46, true, (2109/15625)⟩⟩, ⟨.polynomial 76, [88, 105, 15, 101, 94, 99, 63], ⟨268, true, (108123/1000000)⟩⟩, ⟨.polynomial 101, [31, 23, 83, 62, 10, 93, 51], ⟨69, true, (41231/200000)⟩⟩, ⟨.polynomial 77, [14, 92, 12, 107, 102, 48, 72], ⟨346, true, (16659/125000)⟩⟩, ⟨.polynomial 23, [82, 98, 55, 89, 92, 14, 69], ⟨378, true, (3342/15625)⟩⟩]
def state75 : List Endpoint := [⟨378, true, (3342/15625)⟩, ⟨346, true, (16659/125000)⟩, ⟨69, true, (41231/200000)⟩, ⟨268, true, (108123/1000000)⟩, ⟨46, true, (2109/15625)⟩, ⟨479, true, (3137/31250)⟩, ⟨279, true, (76237/500000)⟩, ⟨79, true, (32383/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 79, [83, 25, 11, 90, 85, 15, 70], ⟨578, true, (136907/1000000)⟩⟩, ⟨.polynomial 94, [114, 91, 67, 60, 66, 49, 55], ⟨47, true, (121911/1000000)⟩⟩, ⟨.polynomial 80, [94, 30, 21, 92, 100, 91, 69], ⟨178, true, (183311/1000000)⟩⟩, ⟨.polynomial 81, [23, 86, 35, 59, 111, 17, 77], ⟨347, true, (109647/500000)⟩⟩, ⟨.polynomial 82, [51, 8, 109], ⟨24, true, (356553/1000000)⟩⟩, ⟨.polynomial 96, [48, 12, 88], ⟨89, true, (437679/1000000)⟩⟩, ⟨.polynomial 31, [115, 109, 24], ⟨235, true, (66089/200000)⟩⟩, ⟨.polynomial 97, [116, 15, 101], ⟨239, true, (4191/12500)⟩⟩]
def state76 : List Endpoint := [⟨239, true, (4191/12500)⟩, ⟨235, true, (66089/200000)⟩, ⟨89, true, (437679/1000000)⟩, ⟨24, true, (356553/1000000)⟩, ⟨347, true, (109647/500000)⟩, ⟨178, true, (183311/1000000)⟩, ⟨47, true, (121911/1000000)⟩, ⟨578, true, (136907/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 34, [109, 11, 49], ⟨278, true, (18633/50000)⟩⟩, ⟨.polynomial 99, [64, 35, 79], ⟨349, false, (764851/1000000)⟩⟩, ⟨.polynomial 35, [6, 103, 15], ⟨349, true, (206339/500000)⟩⟩, ⟨.polynomial 40, [11, 104, 94], ⟨389, true, (24993/62500)⟩⟩, ⟨.polynomial 83, [64, 17, 96], ⟨469, true, (348977/1000000)⟩⟩, ⟨.polynomial 84, [10, 64, 96], ⟨189, true, (402369/1000000)⟩⟩, ⟨.polynomial 43, [35, 82], ⟨168, true, (68789/500000)⟩⟩, ⟨.polynomial 47, [40], ⟨134, false, (171949/250000)⟩⟩]
def state77 : List Endpoint := [⟨134, false, (171949/250000)⟩, ⟨168, true, (68789/500000)⟩, ⟨189, true, (402369/1000000)⟩, ⟨469, true, (348977/1000000)⟩, ⟨389, true, (24993/62500)⟩, ⟨349, true, (206339/500000)⟩, ⟨349, false, (764851/1000000)⟩, ⟨278, true, (18633/50000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨134, false, (171949/250000)⟩, ⟨168, true, (68789/500000)⟩, ⟨189, true, (402369/1000000)⟩, ⟨469, true, (348977/1000000)⟩, ⟨389, true, (24993/62500)⟩, ⟨349, true, (206339/500000)⟩, ⟨349, false, (764851/1000000)⟩, ⟨278, true, (18633/50000)⟩, ⟨239, true, (4191/12500)⟩, ⟨235, true, (66089/200000)⟩, ⟨89, true, (437679/1000000)⟩, ⟨24, true, (356553/1000000)⟩, ⟨347, true, (109647/500000)⟩, ⟨178, true, (183311/1000000)⟩, ⟨47, true, (121911/1000000)⟩, ⟨578, true, (136907/1000000)⟩, ⟨346, true, (16659/125000)⟩, ⟨69, true, (41231/200000)⟩, ⟨268, true, (108123/1000000)⟩, ⟨479, true, (3137/31250)⟩, ⟨279, true, (76237/500000)⟩, ⟨269, true, (933/6250)⟩, ⟨18, true, (13443/100000)⟩, ⟨14, true, (72737/500000)⟩, ⟨345, true, (73421/500000)⟩, ⟨148, true, (116303/500000)⟩, ⟨248, true, (41281/250000)⟩, ⟨48, true, (106973/500000)⟩, ⟨356, true, (28889/200000)⟩, ⟨689, true, (357537/1000000)⟩, ⟨139, true, (197577/500000)⟩, ⟨137, true, (42549/125000)⟩, ⟨247, true, (341593/1000000)⟩, ⟨245, true, (203311/500000)⟩, ⟨56, true, (13457/40000)⟩, ⟨25, true, (25117/62500)⟩, ⟨478, true, (119139/1000000)⟩, ⟨17, true, (51371/500000)⟩, ⟨137, false, (535717/1000000)⟩, ⟨78, true, (215147/1000000)⟩, ⟨27, true, (3373/15625)⟩, ⟨36, true, (4749/50000)⟩, ⟨26, true, (128577/1000000)⟩, ⟨456, true, (110311/500000)⟩, ⟨368, true, (125567/1000000)⟩, ⟨13, true, (114321/1000000)⟩, ⟨15, true, (114321/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨249, false, (876309/1000000)⟩, ⟨245, false, (135036790201/200000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 25, 26, 28, 31, 32, 33, 34, 37, 42, 44, 48, 49, 50, 54, 55, 56, 58, 59, 60, 62, 63, 65, 66, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 48, [24], ⟨135, false, (426579/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [63, 83, 93, 41, 94, 10], ⟨357, true, (138077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [63, 20, 92, 44, 25, 88, 27], ⟨146, true, (226837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [64, 21, 93, 45, 17, 35, 39], ⟨467, true, (3113/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 32, 38, 45, 95, 34, 72], ⟨169, true, (13089/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [64, 49, 95, 46, 42, 36, 18], ⟨167, true, (77227/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [64, 21, 45, 98, 97, 74, 8], ⟨179, true, (126071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [64, 50, 90, 92, 101, 30, 53], ⟨16, true, (25791/250000)⟩⟩]
def state78 : List Endpoint := [⟨16, true, (25791/250000)⟩, ⟨179, true, (126071/1000000)⟩, ⟨167, true, (77227/500000)⟩, ⟨169, true, (13089/62500)⟩, ⟨467, true, (3113/20000)⟩, ⟨146, true, (226837/1000000)⟩, ⟨357, true, (138077/1000000)⟩, ⟨135, false, (426579/500000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [64, 11, 29, 93, 95, 86, 12], ⟨368, true, (125569/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [63, 38, 30, 27, 42, 81, 80], ⟨456, true, (110479/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [64, 73, 30, 17, 43, 82, 81], ⟨457, true, (126283/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [11, 8, 87, 27, 106, 22, 105], ⟨26, true, (32159/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [12, 9, 88, 28, 18, 62], ⟨469, false, (302347/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 82, 44, 11, 108, 48, 107], ⟨27, true, (216233/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [52, 8, 89, 90, 91, 12], ⟨356, true, (144447/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [53, 9, 90, 91, 93, 40, 51], ⟨468, true, (121773/1000000)⟩⟩]
def state79 : List Endpoint := [⟨468, true, (121773/1000000)⟩, ⟨356, true, (144447/1000000)⟩, ⟨27, true, (216233/1000000)⟩, ⟨469, false, (302347/500000)⟩, ⟨26, true, (32159/250000)⟩, ⟨457, true, (126283/1000000)⟩, ⟨456, true, (110479/500000)⟩, ⟨368, true, (125569/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [69, 11, 90, 92, 15, 84], ⟨156, false, (14967/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [67, 10, 36, 87, 44, 39, 27], ⟨78, true, (215413/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [68, 11, 37, 88, 18, 71], ⟨137, false, (133893/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [69, 12, 38, 89, 3, 20, 48], ⟨678, true, (2681/15625)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [7, 84, 39, 16, 43, 12, 111], ⟨17, true, (102757/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 15, 88, 90, 93, 46, 5], ⟨478, true, (29789/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [71, 35, 37, 91, 56, 14, 112], ⟨67, true, (37621/250000)⟩⟩, ⟨.polynomial 0, [9, 115, 105], ⟨25, true, (402233/1000000)⟩⟩]
def state80 : List Endpoint := [⟨25, true, (402233/1000000)⟩, ⟨67, true, (37621/250000)⟩, ⟨478, true, (29789/250000)⟩, ⟨17, true, (102757/1000000)⟩, ⟨678, true, (2681/15625)⟩, ⟨137, false, (133893/250000)⟩, ⟨78, true, (215413/1000000)⟩, ⟨156, false, (14967/25000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨25, true, (402233/1000000)⟩, ⟨67, true, (37621/250000)⟩, ⟨478, true, (29789/250000)⟩, ⟨17, true, (102757/1000000)⟩, ⟨678, true, (2681/15625)⟩, ⟨137, false, (133893/250000)⟩, ⟨78, true, (215413/1000000)⟩, ⟨356, true, (144447/1000000)⟩, ⟨27, true, (216233/1000000)⟩, ⟨26, true, (32159/250000)⟩, ⟨457, true, (126283/1000000)⟩, ⟨456, true, (110479/500000)⟩, ⟨368, true, (125569/1000000)⟩, ⟨179, true, (126071/1000000)⟩, ⟨167, true, (77227/500000)⟩, ⟨169, true, (13089/62500)⟩, ⟨467, true, (3113/20000)⟩, ⟨357, true, (138077/1000000)⟩, ⟨135, false, (426579/500000)⟩, ⟨134, false, (171949/250000)⟩, ⟨168, true, (68789/500000)⟩, ⟨389, true, (24993/62500)⟩, ⟨349, true, (206339/500000)⟩, ⟨239, true, (4191/12500)⟩, ⟨347, true, (109647/500000)⟩, ⟨69, true, (41231/200000)⟩, ⟨268, true, (108123/1000000)⟩, ⟨479, true, (3137/31250)⟩, ⟨345, true, (73421/500000)⟩, ⟨248, true, (41281/250000)⟩, ⟨13, true, (114321/1000000)⟩, ⟨15, true, (114321/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨158, false, (200116440231/250000000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨129, false, (135421413567/250000000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (226572521657/500000000000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 28, 29, 32, 36, 41, 42, 43, 48, 50, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.polynomial 53, [75, 1, 50], ⟨56, true, (84121/250000)⟩⟩, ⟨.polynomial 55, [69, 67, 12], ⟨245, true, (203479/500000)⟩⟩, ⟨.polynomial 56, [70, 66, 18], ⟨247, true, (6833/20000)⟩⟩, ⟨.polynomial 57, [67, 29, 7], ⟨278, true, (372707/1000000)⟩⟩, ⟨.polynomial 59, [21, 60, 52], ⟨359, true, (324077/1000000)⟩⟩, ⟨.polynomial 60, [64, 63, 19], ⟨137, true, (170227/500000)⟩⟩, ⟨.polynomial 61, [65, 18, 26], ⟨138, true, (356147/1000000)⟩⟩, ⟨.polynomial 62, [66, 64, 22], ⟨139, true, (12357/31250)⟩⟩]
def state81 : List Endpoint := [⟨139, true, (12357/31250)⟩, ⟨138, true, (356147/1000000)⟩, ⟨137, true, (170227/500000)⟩, ⟨359, true, (324077/1000000)⟩, ⟨278, true, (372707/1000000)⟩, ⟨247, true, (6833/20000)⟩, ⟨245, true, (203479/500000)⟩, ⟨56, true, (84121/250000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 64, [18, 61, 60], ⟨145, true, (312283/1000000)⟩⟩, ⟨.polynomial 65, [62, 36, 22], ⟨149, true, (63891/200000)⟩⟩, ⟨.polynomial 66, [62, 60, 24], ⟨156, true, (170227/500000)⟩⟩, ⟨.polynomial 67, [15, 58, 57], ⟨689, true, (22349/62500)⟩⟩, ⟨.polynomial 90, [82, 79, 35, 41, 51], ⟨234, true, (136829/1000000)⟩⟩, ⟨.polynomial 91, [89, 72, 43, 20, 31], ⟨36, true, (47503/500000)⟩⟩, ⟨.polynomial 68, [42, 7, 75, 74, 33], ⟨358, true, (84937/500000)⟩⟩, ⟨.polynomial 102, [75, 73, 32, 74, 20], ⟨356, true, (72243/500000)⟩⟩]
def state82 : List Endpoint := [⟨356, true, (72243/500000)⟩, ⟨358, true, (84937/500000)⟩, ⟨36, true, (47503/500000)⟩, ⟨234, true, (136829/1000000)⟩, ⟨689, true, (22349/62500)⟩, ⟨156, true, (170227/500000)⟩, ⟨149, true, (63891/200000)⟩, ⟨145, true, (312283/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 70, [3, 71, 14, 77, 48], ⟨248, true, (41317/250000)⟩⟩, ⟨.polynomial 6, [79, 72, 78, 8, 49], ⟨148, true, (23263/100000)⟩⟩, ⟨.polynomial 71, [79, 72, 40, 73, 50], ⟨489, true, (76843/500000)⟩⟩, ⟨.polynomial 72, [79, 74, 4, 10, 53], ⟨345, true, (73451/500000)⟩⟩, ⟨.polynomial 73, [5, 74, 15, 75, 52], ⟨589, true, (75061/500000)⟩⟩, ⟨.polynomial 8, [98, 11, 95, 90, 61], ⟨14, true, (145481/1000000)⟩⟩, ⟨.polynomial 74, [93, 68, 18, 78, 59], ⟨279, true, (61/400)⟩⟩, ⟨.polynomial 75, [90, 69, 0, 4, 62], ⟨479, true, (100397/1000000)⟩⟩]
def state83 : List Endpoint := [⟨479, true, (100397/1000000)⟩, ⟨279, true, (61/400)⟩, ⟨14, true, (145481/1000000)⟩, ⟨589, true, (75061/500000)⟩, ⟨345, true, (73451/500000)⟩, ⟨489, true, (76843/500000)⟩, ⟨148, true, (23263/100000)⟩, ⟨248, true, (41317/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 103, [7, 49, 5, 33, 91, 97, 63], ⟨46, true, (33773/250000)⟩⟩, ⟨.polynomial 76, [80, 97, 10, 93, 86, 91, 57], ⟨268, true, (108157/1000000)⟩⟩, ⟨.polynomial 77, [9, 83, 7, 98, 93, 38, 65], ⟨346, true, (66647/500000)⟩⟩, ⟨.polynomial 79, [73, 18, 6, 80, 75, 9, 62], ⟨578, true, (27387/200000)⟩⟩, ⟨.polynomial 94, [104, 81, 59, 52, 58, 38, 46], ⟨47, true, (121957/1000000)⟩⟩, ⟨.polynomial 80, [84, 23, 14, 82, 90, 81, 61], ⟨178, true, (45841/250000)⟩⟩, ⟨.polynomial 81, [17, 76, 27, 51, 101, 11, 69], ⟨347, true, (219357/1000000)⟩⟩, ⟨.polynomial 82, [40, 6, 99], ⟨24, true, (44591/125000)⟩⟩]
def state84 : List Endpoint := [⟨24, true, (44591/125000)⟩, ⟨347, true, (219357/1000000)⟩, ⟨178, true, (45841/250000)⟩, ⟨47, true, (121957/1000000)⟩, ⟨578, true, (27387/200000)⟩, ⟨346, true, (66647/500000)⟩, ⟨268, true, (108157/1000000)⟩, ⟨46, true, (33773/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨24, true, (44591/125000)⟩, ⟨347, true, (219357/1000000)⟩, ⟨178, true, (45841/250000)⟩, ⟨47, true, (121957/1000000)⟩, ⟨578, true, (27387/200000)⟩, ⟨346, true, (66647/500000)⟩, ⟨268, true, (108157/1000000)⟩, ⟨479, true, (100397/1000000)⟩, ⟨279, true, (61/400)⟩, ⟨14, true, (145481/1000000)⟩, ⟨345, true, (73451/500000)⟩, ⟨148, true, (23263/100000)⟩, ⟨356, true, (72243/500000)⟩, ⟨36, true, (47503/500000)⟩, ⟨689, true, (22349/62500)⟩, ⟨156, true, (170227/500000)⟩, ⟨145, true, (312283/1000000)⟩, ⟨139, true, (12357/31250)⟩, ⟨137, true, (170227/500000)⟩, ⟨247, true, (6833/20000)⟩, ⟨245, true, (203479/500000)⟩, ⟨56, true, (84121/250000)⟩, ⟨25, true, (402233/1000000)⟩, ⟨478, true, (29789/250000)⟩, ⟨17, true, (102757/1000000)⟩, ⟨678, true, (2681/15625)⟩, ⟨137, false, (133893/250000)⟩, ⟨78, true, (215413/1000000)⟩, ⟨27, true, (216233/1000000)⟩, ⟨26, true, (32159/250000)⟩, ⟨368, true, (125569/1000000)⟩, ⟨179, true, (126071/1000000)⟩, ⟨13, true, (114321/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (39334602183/62500000000)⟩, ⟨149, false, (59004297999/125000000000)⟩, ⟨145, false, (273427478343/500000000000)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨139, false, (164391702441/250000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨58, false, (108746041749/125000000000)⟩, ⟨38, false, (287686683777/500000000000)⟩, ⟨35, false, (436557/500000)⟩, ⟨28, false, (632312040993/1100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (52791551083/100000000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 16, 18, 20, 21, 23, 24, 26, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40, 41, 44, 45, 62, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 31, [69, 64, 12], ⟨235, true, (165243/500000)⟩⟩, ⟨.polynomial 34, [63, 7, 26], ⟨278, true, (372741/1000000)⟩⟩, ⟨.polynomial 35, [3, 57, 9], ⟨349, true, (206377/500000)⟩⟩, ⟨.polynomial 84, [5, 34, 48], ⟨189, true, (80487/200000)⟩⟩, ⟨.polynomial 43, [18, 38], ⟨168, true, (34399/250000)⟩⟩, ⟨.polynomial 47, [21], ⟨134, false, (687717/1000000)⟩⟩, ⟨.polynomial 48, [16], ⟨135, false, (426549/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [51, 70, 79, 35, 80, 6], ⟨357, true, (69041/500000)⟩⟩]
def state85 : List Endpoint := [⟨357, true, (69041/500000)⟩, ⟨135, false, (426549/500000)⟩, ⟨134, false, (687717/1000000)⟩, ⟨168, true, (34399/250000)⟩, ⟨189, true, (80487/200000)⟩, ⟨349, true, (206377/500000)⟩, ⟨278, true, (372741/1000000)⟩, ⟨235, true, (165243/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [51, 14, 78, 37, 17, 75, 19], ⟨146, true, (28357/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 15, 79, 38, 12, 28, 32], ⟨467, true, (155679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [52, 22, 31, 23, 81, 27, 60], ⟨169, true, (209549/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 41, 81, 24, 35, 29, 13], ⟨167, true, (77243/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [52, 16, 39, 84, 83, 62, 8], ⟨179, true, (63039/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [52, 58, 21, 11, 33, 67, 66], ⟨457, true, (126319/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 5, 72, 19, 89, 14, 88], ⟨26, true, (128663/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [8, 30, 73, 27, 88, 47], ⟨36, true, (47509/500000)⟩⟩]
def state86 : List Endpoint := [⟨36, true, (47509/500000)⟩, ⟨26, true, (128663/1000000)⟩, ⟨457, true, (126319/1000000)⟩, ⟨179, true, (63039/500000)⟩, ⟨167, true, (77243/500000)⟩, ⟨169, true, (209549/1000000)⟩, ⟨467, true, (155679/1000000)⟩, ⟨146, true, (28357/125000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [9, 31, 74, 28, 49, 52], ⟨456, false, (4889/12500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [10, 68, 35, 9, 92, 39, 91], ⟨27, true, (27051/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [44, 6, 75, 76, 78, 29, 41], ⟨468, true, (30447/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [54, 6, 26, 71, 13, 57], ⟨137, false, (535507/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [55, 7, 27, 72, 1, 15, 34], ⟨678, true, (85803/500000)⟩⟩, ⟨.polynomial 51, [5, 91, 51], ⟨38, true, (313587/1000000)⟩⟩, ⟨.polynomial 57, [84, 28, 1], ⟨278, true, (372763/1000000)⟩⟩, ⟨.polynomial 104, [28, 81, 14], ⟨134, true, (9063/20000)⟩⟩]
def state87 : List Endpoint := [⟨134, true, (9063/20000)⟩, ⟨278, true, (372763/1000000)⟩, ⟨38, true, (313587/1000000)⟩, ⟨678, true, (85803/500000)⟩, ⟨137, false, (535507/1000000)⟩, ⟨468, true, (30447/250000)⟩, ⟨27, true, (27051/125000)⟩, ⟨456, false, (4889/12500)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨134, true, (9063/20000)⟩, ⟨278, true, (372763/1000000)⟩, ⟨38, true, (313587/1000000)⟩, ⟨137, false, (535507/1000000)⟩, ⟨27, true, (27051/125000)⟩, ⟨456, false, (4889/12500)⟩, ⟨26, true, (128663/1000000)⟩, ⟨457, true, (126319/1000000)⟩, ⟨179, true, (63039/500000)⟩, ⟨169, true, (209549/1000000)⟩, ⟨467, true, (155679/1000000)⟩, ⟨357, true, (69041/500000)⟩, ⟨134, false, (687717/1000000)⟩, ⟨168, true, (34399/250000)⟩, ⟨349, true, (206377/500000)⟩, ⟨479, true, (100397/1000000)⟩, ⟨345, true, (73451/500000)⟩, ⟨368, true, (125569/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨378, false, (218588092991/550000000000)⟩, ⟨289, false, (876309/1000000)⟩, ⟨25, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 4, 6, 7, 9, 10, 11, 13, 14, 16, 18, 19, 21, 31, 34, 54, 57, 61, 63, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 61, [35, 17, 13], ⟨138, true, (71233/200000)⟩⟩, ⟨.polynomial 62, [36, 34, 10], ⟨139, true, (395549/1000000)⟩⟩, ⟨.polynomial 64, [9, 31, 30], ⟨145, true, (312319/1000000)⟩⟩, ⟨.polynomial 88, [13, 18, 26], ⟨469, true, (87269/250000)⟩⟩, ⟨.polynomial 68, [20, 3, 41, 40, 16], ⟨358, true, (169929/1000000)⟩⟩, ⟨.polynomial 102, [41, 39, 16, 40, 8], ⟨356, true, (28901/200000)⟩⟩, ⟨.polynomial 6, [6, 37, 43, 3, 24], ⟨148, true, (116321/500000)⟩⟩, ⟨.polynomial 71, [44, 37, 21, 38, 25], ⟨489, true, (153709/1000000)⟩⟩]
def state88 : List Endpoint := [⟨489, true, (153709/1000000)⟩, ⟨148, true, (116321/500000)⟩, ⟨356, true, (28901/200000)⟩, ⟨358, true, (169929/1000000)⟩, ⟨469, true, (87269/250000)⟩, ⟨145, true, (312319/1000000)⟩, ⟨139, true, (395549/1000000)⟩, ⟨138, true, (71233/200000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 93, [50, 33, 48, 4, 13], ⟨269, true, (149343/1000000)⟩⟩, ⟨.polynomial 74, [52, 31, 10, 41, 28], ⟨279, true, (152513/1000000)⟩⟩, ⟨.polynomial 75, [51, 32, 0, 2, 30], ⟨479, true, (100403/1000000)⟩⟩, ⟨.polynomial 76, [42, 55, 6, 53, 48, 51, 29], ⟨268, true, (54087/500000)⟩⟩, ⟨.polynomial 105, [18, 57, 0], ⟨28, true, (329837/1000000)⟩⟩, ⟨.polynomial 31, [57, 53, 7], ⟨235, true, (66101/200000)⟩⟩, ⟨.polynomial 97, [58, 5, 47], ⟨239, true, (335343/1000000)⟩⟩, ⟨.polynomial 33, [54, 5, 39], ⟨259, true, (338513/1000000)⟩⟩]
def state89 : List Endpoint := [⟨259, true, (338513/1000000)⟩, ⟨239, true, (335343/1000000)⟩, ⟨235, true, (66101/200000)⟩, ⟨28, true, (329837/1000000)⟩, ⟨268, true, (54087/500000)⟩, ⟨479, true, (100403/1000000)⟩, ⟨279, true, (152513/1000000)⟩, ⟨269, true, (149343/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨259, true, (338513/1000000)⟩, ⟨239, true, (335343/1000000)⟩, ⟨235, true, (66101/200000)⟩, ⟨28, true, (329837/1000000)⟩, ⟨479, true, (100403/1000000)⟩, ⟨148, true, (116321/500000)⟩, ⟨356, true, (28901/200000)⟩, ⟨145, true, (312319/1000000)⟩, ⟨139, true, (395549/1000000)⟩, ⟨38, true, (313587/1000000)⟩, ⟨27, true, (27051/125000)⟩, ⟨179, true, (63039/500000)⟩, ⟨25, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 5, 9, 10, 13, 14, 18, 20, 24, 37, 42, 43, 45, 50, 51, 52, 53, 54, 55, 57, 60, 61, 62, 63, 64, 65, 66] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.polynomial 106, [15, 4, 11], ⟨149, true, (319481/1000000)⟩⟩, ⟨.polynomial 47, [8], ⟨134, false, (687681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [14, 23, 28, 12, 29, 4], ⟨357, true, (27617/200000)⟩⟩]
def state90 : List Endpoint := [⟨357, true, (27617/200000)⟩, ⟨134, false, (687681/1000000)⟩, ⟨149, true, (319481/1000000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-313587/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-335343/1000000),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-338513/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((687681/1000000),[])]
def factor9 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-395549/1000000),[])]
def factor11 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-116321/500000),[])]
def factor12 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((687681/1000000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-319481/1000000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-28901/200000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-100403/1000000),[])]
def factor21 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor29 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor30 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-329837/1000000),[])]
def factor31 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor32 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[6, 9]), (1,[6]), (1,[4, 9]), (1,[7, 8]), (-1,[4, 7]), (-1,[8]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-27617/200000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨38, true, (313587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((313587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨239, true, (335343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((335343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (338513/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((338513/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (687681/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((687681/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (395549/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((395549/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (116321/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((116321/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (312319/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((312319/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (319481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((319481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (28901/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((28901/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (100403/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((100403/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨28, true, (329837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((329837/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (27617/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((27617/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((26671/125000),(27567/50000)), ((1437/10000),(433977/1000000)), ((31357/50000),(165827/200000)), ((434427/1000000),(11102/15625)), ((31357/50000),(165827/200000)), ((325103/500000),(860547/1000000)), ((21501/62500),(343371/500000)), ((27119/200000),(43069/100000)), ((198269/400000),(330601/500000)), ((59667/100000),(400427/500000)), ((210007/250000),1), ((166239/1000000),(92221/200000)), ((40561/250000),(247659/500000)), ((107693/125000),1)]

def box0 : Box := [((24819/200000),(573939/1000000)), ((123701/1000000),(537771/1000000)), ((149369/250000),(872393/1000000)), ((424507/1000000),(43349/50000)), ((149369/250000),(436557/500000)), ((325103/500000),(175181/200000)), ((57793/200000),(147231/200000)), ((62041/500000),(482171/1000000)), ((198269/400000),(181961/250000)), ((567691/1000000),(42089/50000)), ((817701/1000000),1), ((27637/200000),(31657/55000)), ((123701/1000000),(534601/1000000)), ((395979/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(24819/200000)⟩, ⟨1,1,true,(123701/1000000)⟩, ⟨2,11,true,(27637/200000)⟩, ⟨3,12,true,(123701/1000000)⟩, ⟨4,1,false,(537771/1000000)⟩, ⟨5,10,true,(817701/1000000)⟩, ⟨6,12,false,(534601/1000000)⟩, ⟨7,2,false,(872393/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors splitBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((24819/200000),(573939/1000000)), ((123701/1000000),(537771/1000000)), ((149369/250000),(872393/1000000)), ((424507/1000000),(712871/1000000)), ((598029/1000000),(436557/500000)), ((325103/500000),(436657/500000)), ((57793/200000),(147231/200000)), ((15527/125000),(482171/1000000)), ((198269/400000),(181961/250000)), ((567691/1000000),(42089/50000)), ((817701/1000000),1), ((27637/200000),(254999/500000)), ((139019/1000000),(534601/1000000)), ((212257/250000),1)]
def cutGroup1 : List Cut := [⟨8,3,false,(712929/1000000)⟩, ⟨9,4,true,(598029/1000000)⟩, ⟨10,12,true,(139019/1000000)⟩, ⟨11,11,false,(254999/500000)⟩, ⟨12,3,false,(712871/1000000)⟩, ⟨13,13,true,(212257/250000)⟩, ⟨14,5,false,(436657/500000)⟩, ⟨15,7,true,(15527/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((24819/200000),(573939/1000000)), ((123701/1000000),(537771/1000000)), ((598921/1000000),(872393/1000000)), ((424507/1000000),(712871/1000000)), ((598921/1000000),(436557/500000)), ((325103/500000),(436657/500000)), ((297439/1000000),(182059/250000)), ((15527/125000),(461921/1000000)), ((198269/400000),(90489/125000)), ((144733/250000),(832403/1000000)), ((817701/1000000),1), ((27637/200000),(254999/500000)), ((139019/1000000),(534601/1000000)), ((212257/250000),1)]
def cutGroup2 : List Cut := [⟨16,6,true,(297439/1000000)⟩, ⟨17,6,false,(182059/250000)⟩, ⟨18,9,true,(144733/250000)⟩, ⟨19,7,false,(461921/1000000)⟩, ⟨20,9,false,(832403/1000000)⟩, ⟨21,4,true,(598921/1000000)⟩, ⟨21,8,false,(90489/125000)⟩, ⟨22,2,true,(598921/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((15527/125000),(573939/1000000)), ((125207/1000000),(478167/1000000)), ((598921/1000000),(838173/1000000)), ((424507/1000000),(712871/1000000)), ((598921/1000000),(838173/1000000)), ((325103/500000),(866983/1000000)), ((297439/1000000),(182059/250000)), ((15527/125000),(461921/1000000)), ((198269/400000),(90489/125000)), ((144733/250000),(832403/1000000)), ((817701/1000000),1), ((27637/200000),(480997/1000000)), ((139019/1000000),(534601/1000000)), ((212257/250000),1)]
def cutGroup3 : List Cut := [⟨22,4,false,(872393/1000000)⟩, ⟨23,0,true,(15527/125000)⟩, ⟨24,2,false,(838173/1000000)⟩, ⟨24,11,false,(480997/1000000)⟩, ⟨25,4,false,(838173/1000000)⟩, ⟨26,5,false,(866983/1000000)⟩, ⟨27,1,true,(125207/1000000)⟩, ⟨28,1,false,(478167/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((7653/40000),(278089/500000)), ((137643/1000000),(230377/500000)), ((598921/1000000),(838173/1000000)), ((425243/1000000),(712871/1000000)), ((598921/1000000),(838173/1000000)), ((325103/500000),(866983/1000000)), ((297439/1000000),(182059/250000)), ((15527/125000),(461921/1000000)), ((198269/400000),(90489/125000)), ((144733/250000),(832403/1000000)), ((16637/20000),1), ((151131/1000000),(480997/1000000)), ((139019/1000000),(534601/1000000)), ((212257/250000),1)]
def cutGroup4 : List Cut := [⟨28,3,true,(425243/1000000)⟩, ⟨29,0,false,(278089/500000)⟩, ⟨0,0,true,(130441/1000000)⟩, ⟨30,0,true,(7653/40000)⟩, ⟨1,1,true,(137643/1000000)⟩, ⟨2,11,true,(151131/1000000)⟩, ⟨5,1,false,(230377/500000)⟩, ⟨5,10,true,(16637/20000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((7653/40000),(278089/500000)), ((137643/1000000),(230377/500000)), ((598921/1000000),(834443/1000000)), ((425243/1000000),(355401/500000)), ((123689/200000),(838173/1000000)), ((325103/500000),(866983/1000000)), ((297439/1000000),(182059/250000)), ((15527/125000),(461921/1000000)), ((198269/400000),(90489/125000)), ((144733/250000),(832403/1000000)), ((16637/20000),1), ((151131/1000000),(480997/1000000)), ((31887/200000),(24983/50000)), ((857281/1000000),1)]
def cutGroup5 : List Cut := [⟨31,12,false,(533551/1000000)⟩, ⟨6,12,false,(24983/50000)⟩, ⟨7,2,false,(834443/1000000)⟩, ⟨8,3,false,(712777/1000000)⟩, ⟨9,4,true,(123689/200000)⟩, ⟨10,12,true,(31887/200000)⟩, ⟨12,3,false,(355401/500000)⟩, ⟨13,13,true,(857281/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((7653/40000),(278089/500000)), ((137643/1000000),(230377/500000)), ((598921/1000000),(834443/1000000)), ((425243/1000000),(355401/500000)), ((123689/200000),(838173/1000000)), ((325103/500000),(431491/500000)), ((63293/200000),(691661/1000000)), ((133467/1000000),(461921/1000000)), ((198269/400000),(699463/1000000)), ((146463/250000),(832403/1000000)), ((16637/20000),1), ((151131/1000000),(480997/1000000)), ((31887/200000),(24983/50000)), ((857281/1000000),1)]
def cutGroup6 : List Cut := [⟨14,5,false,(431491/500000)⟩, ⟨15,7,true,(133467/1000000)⟩, ⟨16,6,true,(63293/200000)⟩, ⟨32,6,false,(176249/250000)⟩, ⟨33,8,false,(705091/1000000)⟩, ⟨17,6,false,(691661/1000000)⟩, ⟨34,8,false,(699463/1000000)⟩, ⟨18,9,true,(146463/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((7653/40000),(278089/500000)), ((137643/1000000),(230377/500000)), ((309937/500000),(833831/1000000)), ((425243/1000000),(355401/500000)), ((309937/500000),(834443/1000000)), ((325103/500000),(431491/500000)), ((63293/200000),(691661/1000000)), ((133467/1000000),(219693/500000)), ((198269/400000),(335583/500000)), ((146463/250000),(100489/125000)), ((16637/20000),1), ((151131/1000000),(466147/1000000)), ((31887/200000),(24983/50000)), ((857281/1000000),1)]
def cutGroup7 : List Cut := [⟨19,7,false,(219693/500000)⟩, ⟨20,9,false,(100489/125000)⟩, ⟨21,4,true,(309937/500000)⟩, ⟨21,8,false,(335583/500000)⟩, ⟨22,2,true,(309937/500000)⟩, ⟨22,4,false,(834443/1000000)⟩, ⟨24,2,false,(833831/1000000)⟩, ⟨24,11,false,(466147/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((26671/125000),(553867/1000000)), ((35839/250000),(230377/500000)), ((309937/500000),(833831/1000000)), ((431877/1000000),(355401/500000)), ((309937/500000),(833831/1000000)), ((325103/500000),(862099/1000000)), ((63293/200000),(691661/1000000)), ((133467/1000000),(219693/500000)), ((198269/400000),(335583/500000)), ((146463/250000),(100489/125000)), ((16637/20000),1), ((166239/1000000),(466147/1000000)), ((31887/200000),(24983/50000)), ((857281/1000000),1)]
def cutGroup8 : List Cut := [⟨25,4,false,(833831/1000000)⟩, ⟨26,5,false,(862099/1000000)⟩, ⟨27,1,true,(27729/200000)⟩, ⟨28,3,true,(431877/1000000)⟩, ⟨29,0,false,(553867/1000000)⟩, ⟨30,0,true,(26671/125000)⟩, ⟨1,1,true,(35839/250000)⟩, ⟨2,11,true,(166239/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((26671/125000),(553867/1000000)), ((35839/250000),(433977/1000000)), ((309937/500000),(829221/1000000)), ((431877/1000000),(11102/15625)), ((310627/500000),(833831/1000000)), ((325103/500000),(862099/1000000)), ((63293/200000),(691661/1000000)), ((133467/1000000),(219693/500000)), ((198269/400000),(335583/500000)), ((146463/250000),(100489/125000)), ((210007/250000),1), ((166239/1000000),(466147/1000000)), ((40561/250000),(247659/500000)), ((857281/1000000),1)]
def cutGroup9 : List Cut := [⟨5,1,false,(433977/1000000)⟩, ⟨5,10,true,(210007/250000)⟩, ⟨6,12,false,(247659/500000)⟩, ⟨7,2,false,(829221/1000000)⟩, ⟨8,3,false,(355331/500000)⟩, ⟨9,4,true,(310627/500000)⟩, ⟨10,12,true,(40561/250000)⟩, ⟨12,3,false,(11102/15625)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((26671/125000),(553867/1000000)), ((35839/250000),(433977/1000000)), ((309937/500000),(829221/1000000)), ((431877/1000000),(11102/15625)), ((310627/500000),(833831/1000000)), ((325103/500000),(861523/1000000)), ((21501/62500),(343371/500000)), ((27119/200000),(43069/100000)), ((198269/400000),(335583/500000)), ((59667/100000),(100489/125000)), ((210007/250000),1), ((166239/1000000),(466147/1000000)), ((40561/250000),(247659/500000)), ((107693/125000),1)]
def cutGroup10 : List Cut := [⟨13,13,true,(107693/125000)⟩, ⟨14,5,false,(861523/1000000)⟩, ⟨15,7,true,(27119/200000)⟩, ⟨16,6,true,(21501/62500)⟩, ⟨32,6,false,(343439/500000)⟩, ⟨17,6,false,(343371/500000)⟩, ⟨18,9,true,(59667/100000)⟩, ⟨19,7,false,(43069/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((26671/125000),(553867/1000000)), ((35839/250000),(433977/1000000)), ((31357/50000),(165827/200000)), ((431877/1000000),(11102/15625)), ((31357/50000),(165827/200000)), ((325103/500000),(861523/1000000)), ((21501/62500),(343371/500000)), ((27119/200000),(43069/100000)), ((198269/400000),(330601/500000)), ((59667/100000),(400427/500000)), ((210007/250000),1), ((166239/1000000),(92221/200000)), ((40561/250000),(247659/500000)), ((107693/125000),1)]
def cutGroup11 : List Cut := [⟨20,9,false,(400427/500000)⟩, ⟨21,4,true,(31357/50000)⟩, ⟨21,8,false,(330601/500000)⟩, ⟨22,2,true,(31357/50000)⟩, ⟨22,4,false,(829221/1000000)⟩, ⟨24,2,false,(165827/200000)⟩, ⟨24,11,false,(92221/200000)⟩, ⟨25,4,false,(165827/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨26,5,false,(860547/1000000)⟩, ⟨27,1,true,(1437/10000)⟩, ⟨28,3,true,(434427/1000000)⟩, ⟨29,0,false,(27567/50000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : splitBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state90, e.Holds (areaVars W)) :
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  exact coordinate_bounds p hbox hs hstate90


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (5,2,7) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6034246647/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((7490677997/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-5766970821/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-33122190911/400000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-15085408369/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-17903607493/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((2321319669/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-299055840863/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-27500773309/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-6784190691/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-35752722079/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-6998113233/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,7,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((13176917051/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (1,7,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((36330067177/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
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
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((137087/200000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (5,2,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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
    have hl := p.domain.triangle_checked (t := (2,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((137087/200000))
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

def seeds : List Endpoint := [⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨145, false, (105740784233/200000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨138, false, (15251023603/25000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨357, false, (26677/80000)⟩, ⟨135, false, (165827/200000)⟩, ⟨349, false, (2746803223/3906250000)⟩, ⟨345, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨247, false, (213145969177/400000000000)⟩, ⟨124, false, (8389892697/10000000000)⟩, ⟨245, false, (8078507639/12500000000)⟩, ⟨235, false, (137087/200000)⟩, ⟨89, false, (404987921011/500000000000)⟩, ⟨58, false, (165141660683/200000000000)⟩, ⟨45, false, (32399852937/50000000000)⟩, ⟨39, false, (94738641793/125000000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨34, false, (34166417119/50000000000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨25, false, (16296085293/25000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (69246969823/500000000000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (174904648941/1000000000000)⟩, ⟨134, true, (94259215767/200000000000)⟩, ⟨345, true, (34173/200000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (336160699009/1000000000000)⟩, ⟨127, true, (299055840863/1000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (21673847019/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (15833582881/50000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (6034246647/20000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (8042057369/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (294755783253/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((294755783253/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (150213595709/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((150213595709/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (228336611361/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((228336611361/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (105740784233/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((105740784233/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (458770211/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((458770211/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (143690697611/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((143690697611/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (306042591849/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((306042591849/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (15251023603/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((15251023603/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (18643/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((18643/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (26677/80000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((26677/80000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (165827/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((165827/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2746803223/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2746803223/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (18643/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((18643/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (53326078999/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((53326078999/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (486763813527/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((486763813527/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (53015249107/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((53015249107/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (213145969177/400000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((213145969177/400000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (8389892697/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((8389892697/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (8078507639/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((8078507639/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (137087/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((137087/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (404987921011/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((404987921011/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (165141660683/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((165141660683/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (32399852937/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((32399852937/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (94738641793/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((94738641793/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (4947500221/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((4947500221/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (165827/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((165827/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (34166417119/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((34166417119/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (23389837347/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((23389837347/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1076746461/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1076746461/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (16296085293/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((16296085293/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (155105982669/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((155105982669/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,6) true (69246969823/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-69246969823/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (3,4,7) true (174904648941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-174904648941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (94259215767/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-94259215767/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (34173/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-34173/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (336160699009/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-336160699009/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (299055840863/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-299055840863/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (556562876917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-556562876917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (21673847019/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-21673847019/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (15833582881/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-15833582881/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (6034246647/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-6034246647/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,7) true (8042057369/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-8042057369/50000000000))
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(1,[245, 126]), (-1,[124, 256]), (-1,[246, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(1,[124, 178]), (-1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (1,[378, 179]), (-1,[379, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (1,[146, 28]), (-1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (-1,[279, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [[(1,[578, 149]), (-1,[789, 145]), (-1,[589, 147]), (-1,[579, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 8 0 3 5 1
def clause : Clause := [[(-1,[35, 178]), (1,[135, 78]), (-1,[15, 378]), (-1,[13, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.supportPent (8,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := earSupportTerms (8,9,1,0,2) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(1,[134, 178]), (-1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 2 6 3 7 8 9
def clause : Clause := [[(1,[378, 269]), (-1,[789, 236]), (-1,[389, 267]), (-1,[379, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 6 2 4 8 9
def clause : Clause := [[(-1,[248, 369]), (-1,[489, 236]), (1,[289, 346]), (-1,[249, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (-1,[137, 489]), (1,[347, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.supportPent (4,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C100

namespace C101
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.supportPent (9,1,0,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C61.terms (by simpa [C61.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.1
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have h := p.upper_area.2
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 8 9 1 0 2 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,6,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [91, 83, 68], ⟨25, true, (346841/1000000)⟩⟩, ⟨.polynomial 1, [72, 70, 47], ⟨245, true, (324493/1000000)⟩⟩, ⟨.polynomial 2, [70, 68, 41], ⟨125, true, (97011/200000)⟩⟩, ⟨.polynomial 3, [97, 88, 96, 93, 32], ⟨13, true, (112283/1000000)⟩⟩, ⟨.polynomial 4, [94, 83, 0, 85, 27], ⟨15, true, (19787/200000)⟩⟩, ⟨.polynomial 5, [77, 74, 76, 2, 23], ⟨126, true, (149889/1000000)⟩⟩, ⟨.polynomial 6, [96, 64, 93, 67, 32], ⟨358, true, (32843/200000)⟩⟩, ⟨.polynomial 7, [82, 65, 81, 66, 12], ⟨234, true, (117511/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (117511/1000000)⟩, ⟨358, true, (32843/200000)⟩, ⟨126, true, (149889/1000000)⟩, ⟨15, true, (19787/200000)⟩, ⟨13, true, (112283/1000000)⟩, ⟨125, true, (97011/200000)⟩, ⟨245, true, (324493/1000000)⟩, ⟨25, true, (346841/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 58, 64, 63, 14], ⟨356, true, (147837/1000000)⟩⟩, ⟨.polynomial 9, [1, 53, 7, 67, 21], ⟨248, true, (55123/500000)⟩⟩, ⟨.polynomial 10, [0, 53, 80, 54, 28], ⟨489, true, (115731/1000000)⟩⟩, ⟨.polynomial 11, [71, 55, 69, 58, 23], ⟨148, true, (187141/1000000)⟩⟩, ⟨.polynomial 12, [102, 80, 95, 89, 41], ⟨357, true, (6941/50000)⟩⟩, ⟨.polynomial 13, [8, 0, 96, 70, 38], ⟨157, true, (94407/1000000)⟩⟩, ⟨.polynomial 14, [107, 55, 93, 86, 28], ⟨14, true, (3991/25000)⟩⟩, ⟨.polynomial 15, [108, 49, 94, 80, 29], ⟨18, true, (117531/1000000)⟩⟩]
def state1 : List Endpoint := [⟨18, true, (117531/1000000)⟩, ⟨14, true, (3991/25000)⟩, ⟨157, true, (94407/1000000)⟩, ⟨357, true, (6941/50000)⟩, ⟨148, true, (187141/1000000)⟩, ⟨489, true, (115731/1000000)⟩, ⟨248, true, (55123/500000)⟩, ⟨356, true, (147837/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 54, 95, 73, 22], ⟨15, true, (61253/500000)⟩⟩, ⟨.polynomial 17, [83, 5, 82, 59, 34], ⟨178, true, (3249/31250)⟩⟩, ⟨.polynomial 18, [106, 55, 101, 70, 27], ⟨67, true, (55041/500000)⟩⟩, ⟨.polynomial 19, [73, 50, 68, 1, 24], ⟨179, true, (49573/500000)⟩⟩, ⟨.polynomial 20, [107, 64, 102, 78, 28], ⟨48, true, (44427/250000)⟩⟩, ⟨.polynomial 21, [95, 10, 83, 79, 25], ⟨248, true, (64119/500000)⟩⟩, ⟨.polynomial 22, [95, 53, 84, 71, 26], ⟨279, true, (30819/200000)⟩⟩, ⟨.polynomial 23, [90, 12, 85, 66, 38], ⟨589, true, (57077/500000)⟩⟩]
def state2 : List Endpoint := [⟨589, true, (57077/500000)⟩, ⟨279, true, (30819/200000)⟩, ⟨248, true, (64119/500000)⟩, ⟨48, true, (44427/250000)⟩, ⟨179, true, (49573/500000)⟩, ⟨67, true, (55041/500000)⟩, ⟨178, true, (3249/31250)⟩, ⟨15, true, (61253/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [94, 55, 1, 13, 37], ⟨479, true, (96547/1000000)⟩⟩, ⟨.polynomial 25, [86, 103, 69, 114, 83, 109, 33], ⟨46, true, (135403/1000000)⟩⟩, ⟨.polynomial 26, [24, 104, 95, 5, 97, 108, 54], ⟨456, true, (161631/1000000)⟩⟩, ⟨.polynomial 27, [99, 105, 21, 6, 98, 11, 55], ⟨146, true, (1037/6250)⟩⟩, ⟨.polynomial 28, [83, 96, 80, 25, 82, 97, 47], ⟨167, true, (23257/200000)⟩⟩, ⟨.polynomial 29, [84, 96, 79, 26, 82, 98, 48], ⟨169, true, (141521/1000000)⟩⟩, ⟨.polynomial 30, [15, 17, 72, 120, 110, 91, 40], ⟨47, true, (24747/200000)⟩⟩, ⟨.polynomial 31, [30, 73, 99, 16, 114, 103, 34], ⟨27, true, (186991/1000000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (186991/1000000)⟩, ⟨47, true, (24747/200000)⟩, ⟨169, true, (141521/1000000)⟩, ⟨167, true, (23257/200000)⟩, ⟨146, true, (1037/6250)⟩, ⟨456, true, (161631/1000000)⟩, ⟨46, true, (135403/1000000)⟩, ⟨479, true, (96547/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [63, 104, 94, 74, 9, 20, 34], ⟨278, true, (317819/1000000)⟩⟩, ⟨.polynomial 33, [64, 93, 81, 75, 82, 21, 35], ⟨378, true, (38181/200000)⟩⟩, ⟨.polynomial 34, [65, 81, 10, 76, 69, 22, 36], ⟨578, true, (4727/40000)⟩⟩, ⟨.polynomial 35, [66, 7, 67, 77, 68, 23, 37], ⟨678, true, (128717/1000000)⟩⟩, ⟨.polynomial 36, [80, 90, 29, 78, 94, 22, 48], ⟨178, true, (26819/200000)⟩⟩, ⟨.polynomial 37, [98, 8, 84, 89, 97, 74, 47], ⟨467, true, (2703/25000)⟩⟩, ⟨.polynomial 38, [110, 116, 23, 101, 131, 78, 68], ⟨168, true, (121297/1000000)⟩⟩, ⟨.polynomial 39, [129, 2, 22, 5, 35, 4, 49], ⟨78, true, (156449/1000000)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (156449/1000000)⟩, ⟨168, true, (121297/1000000)⟩, ⟨467, true, (2703/25000)⟩, ⟨178, true, (26819/200000)⟩, ⟨678, true, (128717/1000000)⟩, ⟨578, true, (4727/40000)⟩, ⟨378, true, (38181/200000)⟩, ⟨278, true, (317819/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨78, true, (156449/1000000)⟩, ⟨168, true, (121297/1000000)⟩, ⟨467, true, (2703/25000)⟩, ⟨178, true, (26819/200000)⟩, ⟨678, true, (128717/1000000)⟩, ⟨378, true, (38181/200000)⟩, ⟨278, true, (317819/1000000)⟩, ⟨27, true, (186991/1000000)⟩, ⟨47, true, (24747/200000)⟩, ⟨169, true, (141521/1000000)⟩, ⟨167, true, (23257/200000)⟩, ⟨456, true, (161631/1000000)⟩, ⟨46, true, (135403/1000000)⟩, ⟨479, true, (96547/1000000)⟩, ⟨279, true, (30819/200000)⟩, ⟨248, true, (64119/500000)⟩, ⟨48, true, (44427/250000)⟩, ⟨179, true, (49573/500000)⟩, ⟨67, true, (55041/500000)⟩, ⟨15, true, (61253/500000)⟩, ⟨18, true, (117531/1000000)⟩, ⟨14, true, (3991/25000)⟩, ⟨157, true, (94407/1000000)⟩, ⟨357, true, (6941/50000)⟩, ⟨148, true, (187141/1000000)⟩, ⟨356, true, (147837/1000000)⟩, ⟨13, true, (112283/1000000)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨145, false, (105740784233/200000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨138, false, (15251023603/25000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨135, false, (165827/200000)⟩, ⟨349, false, (2746803223/3906250000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨247, false, (213145969177/400000000000)⟩, ⟨245, false, (8078507639/12500000000)⟩, ⟨89, false, (404987921011/500000000000)⟩, ⟨58, false, (165141660683/200000000000)⟩, ⟨45, false, (32399852937/50000000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨34, false, (34166417119/50000000000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨25, false, (16296085293/25000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (174904648941/1000000000000)⟩, ⟨134, true, (94259215767/200000000000)⟩, ⟨345, true, (34173/200000)⟩, ⟨289, true, (347/500)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (21673847019/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (15833582881/50000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (6034246647/20000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 31, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 54, 55, 56, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 82, 83, 84, 85, 89, 90, 91, 92, 95, 97, 98, 99, 100, 101, 102, 103, 104, 108, 109, 110, 111, 112, 114, 115, 116, 118, 119, 120, 122, 123, 126, 127, 128, 129, 130, 132, 133, 134] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [93, 17, 19, 63, 26, 55, 36], ⟨79, true, (54661/500000)⟩⟩, ⟨.polynomial 41, [8, 89, 77], ⟨25, true, (372991/1000000)⟩⟩, ⟨.polynomial 42, [90, 20, 59], ⟨56, true, (148041/500000)⟩⟩, ⟨.polynomial 43, [86, 80, 28], ⟨235, true, (333837/1000000)⟩⟩, ⟨.polynomial 44, [83, 81, 15], ⟨245, true, (347631/1000000)⟩⟩, ⟨.polynomial 45, [84, 80, 7], ⟨247, true, (7353/25000)⟩⟩, ⟨.polynomial 46, [82, 20, 61], ⟨259, true, (68019/200000)⟩⟩, ⟨.polynomial 47, [77, 70, 20], ⟨349, true, (364451/1000000)⟩⟩]
def state5 : List Endpoint := [⟨349, true, (364451/1000000)⟩, ⟨259, true, (68019/200000)⟩, ⟨247, true, (7353/25000)⟩, ⟨245, true, (347631/1000000)⟩, ⟨235, true, (333837/1000000)⟩, ⟨56, true, (148041/500000)⟩, ⟨25, true, (372991/1000000)⟩, ⟨79, true, (54661/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [31, 71, 63], ⟨359, true, (16241/50000)⟩⟩, ⟨.polynomial 49, [76, 75, 19], ⟨137, true, (60457/200000)⟩⟩, ⟨.polynomial 50, [77, 75, 11], ⟨138, true, (307297/1000000)⟩⟩, ⟨.polynomial 51, [78, 75, 20], ⟨139, true, (327521/1000000)⟩⟩, ⟨.polynomial 52, [17, 75, 65], ⟨389, true, (75381/200000)⟩⟩, ⟨.polynomial 53, [75, 72, 35], ⟨145, true, (280407/1000000)⟩⟩, ⟨.polynomial 54, [73, 27, 31], ⟨149, true, (288693/1000000)⟩⟩, ⟨.polynomial 55, [17, 28, 69], ⟨469, true, (297667/1000000)⟩⟩]
def state6 : List Endpoint := [⟨469, true, (297667/1000000)⟩, ⟨149, true, (288693/1000000)⟩, ⟨145, true, (280407/1000000)⟩, ⟨389, true, (75381/200000)⟩, ⟨139, true, (327521/1000000)⟩, ⟨138, true, (307297/1000000)⟩, ⟨137, true, (60457/200000)⟩, ⟨359, true, (16241/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [38, 73, 26], ⟨156, true, (75923/250000)⟩⟩, ⟨.polynomial 57, [20, 34, 70], ⟨189, true, (326241/1000000)⟩⟩, ⟨.polynomial 58, [22, 72, 71], ⟨689, true, (314717/1000000)⟩⟩, ⟨.polynomial 59, [0, 46], ⟨168, true, (66679/500000)⟩⟩, ⟨.polynomial 60, [102, 61], ⟨234, true, (133673/1000000)⟩⟩, ⟨.polynomial 61, [40], ⟨13, true, (61253/500000)⟩⟩, ⟨.polynomial 62, [8], ⟨134, false, (719593/1000000)⟩⟩, ⟨.polynomial 63, [91], ⟨345, false, (153/500)⟩⟩]
def state7 : List Endpoint := [⟨345, false, (153/500)⟩, ⟨134, false, (719593/1000000)⟩, ⟨13, true, (61253/500000)⟩, ⟨234, true, (133673/1000000)⟩, ⟨168, true, (66679/500000)⟩, ⟨689, true, (314717/1000000)⟩, ⟨189, true, (326241/1000000)⟩, ⟨156, true, (75923/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [76, 103, 36, 118, 114, 105, 93], ⟨368, true, (1511/12500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [76, 101, 113, 32, 118, 21], ⟨357, true, (146643/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,5, false⟩, [77, 102, 114, 33, 115, 21], ⟨457, true, (94777/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [78, 103, 115, 34, 43, 42, 88], ⟨478, true, (3441/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [78, 102, 112, 122, 117, 23, 89], ⟨456, true, (175623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 103, 113, 123, 50, 109, 53], ⟨146, true, (58239/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 104, 114, 124, 38, 24, 2], ⟨467, true, (144251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [78, 5, 119, 122, 50, 99], ⟨157, true, (99509/1000000)⟩⟩]
def state8 : List Endpoint := [⟨157, true, (99509/1000000)⟩, ⟨467, true, (144251/1000000)⟩, ⟨146, true, (58239/250000)⟩, ⟨456, true, (175623/1000000)⟩, ⟨478, true, (3441/31250)⟩, ⟨457, true, (94777/1000000)⟩, ⟨357, true, (146643/1000000)⟩, ⟨368, true, (1511/12500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [78, 7, 116, 124, 118, 22, 35], ⟨167, true, (4377/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [79, 8, 117, 125, 118, 21, 15], ⟨169, true, (90463/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [79, 7, 122, 42, 119, 19, 92], ⟨179, true, (24217/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,1, false⟩, [78, 88, 34, 35, 13, 69, 68], ⟨137, false, (105493/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [78, 7, 113, 115, 131, 57, 55], ⟨16, true, (21367/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [79, 8, 114, 116, 115, 30], ⟨269, true, (74403/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [78, 22, 0, 117, 53, 111], ⟨268, true, (19717/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [79, 23, 1, 118, 120, 108, 26], ⟨368, true, (62063/500000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (62063/500000)⟩, ⟨268, true, (19717/200000)⟩, ⟨269, true, (74403/500000)⟩, ⟨16, true, (21367/200000)⟩, ⟨137, false, (105493/200000)⟩, ⟨179, true, (24217/200000)⟩, ⟨169, true, (90463/500000)⟩, ⟨167, true, (4377/31250)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨368, true, (62063/500000)⟩, ⟨268, true, (19717/200000)⟩, ⟨269, true, (74403/500000)⟩, ⟨16, true, (21367/200000)⟩, ⟨137, false, (105493/200000)⟩, ⟨179, true, (24217/200000)⟩, ⟨169, true, (90463/500000)⟩, ⟨167, true, (4377/31250)⟩, ⟨157, true, (99509/1000000)⟩, ⟨467, true, (144251/1000000)⟩, ⟨146, true, (58239/250000)⟩, ⟨478, true, (3441/31250)⟩, ⟨357, true, (146643/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (719593/1000000)⟩, ⟨13, true, (61253/500000)⟩, ⟨234, true, (133673/1000000)⟩, ⟨168, true, (66679/500000)⟩, ⟨689, true, (314717/1000000)⟩, ⟨156, true, (75923/250000)⟩, ⟨145, true, (280407/1000000)⟩, ⟨389, true, (75381/200000)⟩, ⟨138, true, (307297/1000000)⟩, ⟨137, true, (60457/200000)⟩, ⟨359, true, (16241/50000)⟩, ⟨349, true, (364451/1000000)⟩, ⟨247, true, (7353/25000)⟩, ⟨245, true, (347631/1000000)⟩, ⟨56, true, (148041/500000)⟩, ⟨25, true, (372991/1000000)⟩, ⟨178, true, (26819/200000)⟩, ⟨278, true, (317819/1000000)⟩, ⟨47, true, (24747/200000)⟩, ⟨46, true, (135403/1000000)⟩, ⟨479, true, (96547/1000000)⟩, ⟨279, true, (30819/200000)⟩, ⟨48, true, (44427/250000)⟩, ⟨15, true, (61253/500000)⟩, ⟨18, true, (117531/1000000)⟩, ⟨14, true, (3991/25000)⟩, ⟨148, true, (187141/1000000)⟩, ⟨356, true, (147837/1000000)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨145, false, (105740784233/200000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨138, false, (15251023603/25000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨135, false, (165827/200000)⟩, ⟨349, false, (2746803223/3906250000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨247, false, (213145969177/400000000000)⟩, ⟨58, false, (165141660683/200000000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨34, false, (34166417119/50000000000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨25, false, (16296085293/25000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (94259215767/200000000000)⟩, ⟨345, true, (34173/200000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (21673847019/50000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 20, 21, 23, 26, 27, 29, 30, 31, 32, 34, 35, 37, 38, 43, 46, 48, 52, 53, 54, 56, 59, 60, 61, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 133, 135, 136] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [55, 34, 35, 26, 89, 79, 21], ⟨378, true, (191441/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [54, 19, 3, 2, 28, 74, 73], ⟨456, true, (93461/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [55, 67, 37, 33, 29, 75, 74], ⟨457, true, (60377/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [54, 22, 80, 44, 101, 32, 100], ⟨26, true, (24881/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [55, 23, 81, 45, 100, 19], ⟨36, true, (19937/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [56, 13, 28, 17, 103, 34, 102], ⟨27, true, (97539/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 13, 82, 83, 85, 46, 17], ⟨468, true, (22523/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [55, 13, 82, 84, 87, 32], ⟨346, true, (126983/1000000)⟩⟩]
def state10 : List Endpoint := [⟨346, true, (126983/1000000)⟩, ⟨468, true, (22523/200000)⟩, ⟨27, true, (97539/500000)⟩, ⟨36, true, (19937/200000)⟩, ⟨26, true, (24881/200000)⟩, ⟨457, true, (60377/500000)⟩, ⟨456, true, (93461/500000)⟩, ⟨378, true, (191441/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [56, 14, 83, 85, 86, 32], ⟨356, true, (154799/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,9, true⟩, [57, 15, 84, 86, 61, 53], ⟨469, false, (558887/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [58, 16, 85, 87, 61, 80], ⟨156, false, (70381/125000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 3,1, false⟩, [57, 76, 85, 10, 60, 59], ⟨137, false, (20593/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [57, 20, 83, 9, 45, 40, 15], ⟨67, true, (291/2000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [58, 21, 84, 10, 49, 107, 51], ⟨78, true, (11527/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [58, 19, 48, 85, 93, 36, 35], ⟨378, true, (196121/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [59, 20, 49, 86, 8, 32, 33], ⟨678, true, (158157/1000000)⟩⟩]
def state11 : List Endpoint := [⟨678, true, (158157/1000000)⟩, ⟨378, true, (196121/1000000)⟩, ⟨78, true, (11527/62500)⟩, ⟨67, true, (291/2000)⟩, ⟨137, false, (20593/40000)⟩, ⟨156, false, (70381/125000)⟩, ⟨469, false, (558887/1000000)⟩, ⟨356, true, (154799/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [6, 82, 50, 25, 55, 19, 109], ⟨17, true, (106479/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [6, 24, 86, 25, 98, 97, 9], ⟨347, true, (19477/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [60, 83, 23, 48, 38, 91, 90], ⟨457, true, (30641/250000)⟩⟩, ⟨.polynomial 64, [101, 81], ⟨89, true, (202237/500000)⟩⟩, ⟨.polynomial 0, [14, 115, 104], ⟨25, true, (190539/500000)⟩⟩, ⟨.polynomial 65, [17, 113, 22], ⟨28, true, (31599/100000)⟩⟩, ⟨.polynomial 66, [17, 55, 14], ⟨34, true, (362071/1000000)⟩⟩, ⟨.polynomial 67, [18, 10, 99], ⟨37, true, (67637/200000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (67637/200000)⟩, ⟨34, true, (362071/1000000)⟩, ⟨28, true, (31599/100000)⟩, ⟨25, true, (190539/500000)⟩, ⟨89, true, (202237/500000)⟩, ⟨457, true, (30641/250000)⟩, ⟨347, true, (19477/100000)⟩, ⟨17, true, (106479/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 68, [19, 116, 24], ⟨38, true, (316811/1000000)⟩⟩, ⟨.polynomial 69, [57, 120, 6], ⟨45, true, (339299/1000000)⟩⟩, ⟨.polynomial 70, [121, 13, 95], ⟨56, true, (663/2000)⟩⟩, ⟨.polynomial 71, [118, 112, 18], ⟨235, true, (340799/1000000)⟩⟩, ⟨.polynomial 72, [119, 30, 103], ⟨239, true, (167403/500000)⟩⟩, ⟨.polynomial 1, [116, 114, 27], ⟨245, true, (186461/500000)⟩⟩, ⟨.polynomial 73, [117, 113, 39], ⟨247, true, (330251/1000000)⟩⟩, ⟨.polynomial 74, [13, 105, 65], ⟨349, true, (384317/1000000)⟩⟩]
def state13 : List Endpoint := [⟨349, true, (384317/1000000)⟩, ⟨247, true, (330251/1000000)⟩, ⟨245, true, (186461/500000)⟩, ⟨239, true, (167403/500000)⟩, ⟨235, true, (340799/1000000)⟩, ⟨56, true, (663/2000)⟩, ⟨45, true, (339299/1000000)⟩, ⟨38, true, (316811/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨349, true, (384317/1000000)⟩, ⟨247, true, (330251/1000000)⟩, ⟨245, true, (186461/500000)⟩, ⟨239, true, (167403/500000)⟩, ⟨235, true, (340799/1000000)⟩, ⟨56, true, (663/2000)⟩, ⟨45, true, (339299/1000000)⟩, ⟨38, true, (316811/1000000)⟩, ⟨37, true, (67637/200000)⟩, ⟨34, true, (362071/1000000)⟩, ⟨28, true, (31599/100000)⟩, ⟨25, true, (190539/500000)⟩, ⟨89, true, (202237/500000)⟩, ⟨457, true, (30641/250000)⟩, ⟨17, true, (106479/1000000)⟩, ⟨678, true, (158157/1000000)⟩, ⟨378, true, (196121/1000000)⟩, ⟨78, true, (11527/62500)⟩, ⟨67, true, (291/2000)⟩, ⟨137, false, (20593/40000)⟩, ⟨156, false, (70381/125000)⟩, ⟨469, false, (558887/1000000)⟩, ⟨356, true, (154799/1000000)⟩, ⟨27, true, (97539/500000)⟩, ⟨26, true, (24881/200000)⟩, ⟨368, true, (62063/500000)⟩, ⟨179, true, (24217/200000)⟩, ⟨169, true, (90463/500000)⟩, ⟨167, true, (4377/31250)⟩, ⟨157, true, (99509/1000000)⟩, ⟨467, true, (144251/1000000)⟩, ⟨146, true, (58239/250000)⟩, ⟨357, true, (146643/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (719593/1000000)⟩, ⟨13, true, (61253/500000)⟩, ⟨234, true, (133673/1000000)⟩, ⟨168, true, (66679/500000)⟩, ⟨479, true, (96547/1000000)⟩, ⟨15, true, (61253/500000)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨145, false, (105740784233/200000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨135, false, (165827/200000)⟩, ⟨349, false, (2746803223/3906250000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨247, false, (213145969177/400000000000)⟩, ⟨58, false, (165141660683/200000000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨34, false, (34166417119/50000000000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨25, false, (16296085293/25000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (94259215767/200000000000)⟩, ⟨345, true, (34173/200000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 32, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 66, 69, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [32, 71, 64], ⟨359, true, (332643/1000000)⟩⟩, ⟨.polynomial 76, [75, 74, 29], ⟨137, true, (20379/62500)⟩⟩, ⟨.polynomial 77, [76, 27, 39], ⟨138, true, (87621/250000)⟩⟩, ⟨.polynomial 78, [77, 75, 30], ⟨139, true, (183463/500000)⟩⟩, ⟨.polynomial 79, [20, 75, 66], ⟨389, true, (382121/1000000)⟩⟩, ⟨.polynomial 80, [18, 73, 34], ⟨145, true, (315073/1000000)⟩⟩, ⟨.polynomial 81, [74, 44, 32], ⟨149, true, (38829/125000)⟩⟩, ⟨.polynomial 82, [22, 70, 69], ⟨689, true, (344157/1000000)⟩⟩]
def state14 : List Endpoint := [⟨689, true, (344157/1000000)⟩, ⟨149, true, (38829/125000)⟩, ⟨145, true, (315073/1000000)⟩, ⟨389, true, (382121/1000000)⟩, ⟨139, true, (183463/500000)⟩, ⟨138, true, (87621/250000)⟩, ⟨137, true, (20379/62500)⟩, ⟨359, true, (332643/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 83, [101, 20, 18, 98, 66], ⟨18, true, (143231/1000000)⟩⟩, ⟨.polynomial 6, [101, 85, 16, 87, 66], ⟨358, true, (17367/100000)⟩⟩, ⟨.polynomial 84, [102, 84, 45, 32, 58], ⟨36, true, (50357/500000)⟩⟩, ⟨.polynomial 8, [86, 83, 10, 85, 57], ⟨356, true, (155987/1000000)⟩⟩, ⟨.polynomial 85, [21, 82, 18, 88, 45], ⟨48, true, (213161/1000000)⟩⟩, ⟨.polynomial 9, [49, 83, 15, 89, 46], ⟨248, true, (30793/200000)⟩⟩, ⟨.polynomial 11, [91, 84, 90, 8, 47], ⟨148, true, (119497/500000)⟩⟩, ⟨.polynomial 86, [91, 84, 15, 85, 48], ⟨489, true, (72533/500000)⟩⟩]
def state15 : List Endpoint := [⟨489, true, (72533/500000)⟩, ⟨148, true, (119497/500000)⟩, ⟨248, true, (30793/200000)⟩, ⟨48, true, (213161/1000000)⟩, ⟨356, true, (155987/1000000)⟩, ⟨36, true, (50357/500000)⟩, ⟨358, true, (17367/100000)⟩, ⟨18, true, (143231/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 12, [108, 97, 107, 20, 76], ⟨357, true, (147637/1000000)⟩⟩, ⟨.polynomial 13, [56, 0, 108, 92, 73], ⟨157, true, (12457/125000)⟩⟩, ⟨.polynomial 87, [8, 87, 17, 88, 51], ⟨589, true, (153879/1000000)⟩⟩, ⟨.polynomial 14, [112, 12, 109, 104, 70], ⟨14, true, (41421/250000)⟩⟩, ⟨.polynomial 16, [55, 87, 110, 95, 66], ⟨15, true, (124059/1000000)⟩⟩, ⟨.polynomial 88, [19, 6, 18, 89, 55], ⟨178, true, (15359/100000)⟩⟩, ⟨.polynomial 89, [30, 84, 39, 93, 67], ⟨79, true, (1353/10000)⟩⟩, ⟨.polynomial 19, [21, 85, 94, 1, 68], ⟨179, true, (124177/1000000)⟩⟩]
def state16 : List Endpoint := [⟨179, true, (124177/1000000)⟩, ⟨79, true, (1353/10000)⟩, ⟨178, true, (15359/100000)⟩, ⟨15, true, (124059/1000000)⟩, ⟨14, true, (41421/250000)⟩, ⟨589, true, (153879/1000000)⟩, ⟨157, true, (12457/125000)⟩, ⟨357, true, (147637/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [27, 86, 103, 95, 68], ⟨279, true, (162933/1000000)⟩⟩, ⟨.polynomial 24, [108, 87, 0, 9, 75], ⟨479, true, (103347/1000000)⟩⟩, ⟨.polynomial 25, [104, 115, 96, 15, 102, 31, 73], ⟨46, true, (75211/500000)⟩⟩, ⟨.polynomial 90, [97, 115, 17, 111, 103, 109, 60], ⟨268, true, (109311/1000000)⟩⟩, ⟨.polynomial 91, [90, 116, 23, 108, 99, 0, 73], ⟨269, true, (151303/1000000)⟩⟩, ⟨.polynomial 92, [15, 101, 13, 117, 112, 54, 79], ⟨346, true, (133557/1000000)⟩⟩, ⟨.polynomial 33, [92, 107, 25, 98, 101, 15, 72], ⟨378, true, (44493/200000)⟩⟩, ⟨.polynomial 34, [93, 25, 12, 99, 95, 16, 73], ⟨578, true, (14417/100000)⟩⟩]
def state17 : List Endpoint := [⟨578, true, (14417/100000)⟩, ⟨378, true, (44493/200000)⟩, ⟨346, true, (133557/1000000)⟩, ⟨269, true, (151303/1000000)⟩, ⟨268, true, (109311/1000000)⟩, ⟨46, true, (75211/500000)⟩, ⟨479, true, (103347/1000000)⟩, ⟨279, true, (162933/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 35, [94, 63, 24, 100, 95, 17, 74], ⟨678, true, (166197/1000000)⟩⟩, ⟨.polynomial 36, [103, 31, 23, 101, 109, 15, 66], ⟨178, true, (182167/1000000)⟩⟩, ⟨.polynomial 39, [126, 0, 13, 3, 69, 2, 82], ⟨78, true, (25883/125000)⟩⟩, ⟨.polynomial 93, [112, 97, 103, 30, 33, 19, 75], ⟨347, true, (21487/100000)⟩⟩, ⟨.polynomial 94, [60, 9, 120], ⟨24, true, (367827/1000000)⟩⟩, ⟨.polynomial 95, [26, 55, 110], ⟨37, true, (169607/500000)⟩⟩, ⟨.polynomial 96, [27, 127, 63], ⟨38, true, (3973/12500)⟩⟩, ⟨.polynomial 97, [4, 16, 101], ⟨89, true, (108841/250000)⟩⟩]
def state18 : List Endpoint := [⟨89, true, (108841/250000)⟩, ⟨38, true, (3973/12500)⟩, ⟨37, true, (169607/500000)⟩, ⟨24, true, (367827/1000000)⟩, ⟨347, true, (21487/100000)⟩, ⟨78, true, (25883/125000)⟩, ⟨178, true, (182167/1000000)⟩, ⟨678, true, (166197/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨89, true, (108841/250000)⟩, ⟨38, true, (3973/12500)⟩, ⟨37, true, (169607/500000)⟩, ⟨24, true, (367827/1000000)⟩, ⟨347, true, (21487/100000)⟩, ⟨78, true, (25883/125000)⟩, ⟨178, true, (182167/1000000)⟩, ⟨678, true, (166197/1000000)⟩, ⟨578, true, (14417/100000)⟩, ⟨378, true, (44493/200000)⟩, ⟨346, true, (133557/1000000)⟩, ⟨269, true, (151303/1000000)⟩, ⟨268, true, (109311/1000000)⟩, ⟨46, true, (75211/500000)⟩, ⟨479, true, (103347/1000000)⟩, ⟨279, true, (162933/1000000)⟩, ⟨179, true, (124177/1000000)⟩, ⟨79, true, (1353/10000)⟩, ⟨15, true, (124059/1000000)⟩, ⟨14, true, (41421/250000)⟩, ⟨157, true, (12457/125000)⟩, ⟨357, true, (147637/1000000)⟩, ⟨489, true, (72533/500000)⟩, ⟨148, true, (119497/500000)⟩, ⟨248, true, (30793/200000)⟩, ⟨48, true, (213161/1000000)⟩, ⟨356, true, (155987/1000000)⟩, ⟨36, true, (50357/500000)⟩, ⟨18, true, (143231/1000000)⟩, ⟨139, true, (183463/500000)⟩, ⟨137, true, (20379/62500)⟩, ⟨247, true, (330251/1000000)⟩, ⟨245, true, (186461/500000)⟩, ⟨56, true, (663/2000)⟩, ⟨25, true, (190539/500000)⟩, ⟨457, true, (30641/250000)⟩, ⟨17, true, (106479/1000000)⟩, ⟨137, false, (20593/40000)⟩, ⟨156, false, (70381/125000)⟩, ⟨469, false, (558887/1000000)⟩, ⟨27, true, (97539/500000)⟩, ⟨26, true, (24881/200000)⟩, ⟨167, true, (4377/31250)⟩, ⟨467, true, (144251/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨145, false, (105740784233/200000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨135, false, (165827/200000)⟩, ⟨349, false, (2746803223/3906250000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨247, false, (213145969177/400000000000)⟩, ⟨58, false, (165141660683/200000000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨25, false, (16296085293/25000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (94259215767/200000000000)⟩, ⟨345, true, (34173/200000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 36, 38, 41, 42, 45, 51, 53, 54, 59, 60, 61, 63, 64, 68, 70, 73, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [92, 86, 26], ⟨235, true, (341987/1000000)⟩⟩, ⟨.polynomial 98, [93, 12, 77], ⟨239, true, (337303/1000000)⟩⟩, ⟨.polynomial 99, [86, 14, 9], ⟨278, true, (92127/250000)⟩⟩, ⟨.polynomial 47, [7, 78, 17], ⟨349, true, (411217/1000000)⟩⟩, ⟨.polynomial 48, [25, 79, 72], ⟨359, true, (333637/1000000)⟩⟩, ⟨.polynomial 52, [14, 80, 71], ⟨389, true, (81693/200000)⟩⟩, ⟨.polynomial 53, [41, 78, 26], ⟨145, true, (15761/50000)⟩⟩, ⟨.polynomial 55, [50, 21, 74], ⟨469, true, (170299/500000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (170299/500000)⟩, ⟨145, true, (15761/50000)⟩, ⟨389, true, (81693/200000)⟩, ⟨359, true, (333637/1000000)⟩, ⟨349, true, (411217/1000000)⟩, ⟨278, true, (92127/250000)⟩, ⟨239, true, (337303/1000000)⟩, ⟨235, true, (341987/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 56, [28, 78, 50], ⟨156, true, (4159/12500)⟩⟩, ⟨.polynomial 57, [15, 25, 75], ⟨189, true, (24959/62500)⟩⟩, ⟨.polynomial 58, [17, 77, 76], ⟨689, true, (352197/1000000)⟩⟩, ⟨.polynomial 100, [42, 76], ⟨47, true, (64981/500000)⟩⟩, ⟨.polynomial 59, [1, 57], ⟨168, true, (3731/25000)⟩⟩, ⟨.polynomial 61, [31], ⟨13, true, (124059/1000000)⟩⟩, ⟨.polynomial 62, [7], ⟨134, false, (34239/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [80, 103, 28, 56, 16, 105, 95], ⟨368, true, (63351/500000)⟩⟩]
def state20 : List Endpoint := [⟨368, true, (63351/500000)⟩, ⟨134, false, (34239/50000)⟩, ⟨13, true, (124059/1000000)⟩, ⟨168, true, (3731/25000)⟩, ⟨47, true, (64981/500000)⟩, ⟨689, true, (352197/1000000)⟩, ⟨189, true, (24959/62500)⟩, ⟨156, true, (4159/12500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [80, 101, 111, 56, 112, 15], ⟨357, true, (73903/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [81, 102, 112, 57, 42, 41, 91], ⟨478, true, (118841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [81, 30, 111, 59, 37, 107, 41], ⟨146, true, (50029/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [82, 31, 112, 60, 7, 50, 1], ⟨467, true, (78809/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [81, 3, 115, 22, 38, 99], ⟨157, true, (99957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [81, 5, 114, 48, 57, 51, 27], ⟨167, true, (81581/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [82, 6, 115, 49, 116, 51, 12], ⟨169, true, (206851/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [82, 31, 28, 118, 117, 94, 13], ⟨179, true, (127503/1000000)⟩⟩]
def state21 : List Endpoint := [⟨179, true, (127503/1000000)⟩, ⟨169, true, (206851/1000000)⟩, ⟨167, true, (81581/500000)⟩, ⟨157, true, (99957/1000000)⟩, ⟨467, true, (78809/500000)⟩, ⟨146, true, (50029/200000)⟩, ⟨478, true, (118841/1000000)⟩, ⟨357, true, (73903/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [82, 4, 108, 112, 121, 43, 60], ⟨16, true, (108037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [82, 17, 36, 113, 115, 105, 19], ⟨368, true, (127587/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [81, 15, 37, 38, 58, 100, 99], ⟨456, true, (52137/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [82, 93, 42, 24, 59, 101, 100], ⟨457, true, (123511/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [13, 9, 106, 38, 126, 31, 125], ⟨26, true, (32581/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [14, 10, 107, 39, 78, 51, 74], ⟨689, false, (244457/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [83, 21, 108, 56, 126, 16], ⟨36, true, (50591/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [84, 10, 61, 14, 129, 65, 128], ⟨27, true, (12893/62500)⟩⟩]
def state22 : List Endpoint := [⟨27, true, (12893/62500)⟩, ⟨36, true, (50591/500000)⟩, ⟨689, false, (244457/500000)⟩, ⟨26, true, (32581/250000)⟩, ⟨457, true, (123511/1000000)⟩, ⟨456, true, (52137/250000)⟩, ⟨368, true, (127587/1000000)⟩, ⟨16, true, (108037/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨27, true, (12893/62500)⟩, ⟨36, true, (50591/500000)⟩, ⟨689, false, (244457/500000)⟩, ⟨26, true, (32581/250000)⟩, ⟨457, true, (123511/1000000)⟩, ⟨456, true, (52137/250000)⟩, ⟨368, true, (127587/1000000)⟩, ⟨16, true, (108037/1000000)⟩, ⟨179, true, (127503/1000000)⟩, ⟨169, true, (206851/1000000)⟩, ⟨167, true, (81581/500000)⟩, ⟨157, true, (99957/1000000)⟩, ⟨467, true, (78809/500000)⟩, ⟨146, true, (50029/200000)⟩, ⟨357, true, (73903/500000)⟩, ⟨134, false, (34239/50000)⟩, ⟨13, true, (124059/1000000)⟩, ⟨168, true, (3731/25000)⟩, ⟨47, true, (64981/500000)⟩, ⟨689, true, (352197/1000000)⟩, ⟨145, true, (15761/50000)⟩, ⟨389, true, (81693/200000)⟩, ⟨359, true, (333637/1000000)⟩, ⟨349, true, (411217/1000000)⟩, ⟨239, true, (337303/1000000)⟩, ⟨89, true, (108841/250000)⟩, ⟨178, true, (182167/1000000)⟩, ⟨268, true, (109311/1000000)⟩, ⟨46, true, (75211/500000)⟩, ⟨479, true, (103347/1000000)⟩, ⟨79, true, (1353/10000)⟩, ⟨15, true, (124059/1000000)⟩, ⟨14, true, (41421/250000)⟩, ⟨148, true, (119497/500000)⟩, ⟨248, true, (30793/200000)⟩, ⟨48, true, (213161/1000000)⟩, ⟨18, true, (143231/1000000)⟩, ⟨137, true, (20379/62500)⟩, ⟨56, true, (663/2000)⟩, ⟨137, false, (20593/40000)⟩, ⟨156, false, (70381/125000)⟩, ⟨469, false, (558887/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨145, false, (105740784233/200000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨135, false, (165827/200000)⟩, ⟨349, false, (2746803223/3906250000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨247, false, (213145969177/400000000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨25, false, (16296085293/25000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (94259215767/200000000000)⟩, ⟨345, true, (34173/200000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 25, 26, 27, 28, 30, 32, 38, 44, 45, 46, 49, 50, 51, 55, 56, 57, 60, 62, 65, 69, 70, 71, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [51, 11, 37, 14, 77, 71, 33], ⟨478, true, (4761/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [40, 11, 75, 76, 78, 34, 0], ⟨468, true, (62037/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [51, 11, 75, 77, 80, 25], ⟨346, true, (16761/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [52, 12, 76, 78, 79, 25], ⟨356, true, (78069/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [50, 15, 73, 8, 32, 42, 11], ⟨67, true, (155357/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [50, 13, 34, 74, 40, 41, 30], ⟨78, true, (222247/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [51, 14, 35, 75, 4, 23, 25], ⟨678, true, (7049/40000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [48, 71, 36, 19, 39, 14, 98], ⟨17, true, (863/8000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (863/8000)⟩, ⟨678, true, (7049/40000)⟩, ⟨78, true, (222247/1000000)⟩, ⟨67, true, (155357/1000000)⟩, ⟨356, true, (78069/500000)⟩, ⟨346, true, (16761/125000)⟩, ⟨468, true, (62037/500000)⟩, ⟨478, true, (4761/40000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [48, 18, 75, 19, 79, 41, 6], ⟨478, true, (12263/100000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [52, 72, 17, 35, 29, 80, 79], ⟨457, true, (16007/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [12, 73, 74, 3, 27, 53], ⟨178, false, (336853/1000000)⟩⟩, ⟨.polynomial 65, [14, 101, 38], ⟨28, true, (66527/200000)⟩⟩, ⟨.polynomial 66, [13, 40, 9], ⟨34, true, (96423/250000)⟩⟩, ⟨.polynomial 67, [14, 8, 87], ⟨37, true, (349539/1000000)⟩⟩, ⟨.polynomial 69, [32, 106, 4], ⟨45, true, (175509/500000)⟩⟩, ⟨.polynomial 70, [107, 10, 82], ⟨56, true, (341357/1000000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (341357/1000000)⟩, ⟨45, true, (175509/500000)⟩, ⟨37, true, (349539/1000000)⟩, ⟨34, true, (96423/250000)⟩, ⟨28, true, (66527/200000)⟩, ⟨178, false, (336853/1000000)⟩, ⟨457, true, (16007/125000)⟩, ⟨478, true, (12263/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 101, [10, 46, 79], ⟨89, true, (450547/1000000)⟩⟩, ⟨.polynomial 71, [106, 100, 13], ⟨235, true, (171069/500000)⟩⟩, ⟨.polynomial 1, [103, 101, 23], ⟨245, true, (98637/250000)⟩⟩, ⟨.polynomial 73, [104, 100, 31], ⟨247, true, (171809/500000)⟩⟩, ⟨.polynomial 102, [101, 47, 13], ⟨278, true, (47317/125000)⟩⟩, ⟨.polynomial 103, [18, 96, 34], ⟨134, true, (477233/1000000)⟩⟩, ⟨.polynomial 75, [36, 94, 87], ⟨359, true, (166903/500000)⟩⟩, ⟨.polynomial 76, [98, 97, 33], ⟨137, true, (174581/500000)⟩⟩]
def state25 : List Endpoint := [⟨137, true, (174581/500000)⟩, ⟨359, true, (166903/500000)⟩, ⟨134, true, (477233/1000000)⟩, ⟨278, true, (47317/125000)⟩, ⟨247, true, (171809/500000)⟩, ⟨245, true, (98637/250000)⟩, ⟨235, true, (171069/500000)⟩, ⟨89, true, (450547/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 77, [99, 30, 41], ⟨138, true, (369827/1000000)⟩⟩, ⟨.polynomial 80, [15, 94, 36], ⟨145, true, (321013/1000000)⟩⟩, ⟨.polynomial 81, [95, 55, 34], ⟨149, true, (6477/20000)⟩⟩, ⟨.polynomial 82, [20, 91, 90], ⟨689, true, (14489/40000)⟩⟩, ⟨.polynomial 83, [122, 11, 16, 119, 87], ⟨18, true, (155699/1000000)⟩⟩, ⟨.polynomial 104, [116, 113, 53, 63, 82], ⟨234, true, (2133/15625)⟩⟩, ⟨.polynomial 84, [123, 105, 46, 26, 81], ⟨36, true, (25301/250000)⟩⟩, ⟨.polynomial 105, [110, 6, 108, 107, 46], ⟨358, true, (18653/100000)⟩⟩]
def state26 : List Endpoint := [⟨358, true, (18653/100000)⟩, ⟨36, true, (25301/250000)⟩, ⟨234, true, (2133/15625)⟩, ⟨18, true, (155699/1000000)⟩, ⟨689, true, (14489/40000)⟩, ⟨149, true, (6477/20000)⟩, ⟨145, true, (321013/1000000)⟩, ⟨138, true, (369827/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨358, true, (18653/100000)⟩, ⟨36, true, (25301/250000)⟩, ⟨234, true, (2133/15625)⟩, ⟨18, true, (155699/1000000)⟩, ⟨689, true, (14489/40000)⟩, ⟨149, true, (6477/20000)⟩, ⟨145, true, (321013/1000000)⟩, ⟨137, true, (174581/500000)⟩, ⟨359, true, (166903/500000)⟩, ⟨134, true, (477233/1000000)⟩, ⟨278, true, (47317/125000)⟩, ⟨247, true, (171809/500000)⟩, ⟨245, true, (98637/250000)⟩, ⟨235, true, (171069/500000)⟩, ⟨56, true, (341357/1000000)⟩, ⟨45, true, (175509/500000)⟩, ⟨37, true, (349539/1000000)⟩, ⟨34, true, (96423/250000)⟩, ⟨178, false, (336853/1000000)⟩, ⟨457, true, (16007/125000)⟩, ⟨478, true, (12263/100000)⟩, ⟨17, true, (863/8000)⟩, ⟨78, true, (222247/1000000)⟩, ⟨67, true, (155357/1000000)⟩, ⟨27, true, (12893/62500)⟩, ⟨689, false, (244457/500000)⟩, ⟨26, true, (32581/250000)⟩, ⟨368, true, (127587/1000000)⟩, ⟨167, true, (81581/500000)⟩, ⟨467, true, (78809/500000)⟩, ⟨146, true, (50029/200000)⟩, ⟨13, true, (124059/1000000)⟩, ⟨389, true, (81693/200000)⟩, ⟨349, true, (411217/1000000)⟩, ⟨178, true, (182167/1000000)⟩, ⟨15, true, (124059/1000000)⟩, ⟨137, false, (20593/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨349, false, (2746803223/3906250000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨247, false, (213145969177/400000000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨25, false, (16296085293/25000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (34173/200000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 32, 34, 35, 38, 42, 44, 45, 48, 53, 55, 58, 63, 71, 74, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 8, [69, 66, 8, 68, 43], ⟨356, true, (39041/250000)⟩⟩, ⟨.polynomial 85, [18, 65, 16, 71, 38], ⟨48, true, (111951/500000)⟩⟩, ⟨.polynomial 9, [4, 66, 14, 72, 39], ⟨248, true, (807/5000)⟩⟩, ⟨.polynomial 11, [12, 67, 73, 9, 40], ⟨148, true, (60651/250000)⟩⟩, ⟨.polynomial 86, [74, 67, 37, 68, 41], ⟨489, true, (76621/500000)⟩⟩, ⟨.polynomial 12, [90, 79, 89, 18, 59], ⟨357, true, (36957/250000)⟩⟩, ⟨.polynomial 13, [41, 0, 90, 75, 57], ⟨157, true, (99961/1000000)⟩⟩, ⟨.polynomial 87, [7, 70, 15, 71, 44], ⟨589, true, (158141/1000000)⟩⟩]
def state27 : List Endpoint := [⟨589, true, (158141/1000000)⟩, ⟨157, true, (99961/1000000)⟩, ⟨357, true, (36957/250000)⟩, ⟨489, true, (76621/500000)⟩, ⟨148, true, (60651/250000)⟩, ⟨248, true, (807/5000)⟩, ⟨48, true, (111951/500000)⟩, ⟨356, true, (39041/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 14, [94, 13, 91, 86, 55], ⟨14, true, (168209/1000000)⟩⟩, ⟨.polynomial 16, [40, 70, 92, 78, 52], ⟨15, true, (24859/200000)⟩⟩, ⟨.polynomial 89, [26, 66, 32, 75, 52], ⟨79, true, (148029/1000000)⟩⟩, ⟨.polynomial 106, [91, 67, 21, 76, 53], ⟨279, true, (170229/1000000)⟩⟩, ⟨.polynomial 19, [19, 68, 77, 46, 54], ⟨179, true, (27511/200000)⟩⟩, ⟨.polynomial 24, [89, 69, 1, 8, 59], ⟨479, true, (106219/1000000)⟩⟩, ⟨.polynomial 25, [85, 96, 78, 15, 84, 28, 58], ⟨46, true, (76501/500000)⟩⟩, ⟨.polynomial 90, [79, 96, 15, 92, 85, 90, 52], ⟨268, true, (113219/1000000)⟩⟩]
def state28 : List Endpoint := [⟨268, true, (113219/1000000)⟩, ⟨46, true, (76501/500000)⟩, ⟨479, true, (106219/1000000)⟩, ⟨179, true, (27511/200000)⟩, ⟨279, true, (170229/1000000)⟩, ⟨79, true, (148029/1000000)⟩, ⟨15, true, (24859/200000)⟩, ⟨14, true, (168209/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 91, [72, 97, 48, 89, 81, 0, 58], ⟨269, true, (31827/200000)⟩⟩, ⟨.polynomial 92, [14, 83, 12, 98, 93, 44, 63], ⟨346, true, (138073/1000000)⟩⟩, ⟨.polynomial 33, [74, 27, 50, 80, 83, 14, 58], ⟨378, true, (114887/500000)⟩⟩, ⟨.polynomial 34, [75, 25, 11, 81, 77, 15, 59], ⟨578, true, (146983/1000000)⟩⟩, ⟨.polynomial 36, [84, 27, 20, 82, 90, 13, 38], ⟨345, true, (87747/500000)⟩⟩, ⟨.polynomial 36, [85, 28, 21, 83, 91, 14, 58], ⟨178, true, (48297/250000)⟩⟩, ⟨.polynomial 93, [31, 78, 84, 54, 29, 17, 60], ⟨347, true, (230489/1000000)⟩⟩, ⟨.polynomial 94, [49, 8, 100], ⟨24, true, (188163/500000)⟩⟩]
def state29 : List Endpoint := [⟨24, true, (188163/500000)⟩, ⟨347, true, (230489/1000000)⟩, ⟨178, true, (48297/250000)⟩, ⟨345, true, (87747/500000)⟩, ⟨578, true, (146983/1000000)⟩, ⟨378, true, (114887/500000)⟩, ⟨346, true, (138073/1000000)⟩, ⟨269, true, (31827/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 95, [25, 47, 91], ⟨37, true, (349561/1000000)⟩⟩, ⟨.polynomial 97, [47, 14, 81], ⟨89, true, (115819/250000)⟩⟩, ⟨.polynomial 43, [107, 101, 25], ⟨235, true, (85541/250000)⟩⟩, ⟨.polynomial 98, [108, 10, 93], ⟨239, true, (69027/200000)⟩⟩, ⟨.polynomial 107, [10, 96, 58], ⟨134, true, (240609/500000)⟩⟩, ⟨.polynomial 47, [6, 94, 15], ⟨349, true, (107427/250000)⟩⟩, ⟨.polynomial 48, [24, 95, 88], ⟨359, true, (83457/250000)⟩⟩, ⟨.polynomial 52, [12, 96, 87], ⟨389, true, (207887/500000)⟩⟩]
def state30 : List Endpoint := [⟨389, true, (207887/500000)⟩, ⟨359, true, (83457/250000)⟩, ⟨349, true, (107427/250000)⟩, ⟨134, true, (240609/500000)⟩, ⟨239, true, (69027/200000)⟩, ⟨235, true, (85541/250000)⟩, ⟨89, true, (115819/250000)⟩, ⟨37, true, (349561/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 53, [51, 94, 25], ⟨145, true, (321017/1000000)⟩⟩, ⟨.polynomial 54, [95, 19, 20], ⟨149, true, (168387/500000)⟩⟩, ⟨.polynomial 55, [63, 20, 91], ⟨469, true, (356837/1000000)⟩⟩, ⟨.polynomial 56, [28, 95, 63], ⟨156, true, (356123/1000000)⟩⟩, ⟨.polynomial 57, [14, 23, 92], ⟨189, true, (423743/1000000)⟩⟩, ⟨.polynomial 100, [48, 92], ⟨47, true, (67611/500000)⟩⟩, ⟨.polynomial 108, [1, 63], ⟨169, true, (110613/500000)⟩⟩, ⟨.polynomial 59, [43, 77], ⟨168, true, (15349/100000)⟩⟩]
def state31 : List Endpoint := [⟨168, true, (15349/100000)⟩, ⟨169, true, (110613/500000)⟩, ⟨47, true, (67611/500000)⟩, ⟨189, true, (423743/1000000)⟩, ⟨156, true, (356123/1000000)⟩, ⟨469, true, (356837/1000000)⟩, ⟨149, true, (168387/500000)⟩, ⟨145, true, (321017/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 61, [30], ⟨13, true, (24859/200000)⟩⟩, ⟨.polynomial 62, [8], ⟨134, false, (678983/1000000)⟩⟩, ⟨.polynomial 62, [13], ⟨145, false, (259391/500000)⟩⟩, ⟨.polynomial 63, [22], ⟨135, false, (412253/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [98, 118, 128, 68, 129, 17], ⟨357, true, (147831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [98, 29, 127, 71, 36, 123, 41], ⟨146, true, (253303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [99, 30, 128, 72, 8, 57, 66], ⟨467, true, (40863/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [98, 2, 131, 22, 37, 116], ⟨157, true, (100003/1000000)⟩⟩]
def state32 : List Endpoint := [⟨157, true, (100003/1000000)⟩, ⟨467, true, (40863/250000)⟩, ⟨146, true, (253303/1000000)⟩, ⟨357, true, (147831/1000000)⟩, ⟨135, false, (412253/500000)⟩, ⟨145, false, (259391/500000)⟩, ⟨134, false, (678983/1000000)⟩, ⟨13, true, (24859/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨157, true, (100003/1000000)⟩, ⟨467, true, (40863/250000)⟩, ⟨146, true, (253303/1000000)⟩, ⟨357, true, (147831/1000000)⟩, ⟨135, false, (412253/500000)⟩, ⟨145, false, (259391/500000)⟩, ⟨134, false, (678983/1000000)⟩, ⟨13, true, (24859/200000)⟩, ⟨168, true, (15349/100000)⟩, ⟨169, true, (110613/500000)⟩, ⟨47, true, (67611/500000)⟩, ⟨156, true, (356123/1000000)⟩, ⟨469, true, (356837/1000000)⟩, ⟨149, true, (168387/500000)⟩, ⟨145, true, (321017/1000000)⟩, ⟨389, true, (207887/500000)⟩, ⟨359, true, (83457/250000)⟩, ⟨349, true, (107427/250000)⟩, ⟨134, true, (240609/500000)⟩, ⟨239, true, (69027/200000)⟩, ⟨89, true, (115819/250000)⟩, ⟨24, true, (188163/500000)⟩, ⟨178, true, (48297/250000)⟩, ⟨345, true, (87747/500000)⟩, ⟨578, true, (146983/1000000)⟩, ⟨378, true, (114887/500000)⟩, ⟨346, true, (138073/1000000)⟩, ⟨269, true, (31827/200000)⟩, ⟨268, true, (113219/1000000)⟩, ⟨46, true, (76501/500000)⟩, ⟨479, true, (106219/1000000)⟩, ⟨179, true, (27511/200000)⟩, ⟨79, true, (148029/1000000)⟩, ⟨14, true, (168209/1000000)⟩, ⟨489, true, (76621/500000)⟩, ⟨148, true, (60651/250000)⟩, ⟨248, true, (807/5000)⟩, ⟨48, true, (111951/500000)⟩, ⟨356, true, (39041/250000)⟩, ⟨36, true, (25301/250000)⟩, ⟨234, true, (2133/15625)⟩, ⟨18, true, (155699/1000000)⟩, ⟨689, true, (14489/40000)⟩, ⟨137, true, (174581/500000)⟩, ⟨245, true, (98637/250000)⟩, ⟨56, true, (341357/1000000)⟩, ⟨478, true, (12263/100000)⟩, ⟨17, true, (863/8000)⟩, ⟨368, true, (127587/1000000)⟩, ⟨137, false, (20593/40000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨349, false, (2746803223/3906250000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨247, false, (213145969177/400000000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨25, false, (16296085293/25000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 39, 43, 44, 45, 46, 47, 49, 50, 51, 52, 55, 60, 62, 68, 69, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [63, 48, 94, 39, 47, 43, 22], ⟨167, true, (170681/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [63, 2, 86, 90, 99, 34, 48], ⟨16, true, (54361/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [63, 14, 29, 91, 93, 85, 17], ⟨368, true, (32097/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [62, 45, 30, 31, 47, 80, 79], ⟨456, true, (221019/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [10, 6, 85, 30, 103, 25, 102], ⟨26, true, (131807/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 7, 86, 31, 55, 10], ⟨456, false, (46043/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [12, 8, 87, 32, 64, 59], ⟨469, false, (27837/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [13, 9, 88, 33, 61, 41, 58], ⟨689, false, (19477/40000)⟩⟩]
def state33 : List Endpoint := [⟨689, false, (19477/40000)⟩, ⟨469, false, (27837/50000)⟩, ⟨456, false, (46043/125000)⟩, ⟨26, true, (131807/1000000)⟩, ⟨456, true, (221019/1000000)⟩, ⟨368, true, (32097/250000)⟩, ⟨16, true, (54361/500000)⟩, ⟨167, true, (170681/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [12, 19, 89, 46, 105, 15], ⟨36, true, (101821/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [58, 8, 89, 90, 92, 44, 55], ⟨468, true, (125377/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [66, 19, 89, 91, 28, 27], ⟨346, true, (27681/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [67, 20, 90, 92, 93, 27], ⟨356, true, (156167/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [68, 21, 91, 93, 16, 86], ⟨156, false, (279913/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [67, 82, 91, 38, 53, 49, 74], ⟨247, false, (133097/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [67, 45, 44, 89, 51, 55, 34], ⟨78, true, (238879/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [68, 46, 45, 90, 21, 71], ⟨137, false, (507433/1000000)⟩⟩]
def state34 : List Endpoint := [⟨137, false, (507433/1000000)⟩, ⟨78, true, (238879/1000000)⟩, ⟨247, false, (133097/250000)⟩, ⟨156, false, (279913/500000)⟩, ⟨356, true, (156167/1000000)⟩, ⟨346, true, (27681/200000)⟩, ⟨468, true, (125377/1000000)⟩, ⟨36, true, (101821/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [69, 47, 46, 91, 6, 24, 58], ⟨678, true, (180149/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [10, 87, 47, 18, 50, 15, 112], ⟨17, true, (54281/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [5, 17, 91, 18, 95, 53, 8], ⟨478, true, (30909/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [71, 41, 43, 19, 64, 17, 113], ⟨67, true, (79979/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [71, 89, 51, 42, 34, 97, 96], ⟨457, true, (128971/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [13, 90, 91, 4, 29, 72], ⟨178, false, (335009/1000000)⟩⟩, ⟨.polynomial 65, [17, 116, 50], ⟨28, true, (169013/500000)⟩⟩, ⟨.polynomial 66, [14, 52, 12], ⟨34, true, (98307/250000)⟩⟩]
def state35 : List Endpoint := [⟨34, true, (98307/250000)⟩, ⟨28, true, (169013/500000)⟩, ⟨178, false, (335009/1000000)⟩, ⟨457, true, (128971/1000000)⟩, ⟨67, true, (79979/500000)⟩, ⟨478, true, (30909/250000)⟩, ⟨17, true, (54281/500000)⟩, ⟨678, true, (180149/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨34, true, (98307/250000)⟩, ⟨28, true, (169013/500000)⟩, ⟨178, false, (335009/1000000)⟩, ⟨457, true, (128971/1000000)⟩, ⟨67, true, (79979/500000)⟩, ⟨478, true, (30909/250000)⟩, ⟨17, true, (54281/500000)⟩, ⟨678, true, (180149/1000000)⟩, ⟨137, false, (507433/1000000)⟩, ⟨78, true, (238879/1000000)⟩, ⟨247, false, (133097/250000)⟩, ⟨356, true, (156167/1000000)⟩, ⟨346, true, (27681/200000)⟩, ⟨36, true, (101821/1000000)⟩, ⟨689, false, (19477/40000)⟩, ⟨456, false, (46043/125000)⟩, ⟨26, true, (131807/1000000)⟩, ⟨456, true, (221019/1000000)⟩, ⟨368, true, (32097/250000)⟩, ⟨167, true, (170681/1000000)⟩, ⟨157, true, (100003/1000000)⟩, ⟨467, true, (40863/250000)⟩, ⟨146, true, (253303/1000000)⟩, ⟨357, true, (147831/1000000)⟩, ⟨134, false, (678983/1000000)⟩, ⟨13, true, (24859/200000)⟩, ⟨168, true, (15349/100000)⟩, ⟨47, true, (67611/500000)⟩, ⟨149, true, (168387/500000)⟩, ⟨389, true, (207887/500000)⟩, ⟨349, true, (107427/250000)⟩, ⟨239, true, (69027/200000)⟩, ⟨178, true, (48297/250000)⟩, ⟨345, true, (87747/500000)⟩, ⟨268, true, (113219/1000000)⟩, ⟨479, true, (106219/1000000)⟩, ⟨79, true, (148029/1000000)⟩, ⟨248, true, (807/5000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨25, false, (16296085293/25000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 27, 30, 31, 32, 34, 37, 39, 41, 43, 46, 47, 52, 54, 56, 60, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 67, [13, 4, 66], ⟨37, true, (354779/1000000)⟩⟩, ⟨.polynomial 69, [28, 83, 4], ⟨45, true, (357193/1000000)⟩⟩, ⟨.polynomial 70, [84, 6, 61], ⟨56, true, (172979/500000)⟩⟩, ⟨.polynomial 101, [12, 39, 58], ⟨89, true, (119977/250000)⟩⟩, ⟨.polynomial 71, [83, 77, 15], ⟨235, true, (342167/1000000)⟩⟩, ⟨.polynomial 1, [80, 78, 22], ⟨245, true, (407019/1000000)⟩⟩, ⟨.polynomial 73, [81, 77, 27], ⟨247, true, (87363/250000)⟩⟩, ⟨.polynomial 102, [78, 41, 14], ⟨278, true, (6037/15625)⟩⟩]
def state36 : List Endpoint := [⟨278, true, (6037/15625)⟩, ⟨247, true, (87363/250000)⟩, ⟨245, true, (407019/1000000)⟩, ⟨235, true, (342167/1000000)⟩, ⟨89, true, (119977/250000)⟩, ⟨56, true, (172979/500000)⟩, ⟨45, true, (357193/1000000)⟩, ⟨37, true, (354779/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 103, [20, 75, 30], ⟨134, true, (121177/250000)⟩⟩, ⟨.polynomial 75, [32, 73, 66], ⟨359, true, (333831/1000000)⟩⟩, ⟨.polynomial 76, [77, 76, 29], ⟨137, true, (356681/1000000)⟩⟩, ⟨.polynomial 77, [78, 29, 37], ⟨138, true, (187439/500000)⟩⟩, ⟨.polynomial 80, [15, 73, 32], ⟨145, true, (160987/500000)⟩⟩, ⟨.polynomial 109, [34, 48, 69], ⟨469, true, (362671/1000000)⟩⟩, ⟨.polynomial 110, [34, 73, 33], ⟨156, true, (90921/250000)⟩⟩, ⟨.polynomial 82, [22, 71, 70], ⟨689, true, (366149/1000000)⟩⟩]
def state37 : List Endpoint := [⟨689, true, (366149/1000000)⟩, ⟨156, true, (90921/250000)⟩, ⟨469, true, (362671/1000000)⟩, ⟨145, true, (160987/500000)⟩, ⟨138, true, (187439/500000)⟩, ⟨137, true, (356681/1000000)⟩, ⟨359, true, (333831/1000000)⟩, ⟨134, true, (121177/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 83, [100, 12, 17, 97, 67], ⟨18, true, (10163/62500)⟩⟩, ⟨.polynomial 104, [94, 91, 48, 54, 63], ⟨234, true, (140933/1000000)⟩⟩, ⟨.polynomial 105, [51, 6, 87, 86, 42], ⟨358, true, (3839/20000)⟩⟩, ⟨.polynomial 8, [87, 84, 9, 86, 63], ⟨356, true, (19521/125000)⟩⟩, ⟨.polynomial 85, [20, 83, 18, 89, 58], ⟨48, true, (228069/1000000)⟩⟩, ⟨.polynomial 9, [3, 84, 15, 90, 59], ⟨248, true, (83267/500000)⟩⟩, ⟨.polynomial 11, [13, 85, 91, 9, 60], ⟨148, true, (15323/62500)⟩⟩, ⟨.polynomial 86, [92, 85, 53, 86, 61], ⟨489, true, (79431/500000)⟩⟩]
def state38 : List Endpoint := [⟨489, true, (79431/500000)⟩, ⟨148, true, (15323/62500)⟩, ⟨248, true, (83267/500000)⟩, ⟨48, true, (228069/1000000)⟩, ⟨356, true, (19521/125000)⟩, ⟨358, true, (3839/20000)⟩, ⟨234, true, (140933/1000000)⟩, ⟨18, true, (10163/62500)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 12, [107, 96, 106, 19, 77], ⟨357, true, (18479/125000)⟩⟩, ⟨.polynomial 87, [6, 87, 15, 88, 63], ⟨589, true, (39949/250000)⟩⟩, ⟨.polynomial 14, [110, 54, 107, 102, 73], ⟨14, true, (85339/500000)⟩⟩, ⟨.polynomial 16, [52, 87, 108, 95, 71], ⟨15, true, (124331/1000000)⟩⟩, ⟨.polynomial 111, [103, 86, 101, 14, 43], ⟨269, true, (162009/1000000)⟩⟩, ⟨.polynomial 89, [28, 84, 38, 93, 72], ⟨79, true, (153691/1000000)⟩⟩, ⟨.polynomial 106, [108, 85, 22, 94, 73], ⟨279, true, (5383/31250)⟩⟩, ⟨.polynomial 19, [20, 86, 95, 63, 74], ⟨179, true, (28471/200000)⟩⟩]
def state39 : List Endpoint := [⟨179, true, (28471/200000)⟩, ⟨279, true, (5383/31250)⟩, ⟨79, true, (153691/1000000)⟩, ⟨269, true, (162009/1000000)⟩, ⟨15, true, (124331/1000000)⟩, ⟨14, true, (85339/500000)⟩, ⟨589, true, (39949/250000)⟩, ⟨357, true, (18479/125000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 24, [106, 87, 1, 8, 78], ⟨479, true, (53859/500000)⟩⟩, ⟨.polynomial 25, [66, 113, 96, 46, 102, 30, 78], ⟨46, true, (77729/500000)⟩⟩, ⟨.polynomial 90, [97, 113, 15, 109, 103, 107, 72], ⟨268, true, (114867/1000000)⟩⟩, ⟨.polynomial 92, [13, 100, 11, 114, 109, 53, 81], ⟨346, true, (139897/1000000)⟩⟩, ⟨.polynomial 33, [91, 27, 65, 97, 100, 13, 77], ⟨378, true, (233307/1000000)⟩⟩, ⟨.polynomial 34, [92, 24, 11, 98, 94, 14, 78], ⟨578, true, (74019/500000)⟩⟩, ⟨.polynomial 36, [101, 27, 19, 99, 107, 58, 40], ⟨345, true, (180063/1000000)⟩⟩, ⟨.polynomial 36, [102, 28, 20, 100, 108, 59, 77], ⟨178, true, (197133/1000000)⟩⟩]
def state40 : List Endpoint := [⟨178, true, (197133/1000000)⟩, ⟨345, true, (180063/1000000)⟩, ⟨578, true, (74019/500000)⟩, ⟨378, true, (233307/1000000)⟩, ⟨346, true, (139897/1000000)⟩, ⟨268, true, (114867/1000000)⟩, ⟨46, true, (77729/500000)⟩, ⟨479, true, (53859/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨178, true, (197133/1000000)⟩, ⟨345, true, (180063/1000000)⟩, ⟨578, true, (74019/500000)⟩, ⟨378, true, (233307/1000000)⟩, ⟨346, true, (139897/1000000)⟩, ⟨268, true, (114867/1000000)⟩, ⟨46, true, (77729/500000)⟩, ⟨479, true, (53859/500000)⟩, ⟨179, true, (28471/200000)⟩, ⟨79, true, (153691/1000000)⟩, ⟨269, true, (162009/1000000)⟩, ⟨15, true, (124331/1000000)⟩, ⟨14, true, (85339/500000)⟩, ⟨357, true, (18479/125000)⟩, ⟨489, true, (79431/500000)⟩, ⟨148, true, (15323/62500)⟩, ⟨248, true, (83267/500000)⟩, ⟨48, true, (228069/1000000)⟩, ⟨356, true, (19521/125000)⟩, ⟨234, true, (140933/1000000)⟩, ⟨18, true, (10163/62500)⟩, ⟨689, true, (366149/1000000)⟩, ⟨156, true, (90921/250000)⟩, ⟨145, true, (160987/500000)⟩, ⟨137, true, (356681/1000000)⟩, ⟨134, true, (121177/250000)⟩, ⟨247, true, (87363/250000)⟩, ⟨245, true, (407019/1000000)⟩, ⟨56, true, (172979/500000)⟩, ⟨37, true, (354779/1000000)⟩, ⟨478, true, (30909/250000)⟩, ⟨17, true, (54281/500000)⟩, ⟨137, false, (507433/1000000)⟩, ⟨78, true, (238879/1000000)⟩, ⟨247, false, (133097/250000)⟩, ⟨36, true, (101821/1000000)⟩, ⟨689, false, (19477/40000)⟩, ⟨26, true, (131807/1000000)⟩, ⟨368, true, (32097/250000)⟩, ⟨467, true, (40863/250000)⟩, ⟨146, true, (253303/1000000)⟩, ⟨389, true, (207887/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 29, 31, 33, 34, 37, 39, 45, 46, 48, 49, 50, 53, 54, 56, 58, 61, 62, 69, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 93, [25, 58, 64, 41, 24, 14, 43], ⟨347, true, (7443/31250)⟩⟩, ⟨.polynomial 94, [38, 7, 79], ⟨24, true, (76053/200000)⟩⟩, ⟨.polynomial 97, [35, 11, 60], ⟨89, true, (48557/100000)⟩⟩, ⟨.polynomial 98, [85, 13, 71], ⟨239, true, (348009/1000000)⟩⟩, ⟨.polynomial 107, [8, 74, 44], ⟨134, true, (2431/5000)⟩⟩, ⟨.polynomial 47, [4, 72, 12], ⟨349, true, (219447/500000)⟩⟩, ⟨.polynomial 48, [19, 73, 66], ⟨359, true, (41729/125000)⟩⟩, ⟨.polynomial 52, [10, 74, 65], ⟨389, true, (419307/1000000)⟩⟩]
def state41 : List Endpoint := [⟨389, true, (419307/1000000)⟩, ⟨359, true, (41729/125000)⟩, ⟨349, true, (219447/500000)⟩, ⟨134, true, (2431/5000)⟩, ⟨239, true, (348009/1000000)⟩, ⟨89, true, (48557/100000)⟩, ⟨24, true, (76053/200000)⟩, ⟨347, true, (7443/31250)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [72, 15, 16], ⟨149, true, (343073/1000000)⟩⟩, ⟨.polynomial 55, [48, 16, 68], ⟨469, true, (36417/100000)⟩⟩, ⟨.polynomial 57, [10, 18, 68], ⟨189, true, (54061/125000)⟩⟩, ⟨.polynomial 100, [37, 68], ⟨47, true, (68759/500000)⟩⟩, ⟨.polynomial 108, [1, 48], ⟨169, true, (226633/1000000)⟩⟩, ⟨.polynomial 59, [34, 56], ⟨168, true, (9697/62500)⟩⟩, ⟨.polynomial 61, [25], ⟨13, true, (124331/1000000)⟩⟩, ⟨.polynomial 62, [38], ⟨134, false, (339013/500000)⟩⟩]
def state42 : List Endpoint := [⟨134, false, (339013/500000)⟩, ⟨13, true, (124331/1000000)⟩, ⟨168, true, (9697/62500)⟩, ⟨169, true, (226633/1000000)⟩, ⟨47, true, (68759/500000)⟩, ⟨189, true, (54061/125000)⟩, ⟨469, true, (36417/100000)⟩, ⟨149, true, (343073/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 62, [11], ⟨145, false, (2569/5000)⟩⟩, ⟨.polynomial 63, [18], ⟨135, false, (819937/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [74, 23, 101, 55, 30, 97, 33], ⟨146, true, (255573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [75, 24, 102, 56, 7, 45, 49], ⟨467, true, (33121/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [74, 33, 105, 49, 31, 91], ⟨157, true, (10001/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [74, 59, 104, 56, 52, 45, 21], ⟨167, true, (17343/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [56, 2, 96, 100, 109, 34, 53], ⟨16, true, (109287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [75, 13, 33, 101, 103, 95, 15], ⟨368, true, (5151/40000)⟩⟩]
def state43 : List Endpoint := [⟨368, true, (5151/40000)⟩, ⟨16, true, (109287/1000000)⟩, ⟨167, true, (17343/100000)⟩, ⟨157, true, (10001/100000)⟩, ⟨467, true, (33121/200000)⟩, ⟨146, true, (255573/1000000)⟩, ⟨135, false, (819937/1000000)⟩, ⟨145, false, (2569/5000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [74, 45, 34, 29, 51, 90, 89], ⟨456, true, (227757/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 6, 95, 29, 113, 23, 112], ⟨26, true, (66201/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [10, 7, 96, 30, 72, 40, 69], ⟨689, false, (486001/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [9, 49, 97, 45, 113, 12], ⟨36, true, (25599/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 50, 98, 46, 70, 11], ⟨456, false, (181677/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [61, 7, 98, 99, 101, 44, 59], ⟨468, true, (126503/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [78, 17, 98, 100, 25, 24], ⟨346, true, (70279/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [79, 18, 99, 101, 13, 94], ⟨156, false, (111329/200000)⟩⟩]
def state44 : List Endpoint := [⟨156, false, (111329/200000)⟩, ⟨346, true, (70279/500000)⟩, ⟨468, true, (126503/1000000)⟩, ⟨456, false, (181677/500000)⟩, ⟨36, true, (25599/250000)⟩, ⟨689, false, (486001/1000000)⟩, ⟨26, true, (66201/500000)⟩, ⟨456, true, (227757/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [78, 90, 99, 35, 51, 48, 84], ⟨247, false, (4247/8000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [78, 41, 40, 97, 50, 53, 30], ⟨78, true, (248783/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [79, 42, 41, 98, 18, 82], ⟨137, false, (126167/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [80, 43, 42, 99, 5, 21, 56], ⟨678, true, (182063/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 14, 98, 15, 102, 51, 6], ⟨478, true, (62221/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [81, 37, 39, 16, 65, 14, 120], ⟨67, true, (40651/250000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [81, 96, 46, 38, 61, 104, 103], ⟨457, true, (64561/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 97, 98, 3, 16, 59, 123], ⟨17, true, (27359/250000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (27359/250000)⟩, ⟨457, true, (64561/500000)⟩, ⟨67, true, (40651/250000)⟩, ⟨478, true, (62221/500000)⟩, ⟨678, true, (182063/1000000)⟩, ⟨137, false, (126167/250000)⟩, ⟨78, true, (248783/1000000)⟩, ⟨247, false, (4247/8000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨17, true, (27359/250000)⟩, ⟨457, true, (64561/500000)⟩, ⟨67, true, (40651/250000)⟩, ⟨478, true, (62221/500000)⟩, ⟨678, true, (182063/1000000)⟩, ⟨137, false, (126167/250000)⟩, ⟨78, true, (248783/1000000)⟩, ⟨247, false, (4247/8000)⟩, ⟨346, true, (70279/500000)⟩, ⟨456, false, (181677/500000)⟩, ⟨36, true, (25599/250000)⟩, ⟨689, false, (486001/1000000)⟩, ⟨26, true, (66201/500000)⟩, ⟨456, true, (227757/1000000)⟩, ⟨368, true, (5151/40000)⟩, ⟨167, true, (17343/100000)⟩, ⟨157, true, (10001/100000)⟩, ⟨467, true, (33121/200000)⟩, ⟨146, true, (255573/1000000)⟩, ⟨134, false, (339013/500000)⟩, ⟨13, true, (124331/1000000)⟩, ⟨168, true, (9697/62500)⟩, ⟨47, true, (68759/500000)⟩, ⟨149, true, (343073/1000000)⟩, ⟨389, true, (419307/1000000)⟩, ⟨359, true, (41729/125000)⟩, ⟨349, true, (219447/500000)⟩, ⟨239, true, (348009/1000000)⟩, ⟨178, true, (197133/1000000)⟩, ⟨345, true, (180063/1000000)⟩, ⟨268, true, (114867/1000000)⟩, ⟨46, true, (77729/500000)⟩, ⟨479, true, (53859/500000)⟩, ⟨79, true, (153691/1000000)⟩, ⟨357, true, (18479/125000)⟩, ⟨248, true, (83267/500000)⟩, ⟨356, true, (19521/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 24, 25, 26, 28, 31, 32, 33, 34, 36, 40, 41, 45, 46, 47, 49, 53, 56, 58, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [11, 53, 54, 4, 21, 38], ⟨178, false, (334207/1000000)⟩⟩, ⟨.polynomial 65, [13, 79, 31], ⟨28, true, (340269/1000000)⟩⟩, ⟨.polynomial 66, [12, 33, 10], ⟨34, true, (99603/250000)⟩⟩, ⟨.polynomial 67, [13, 5, 67], ⟨37, true, (179/500)⟩⟩, ⟨.polynomial 69, [26, 84, 5], ⟨45, true, (8991/25000)⟩⟩, ⟨.polynomial 70, [85, 7, 62], ⟨56, true, (87151/250000)⟩⟩, ⟨.polynomial 101, [12, 39, 59], ⟨89, true, (247737/500000)⟩⟩, ⟨.polynomial 1, [80, 78, 20], ⟨245, true, (413757/1000000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (413757/1000000)⟩, ⟨89, true, (247737/500000)⟩, ⟨56, true, (87151/250000)⟩, ⟨45, true, (8991/25000)⟩, ⟨37, true, (179/500)⟩, ⟨34, true, (99603/250000)⟩, ⟨28, true, (340269/1000000)⟩, ⟨178, false, (334207/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 73, [81, 77, 25], ⟨247, true, (70321/200000)⟩⟩, ⟨.polynomial 102, [78, 39, 13], ⟨278, true, (38993/100000)⟩⟩, ⟨.polynomial 103, [18, 75, 28], ⟨134, true, (489131/1000000)⟩⟩, ⟨.polynomial 76, [76, 75, 26], ⟨137, true, (35943/100000)⟩⟩, ⟨.polynomial 77, [77, 26, 33], ⟨138, true, (376927/1000000)⟩⟩, ⟨.polynomial 80, [14, 72, 29], ⟨145, true, (80533/250000)⟩⟩, ⟨.polynomial 109, [31, 46, 68], ⟨469, true, (366323/1000000)⟩⟩, ⟨.polynomial 110, [31, 72, 30], ⟨156, true, (9161/25000)⟩⟩]
def state47 : List Endpoint := [⟨156, true, (9161/25000)⟩, ⟨469, true, (366323/1000000)⟩, ⟨145, true, (80533/250000)⟩, ⟨138, true, (376927/1000000)⟩, ⟨137, true, (35943/100000)⟩, ⟨134, true, (489131/1000000)⟩, ⟨278, true, (38993/100000)⟩, ⟨247, true, (70321/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 82, [20, 70, 69], ⟨689, true, (368063/1000000)⟩⟩, ⟨.polynomial 83, [99, 10, 15, 96, 67], ⟨18, true, (166149/1000000)⟩⟩, ⟨.polynomial 104, [93, 90, 45, 53, 63], ⟨234, true, (143571/1000000)⟩⟩, ⟨.polynomial 105, [48, 6, 86, 85, 38], ⟨358, true, (195291/1000000)⟩⟩, ⟨.polynomial 112, [9, 83, 46, 85, 63], ⟨346, true, (141003/1000000)⟩⟩, ⟨.polynomial 85, [18, 82, 16, 88, 58], ⟨48, true, (57597/250000)⟩⟩, ⟨.polynomial 9, [3, 83, 14, 89, 59], ⟨248, true, (21173/125000)⟩⟩, ⟨.polynomial 11, [12, 84, 90, 9, 60], ⟨148, true, (1541/6250)⟩⟩]
def state48 : List Endpoint := [⟨148, true, (1541/6250)⟩, ⟨248, true, (21173/125000)⟩, ⟨48, true, (57597/250000)⟩, ⟨346, true, (141003/1000000)⟩, ⟨358, true, (195291/1000000)⟩, ⟨234, true, (143571/1000000)⟩, ⟨18, true, (166149/1000000)⟩, ⟨689, true, (368063/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 86, [91, 84, 50, 85, 61], ⟨489, true, (80827/500000)⟩⟩, ⟨.polynomial 87, [5, 85, 50, 86, 62], ⟨589, true, (160811/1000000)⟩⟩, ⟨.polynomial 14, [108, 49, 105, 100, 72], ⟨14, true, (85941/500000)⟩⟩, ⟨.polynomial 16, [47, 85, 106, 93, 70], ⟨15, true, (7771/62500)⟩⟩, ⟨.polynomial 111, [101, 84, 99, 13, 37], ⟨269, true, (165169/1000000)⟩⟩, ⟨.polynomial 89, [25, 82, 35, 91, 71], ⟨79, true, (157089/1000000)⟩⟩, ⟨.polynomial 106, [106, 83, 20, 92, 72], ⟨279, true, (86589/500000)⟩⟩, ⟨.polynomial 19, [19, 84, 93, 59, 73], ⟨179, true, (18011/125000)⟩⟩]
def state49 : List Endpoint := [⟨179, true, (18011/125000)⟩, ⟨279, true, (86589/500000)⟩, ⟨79, true, (157089/1000000)⟩, ⟨269, true, (165169/1000000)⟩, ⟨15, true, (7771/62500)⟩, ⟨14, true, (85941/500000)⟩, ⟨589, true, (160811/1000000)⟩, ⟨489, true, (80827/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 24, [104, 85, 1, 7, 77], ⟨479, true, (13557/125000)⟩⟩, ⟨.polynomial 25, [62, 111, 94, 43, 100, 27, 77], ⟨46, true, (157401/1000000)⟩⟩, ⟨.polynomial 90, [95, 111, 14, 107, 101, 105, 71], ⟨268, true, (57941/500000)⟩⟩, ⟨.polynomial 33, [88, 24, 59, 94, 97, 11, 75], ⟨378, true, (235211/1000000)⟩⟩, ⟨.polynomial 34, [89, 22, 10, 95, 91, 12, 76], ⟨578, true, (1857/12500)⟩⟩, ⟨.polynomial 36, [98, 25, 17, 96, 104, 53, 36], ⟨345, true, (11387/62500)⟩⟩, ⟨.polynomial 36, [99, 26, 18, 97, 105, 54, 75], ⟨178, true, (99493/500000)⟩⟩, ⟨.polynomial 93, [28, 92, 98, 63, 27, 14, 77], ⟨347, true, (120937/500000)⟩⟩]
def state50 : List Endpoint := [⟨347, true, (120937/500000)⟩, ⟨178, true, (99493/500000)⟩, ⟨345, true, (11387/62500)⟩, ⟨578, true, (1857/12500)⟩, ⟨378, true, (235211/1000000)⟩, ⟨268, true, (57941/500000)⟩, ⟨46, true, (157401/1000000)⟩, ⟨479, true, (13557/125000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨347, true, (120937/500000)⟩, ⟨178, true, (99493/500000)⟩, ⟨345, true, (11387/62500)⟩, ⟨578, true, (1857/12500)⟩, ⟨378, true, (235211/1000000)⟩, ⟨268, true, (57941/500000)⟩, ⟨46, true, (157401/1000000)⟩, ⟨479, true, (13557/125000)⟩, ⟨179, true, (18011/125000)⟩, ⟨79, true, (157089/1000000)⟩, ⟨269, true, (165169/1000000)⟩, ⟨15, true, (7771/62500)⟩, ⟨14, true, (85941/500000)⟩, ⟨489, true, (80827/500000)⟩, ⟨148, true, (1541/6250)⟩, ⟨248, true, (21173/125000)⟩, ⟨48, true, (57597/250000)⟩, ⟨346, true, (141003/1000000)⟩, ⟨234, true, (143571/1000000)⟩, ⟨18, true, (166149/1000000)⟩, ⟨689, true, (368063/1000000)⟩, ⟨156, true, (9161/25000)⟩, ⟨145, true, (80533/250000)⟩, ⟨137, true, (35943/100000)⟩, ⟨247, true, (70321/200000)⟩, ⟨245, true, (413757/1000000)⟩, ⟨56, true, (87151/250000)⟩, ⟨37, true, (179/500)⟩, ⟨17, true, (27359/250000)⟩, ⟨478, true, (62221/500000)⟩, ⟨137, false, (126167/250000)⟩, ⟨78, true, (248783/1000000)⟩, ⟨247, false, (4247/8000)⟩, ⟨36, true, (25599/250000)⟩, ⟨689, false, (486001/1000000)⟩, ⟨26, true, (66201/500000)⟩, ⟨368, true, (5151/40000)⟩, ⟨467, true, (33121/200000)⟩, ⟨146, true, (255573/1000000)⟩, ⟨359, true, (41729/125000)⟩, ⟨357, true, (18479/125000)⟩, ⟨356, true, (19521/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨35, false, (165827/200000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 31, 32, 34, 36, 40, 43, 45, 46, 47, 50, 51, 52, 54, 57, 58, 65, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 94, [35, 6, 78], ⟨24, true, (382803/1000000)⟩⟩, ⟨.polynomial 97, [32, 10, 59], ⟨89, true, (62359/125000)⟩⟩, ⟨.polynomial 98, [84, 12, 70], ⟨239, true, (351169/1000000)⟩⟩, ⟨.polynomial 107, [20, 73, 41], ⟨134, true, (61197/125000)⟩⟩, ⟨.polynomial 47, [4, 71, 11], ⟨349, true, (44333/100000)⟩⟩, ⟨.polynomial 52, [9, 72, 63], ⟨389, true, (421211/1000000)⟩⟩, ⟨.polynomial 54, [70, 13, 14], ⟨149, true, (43193/125000)⟩⟩, ⟨.polynomial 55, [44, 14, 66], ⟨469, true, (367061/1000000)⟩⟩]
def state51 : List Endpoint := [⟨469, true, (367061/1000000)⟩, ⟨149, true, (43193/125000)⟩, ⟨389, true, (421211/1000000)⟩, ⟨349, true, (44333/100000)⟩, ⟨134, true, (61197/125000)⟩, ⟨239, true, (351169/1000000)⟩, ⟨89, true, (62359/125000)⟩, ⟨24, true, (382803/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 57, [9, 16, 66], ⟨189, true, (218037/500000)⟩⟩, ⟨.polynomial 100, [33, 66], ⟨47, true, (27673/200000)⟩⟩, ⟨.polynomial 108, [1, 44], ⟨169, true, (114453/500000)⟩⟩, ⟨.polynomial 59, [31, 54], ⟨168, true, (155963/1000000)⟩⟩, ⟨.polynomial 61, [23], ⟨13, true, (7771/62500)⟩⟩, ⟨.polynomial 62, [35], ⟨134, false, (169467/250000)⟩⟩, ⟨.polynomial 62, [10], ⟨145, false, (63803/125000)⟩⟩, ⟨.polynomial 63, [17], ⟨135, false, (51113/62500)⟩⟩]
def state52 : List Endpoint := [⟨135, false, (51113/62500)⟩, ⟨145, false, (63803/125000)⟩, ⟨134, false, (169467/250000)⟩, ⟨13, true, (7771/62500)⟩, ⟨168, true, (155963/1000000)⟩, ⟨169, true, (114453/500000)⟩, ⟨47, true, (27673/200000)⟩, ⟨189, true, (218037/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 21, 99, 51, 28, 95, 30], ⟨146, true, (128349/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 22, 100, 52, 7, 41, 46], ⟨467, true, (166679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [72, 58, 103, 45, 29, 89], ⟨157, true, (100011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [72, 55, 102, 52, 47, 42, 20], ⟨167, true, (87481/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [52, 2, 94, 98, 107, 32, 48], ⟨16, true, (54849/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [73, 13, 31, 99, 101, 93, 15], ⟨368, true, (16123/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 42, 32, 27, 47, 88, 87], ⟨456, true, (28921/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [9, 6, 93, 40, 111, 22, 110], ⟨26, true, (132759/1000000)⟩⟩]
def state53 : List Endpoint := [⟨26, true, (132759/1000000)⟩, ⟨456, true, (28921/125000)⟩, ⟨368, true, (16123/125000)⟩, ⟨16, true, (54849/500000)⟩, ⟨167, true, (87481/500000)⟩, ⟨157, true, (100011/1000000)⟩, ⟨467, true, (166679/1000000)⟩, ⟨146, true, (128349/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [10, 7, 94, 41, 70, 37, 67], ⟨689, false, (48559/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [9, 46, 95, 66, 111, 12], ⟨36, true, (102663/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [10, 47, 96, 67, 68, 11], ⟨456, false, (180391/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [57, 7, 96, 97, 99, 41, 56], ⟨468, true, (31773/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [76, 17, 96, 98, 24, 23], ⟨346, true, (28349/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [77, 18, 97, 99, 13, 92], ⟨156, false, (555163/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [76, 88, 97, 34, 48, 45, 82], ⟨247, false, (106001/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [76, 39, 38, 95, 47, 50, 29], ⟨78, true, (10167/40000)⟩⟩]
def state54 : List Endpoint := [⟨78, true, (10167/40000)⟩, ⟨247, false, (106001/200000)⟩, ⟨156, false, (555163/1000000)⟩, ⟨346, true, (28349/200000)⟩, ⟨468, true, (31773/250000)⟩, ⟨456, false, (180391/500000)⟩, ⟨36, true, (102663/1000000)⟩, ⟨689, false, (48559/100000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨78, true, (10167/40000)⟩, ⟨247, false, (106001/200000)⟩, ⟨156, false, (555163/1000000)⟩, ⟨346, true, (28349/200000)⟩, ⟨468, true, (31773/250000)⟩, ⟨456, false, (180391/500000)⟩, ⟨36, true, (102663/1000000)⟩, ⟨689, false, (48559/100000)⟩, ⟨26, true, (132759/1000000)⟩, ⟨456, true, (28921/125000)⟩, ⟨368, true, (16123/125000)⟩, ⟨16, true, (54849/500000)⟩, ⟨167, true, (87481/500000)⟩, ⟨157, true, (100011/1000000)⟩, ⟨467, true, (166679/1000000)⟩, ⟨146, true, (128349/500000)⟩, ⟨134, false, (169467/250000)⟩, ⟨13, true, (7771/62500)⟩, ⟨168, true, (155963/1000000)⟩, ⟨47, true, (27673/200000)⟩, ⟨149, true, (43193/125000)⟩, ⟨389, true, (421211/1000000)⟩, ⟨349, true, (44333/100000)⟩, ⟨239, true, (351169/1000000)⟩, ⟨178, true, (99493/500000)⟩, ⟨345, true, (11387/62500)⟩, ⟨578, true, (1857/12500)⟩, ⟨268, true, (57941/500000)⟩, ⟨46, true, (157401/1000000)⟩, ⟨479, true, (13557/125000)⟩, ⟨179, true, (18011/125000)⟩, ⟨79, true, (157089/1000000)⟩, ⟨148, true, (1541/6250)⟩, ⟨248, true, (21173/125000)⟩, ⟨18, true, (166149/1000000)⟩, ⟨689, true, (368063/1000000)⟩, ⟨145, true, (80533/250000)⟩, ⟨56, true, (87151/250000)⟩, ⟨359, true, (41729/125000)⟩, ⟨356, true, (19521/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 40, 41, 46, 47, 51, 52, 54, 58, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [43, 30, 29, 61, 16, 46], ⟨137, false, (125871/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 31, 30, 62, 5, 19, 36], ⟨678, true, (183021/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 14, 61, 15, 65, 34, 6], ⟨478, true, (24973/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [45, 27, 29, 16, 40, 14, 83], ⟨67, true, (164021/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [45, 59, 34, 28, 40, 67, 66], ⟨457, true, (129147/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 60, 61, 3, 16, 39, 86], ⟨17, true, (110207/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [13, 61, 62, 4, 24, 47], ⟨178, false, (83459/250000)⟩⟩, ⟨.polynomial 65, [15, 87, 34], ⟨28, true, (341641/1000000)⟩⟩]
def state55 : List Endpoint := [⟨28, true, (341641/1000000)⟩, ⟨178, false, (83459/250000)⟩, ⟨17, true, (110207/1000000)⟩, ⟨457, true, (129147/1000000)⟩, ⟨67, true, (164021/1000000)⟩, ⟨478, true, (24973/200000)⟩, ⟨678, true, (183021/1000000)⟩, ⟨137, false, (125871/250000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 66, [14, 36, 11], ⟨34, true, (401809/1000000)⟩⟩, ⟨.polynomial 67, [15, 5, 75], ⟨37, true, (89921/250000)⟩⟩, ⟨.polynomial 69, [29, 92, 5], ⟨45, true, (5633/15625)⟩⟩, ⟨.polynomial 70, [93, 7, 70], ⟨56, true, (350021/1000000)⟩⟩, ⟨.polynomial 101, [12, 43, 67], ⟨89, true, (63033/125000)⟩⟩, ⟨.polynomial 1, [88, 86, 22], ⟨245, true, (52171/125000)⟩⟩, ⟨.polynomial 73, [89, 85, 28], ⟨247, true, (352679/1000000)⟩⟩, ⟨.polynomial 102, [86, 42, 13], ⟨278, true, (391903/1000000)⟩⟩]
def state56 : List Endpoint := [⟨278, true, (391903/1000000)⟩, ⟨247, true, (352679/1000000)⟩, ⟨245, true, (52171/125000)⟩, ⟨89, true, (63033/125000)⟩, ⟨56, true, (350021/1000000)⟩, ⟨45, true, (5633/15625)⟩, ⟨37, true, (89921/250000)⟩, ⟨34, true, (401809/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 103, [19, 83, 31], ⟨134, true, (491443/1000000)⟩⟩, ⟨.polynomial 76, [84, 83, 29], ⟨137, true, (180481/500000)⟩⟩, ⟨.polynomial 77, [85, 28, 36], ⟨138, true, (377947/1000000)⟩⟩, ⟨.polynomial 80, [14, 80, 32], ⟨145, true, (161079/500000)⟩⟩, ⟨.polynomial 109, [34, 49, 76], ⟨469, true, (73627/200000)⟩⟩, ⟨.polynomial 110, [34, 80, 33], ⟨156, true, (367973/1000000)⟩⟩, ⟨.polynomial 82, [20, 78, 77], ⟨689, true, (369021/1000000)⟩⟩, ⟨.polynomial 83, [107, 10, 15, 104, 75], ⟨18, true, (168169/1000000)⟩⟩]
def state57 : List Endpoint := [⟨18, true, (168169/1000000)⟩, ⟨689, true, (369021/1000000)⟩, ⟨156, true, (367973/1000000)⟩, ⟨469, true, (73627/200000)⟩, ⟨145, true, (161079/500000)⟩, ⟨138, true, (377947/1000000)⟩, ⟨137, true, (180481/500000)⟩, ⟨134, true, (491443/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 104, [101, 98, 47, 57, 72], ⟨234, true, (1817/12500)⟩⟩, ⟨.polynomial 105, [50, 6, 94, 93, 41], ⟨358, true, (98397/500000)⟩⟩, ⟨.polynomial 112, [9, 91, 48, 93, 72], ⟨346, true, (142029/1000000)⟩⟩, ⟨.polynomial 85, [18, 90, 16, 96, 67], ⟨48, true, (46337/200000)⟩⟩, ⟨.polynomial 9, [3, 91, 14, 97, 68], ⟨248, true, (6841/40000)⟩⟩, ⟨.polynomial 11, [12, 92, 98, 9, 69], ⟨148, true, (24727/100000)⟩⟩, ⟨.polynomial 86, [99, 92, 52, 93, 70], ⟨489, true, (81501/500000)⟩⟩, ⟨.polynomial 87, [5, 93, 69, 94, 71], ⟨589, true, (40317/250000)⟩⟩]
def state58 : List Endpoint := [⟨589, true, (40317/250000)⟩, ⟨489, true, (81501/500000)⟩, ⟨148, true, (24727/100000)⟩, ⟨248, true, (6841/40000)⟩, ⟨48, true, (46337/200000)⟩, ⟨346, true, (142029/1000000)⟩, ⟨358, true, (98397/500000)⟩, ⟨234, true, (1817/12500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 14, [116, 52, 113, 108, 81], ⟨14, true, (86177/500000)⟩⟩, ⟨.polynomial 16, [50, 93, 114, 101, 79], ⟨15, true, (124337/1000000)⟩⟩, ⟨.polynomial 111, [109, 92, 107, 13, 39], ⟨269, true, (83407/500000)⟩⟩, ⟨.polynomial 89, [25, 90, 35, 99, 80], ⟨79, true, (158921/1000000)⟩⟩, ⟨.polynomial 106, [114, 91, 20, 100, 81], ⟨279, true, (173689/1000000)⟩⟩, ⟨.polynomial 19, [19, 92, 101, 61, 82], ⟨179, true, (36241/250000)⟩⟩, ⟨.polynomial 24, [112, 93, 1, 7, 86], ⟨479, true, (108827/1000000)⟩⟩, ⟨.polynomial 25, [64, 119, 102, 45, 108, 27, 86], ⟨46, true, (9897/62500)⟩⟩]
def state59 : List Endpoint := [⟨46, true, (9897/62500)⟩, ⟨479, true, (108827/1000000)⟩, ⟨179, true, (36241/250000)⟩, ⟨279, true, (173689/1000000)⟩, ⟨79, true, (158921/1000000)⟩, ⟨269, true, (83407/500000)⟩, ⟨15, true, (124337/1000000)⟩, ⟨14, true, (86177/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨46, true, (9897/62500)⟩, ⟨479, true, (108827/1000000)⟩, ⟨179, true, (36241/250000)⟩, ⟨79, true, (158921/1000000)⟩, ⟨269, true, (83407/500000)⟩, ⟨15, true, (124337/1000000)⟩, ⟨14, true, (86177/500000)⟩, ⟨589, true, (40317/250000)⟩, ⟨489, true, (81501/500000)⟩, ⟨148, true, (24727/100000)⟩, ⟨248, true, (6841/40000)⟩, ⟨48, true, (46337/200000)⟩, ⟨346, true, (142029/1000000)⟩, ⟨358, true, (98397/500000)⟩, ⟨234, true, (1817/12500)⟩, ⟨18, true, (168169/1000000)⟩, ⟨689, true, (369021/1000000)⟩, ⟨156, true, (367973/1000000)⟩, ⟨145, true, (161079/500000)⟩, ⟨137, true, (180481/500000)⟩, ⟨134, true, (491443/1000000)⟩, ⟨247, true, (352679/1000000)⟩, ⟨245, true, (52171/125000)⟩, ⟨56, true, (350021/1000000)⟩, ⟨178, false, (83459/250000)⟩, ⟨17, true, (110207/1000000)⟩, ⟨478, true, (24973/200000)⟩, ⟨137, false, (125871/250000)⟩, ⟨78, true, (10167/40000)⟩, ⟨247, false, (106001/200000)⟩, ⟨36, true, (102663/1000000)⟩, ⟨689, false, (48559/100000)⟩, ⟨26, true, (132759/1000000)⟩, ⟨368, true, (16123/125000)⟩, ⟨157, true, (100011/1000000)⟩, ⟨467, true, (166679/1000000)⟩, ⟨146, true, (128349/500000)⟩, ⟨389, true, (421211/1000000)⟩, ⟨359, true, (41729/125000)⟩, ⟨356, true, (19521/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 25, 26, 28, 33, 34, 37, 39, 40, 41, 46, 47, 48, 50, 53, 54, 55, 61, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 90, [63, 79, 13, 75, 69, 73, 40], ⟨268, true, (116339/1000000)⟩⟩, ⟨.polynomial 33, [56, 21, 38, 62, 65, 10, 44], ⟨378, true, (118107/500000)⟩⟩, ⟨.polynomial 34, [57, 20, 9, 63, 59, 11, 45], ⟨578, true, (148803/1000000)⟩⟩, ⟨.polynomial 36, [66, 22, 16, 64, 72, 37, 27], ⟨345, true, (4581/25000)⟩⟩, ⟨.polynomial 36, [67, 23, 17, 65, 73, 38, 44], ⟨178, true, (199909/1000000)⟩⟩, ⟨.polynomial 93, [25, 60, 66, 42, 24, 13, 46], ⟨347, true, (48757/200000)⟩⟩, ⟨.polynomial 94, [38, 6, 81], ⟨24, true, (384111/1000000)⟩⟩, ⟨.polynomial 97, [35, 10, 62], ⟨89, true, (31631/62500)⟩⟩]
def state60 : List Endpoint := [⟨89, true, (31631/62500)⟩, ⟨24, true, (384111/1000000)⟩, ⟨347, true, (48757/200000)⟩, ⟨178, true, (199909/1000000)⟩, ⟨345, true, (4581/25000)⟩, ⟨578, true, (148803/1000000)⟩, ⟨378, true, (118107/500000)⟩, ⟨268, true, (116339/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 98, [87, 12, 73], ⟨239, true, (176407/500000)⟩⟩, ⟨.polynomial 107, [21, 76, 45], ⟨134, true, (491727/1000000)⟩⟩, ⟨.polynomial 47, [4, 74, 11], ⟨349, true, (111403/250000)⟩⟩, ⟨.polynomial 52, [9, 75, 66], ⟨389, true, (211107/500000)⟩⟩, ⟨.polynomial 54, [73, 13, 14], ⟨149, true, (346791/1000000)⟩⟩, ⟨.polynomial 55, [48, 14, 69], ⟨469, true, (184253/500000)⟩⟩, ⟨.polynomial 57, [9, 16, 69], ⟨189, true, (437873/1000000)⟩⟩, ⟨.polynomial 100, [36, 69], ⟨47, true, (34697/250000)⟩⟩]
def state61 : List Endpoint := [⟨47, true, (34697/250000)⟩, ⟨189, true, (437873/1000000)⟩, ⟨469, true, (184253/500000)⟩, ⟨149, true, (346791/1000000)⟩, ⟨389, true, (211107/500000)⟩, ⟨349, true, (111403/250000)⟩, ⟨134, true, (491727/1000000)⟩, ⟨239, true, (176407/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 108, [1, 47], ⟨169, true, (115013/500000)⟩⟩, ⟨.polynomial 59, [33, 58], ⟨168, true, (156369/1000000)⟩⟩, ⟨.polynomial 61, [23], ⟨13, true, (124337/1000000)⟩⟩, ⟨.polynomial 62, [37], ⟨134, false, (338921/500000)⟩⟩, ⟨.polynomial 62, [10], ⟨145, false, (508273/1000000)⟩⟩, ⟨.polynomial 63, [17], ⟨135, false, (20419/25000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [75, 21, 102, 54, 28, 98, 31], ⟨146, true, (64299/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [76, 22, 103, 55, 7, 44, 49], ⟨467, true, (83613/500000)⟩⟩]
def state62 : List Endpoint := [⟨467, true, (83613/500000)⟩, ⟨146, true, (64299/250000)⟩, ⟨135, false, (20419/25000)⟩, ⟨145, false, (508273/1000000)⟩, ⟨134, false, (338921/500000)⟩, ⟨13, true, (124337/1000000)⟩, ⟨168, true, (156369/1000000)⟩, ⟨169, true, (115013/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [75, 57, 104, 54, 49, 43, 19], ⟨167, true, (35191/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [54, 1, 96, 100, 109, 31, 50], ⟨16, true, (109943/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [76, 12, 30, 101, 103, 95, 14], ⟨368, true, (64547/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [75, 43, 31, 26, 49, 90, 89], ⟨456, true, (23329/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 5, 95, 40, 113, 21, 112], ⟨26, true, (6647/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [9, 6, 96, 41, 73, 37, 70], ⟨689, false, (2427/5000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [8, 47, 97, 69, 113, 11], ⟨36, true, (20559/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [9, 48, 98, 70, 71, 10], ⟨456, false, (35927/100000)⟩⟩]
def state63 : List Endpoint := [⟨456, false, (35927/100000)⟩, ⟨36, true, (20559/200000)⟩, ⟨689, false, (2427/5000)⟩, ⟨26, true, (6647/50000)⟩, ⟨456, true, (23329/100000)⟩, ⟨368, true, (64547/500000)⟩, ⟨16, true, (109943/1000000)⟩, ⟨167, true, (35191/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [59, 7, 98, 99, 101, 41, 58], ⟨468, true, (127381/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [79, 16, 98, 100, 23, 22], ⟨346, true, (71209/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [80, 17, 99, 101, 12, 94], ⟨156, false, (277217/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [79, 90, 99, 33, 49, 45, 85], ⟨247, false, (264731/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [79, 38, 37, 97, 47, 51, 28], ⟨78, true, (64287/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [80, 39, 38, 98, 17, 83], ⟨137, false, (502919/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [81, 40, 39, 99, 5, 20, 54], ⟨678, true, (91749/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 14, 98, 73, 102, 48, 6], ⟨478, true, (62539/500000)⟩⟩]
def state64 : List Endpoint := [⟨478, true, (62539/500000)⟩, ⟨678, true, (91749/500000)⟩, ⟨137, false, (502919/1000000)⟩, ⟨78, true, (64287/250000)⟩, ⟨247, false, (264731/500000)⟩, ⟨156, false, (277217/500000)⟩, ⟨346, true, (71209/500000)⟩, ⟨468, true, (127381/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨478, true, (62539/500000)⟩, ⟨678, true, (91749/500000)⟩, ⟨137, false, (502919/1000000)⟩, ⟨78, true, (64287/250000)⟩, ⟨247, false, (264731/500000)⟩, ⟨346, true, (71209/500000)⟩, ⟨456, false, (35927/100000)⟩, ⟨36, true, (20559/200000)⟩, ⟨689, false, (2427/5000)⟩, ⟨26, true, (6647/50000)⟩, ⟨456, true, (23329/100000)⟩, ⟨368, true, (64547/500000)⟩, ⟨16, true, (109943/1000000)⟩, ⟨167, true, (35191/200000)⟩, ⟨467, true, (83613/500000)⟩, ⟨146, true, (64299/250000)⟩, ⟨134, false, (338921/500000)⟩, ⟨13, true, (124337/1000000)⟩, ⟨168, true, (156369/1000000)⟩, ⟨47, true, (34697/250000)⟩, ⟨149, true, (346791/1000000)⟩, ⟨389, true, (211107/500000)⟩, ⟨349, true, (111403/250000)⟩, ⟨239, true, (176407/500000)⟩, ⟨178, true, (199909/1000000)⟩, ⟨345, true, (4581/25000)⟩, ⟨578, true, (148803/1000000)⟩, ⟨268, true, (116339/1000000)⟩, ⟨46, true, (9897/62500)⟩, ⟨479, true, (108827/1000000)⟩, ⟨179, true, (36241/250000)⟩, ⟨79, true, (158921/1000000)⟩, ⟨248, true, (6841/40000)⟩, ⟨18, true, (168169/1000000)⟩, ⟨145, true, (161079/500000)⟩, ⟨56, true, (350021/1000000)⟩, ⟨157, true, (100011/1000000)⟩, ⟨359, true, (41729/125000)⟩, ⟨356, true, (19521/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 27, 28, 29, 31, 35, 36, 37, 39, 40, 41, 42, 43, 50, 55, 58, 63, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [41, 24, 26, 36, 35, 12, 79], ⟨67, true, (164767/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [41, 55, 31, 25, 35, 63, 62], ⟨457, true, (129151/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [10, 56, 57, 3, 14, 35, 82], ⟨17, true, (13831/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [11, 57, 58, 4, 21, 43], ⟨178, false, (166829/500000)⟩⟩, ⟨.polynomial 65, [13, 83, 31], ⟨28, true, (342279/1000000)⟩⟩, ⟨.polynomial 66, [12, 33, 10], ⟨34, true, (80713/200000)⟩⟩, ⟨.polynomial 67, [13, 5, 71], ⟨37, true, (180281/500000)⟩⟩, ⟨.polynomial 69, [26, 88, 5], ⟨45, true, (360939/1000000)⟩⟩]
def state65 : List Endpoint := [⟨45, true, (360939/1000000)⟩, ⟨37, true, (180281/500000)⟩, ⟨34, true, (80713/200000)⟩, ⟨28, true, (342279/1000000)⟩, ⟨178, false, (166829/500000)⟩, ⟨17, true, (13831/125000)⟩, ⟨457, true, (129151/1000000)⟩, ⟨67, true, (164767/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 70, [89, 7, 66], ⟨56, true, (350767/1000000)⟩⟩, ⟨.polynomial 101, [12, 40, 63], ⟨89, true, (509069/1000000)⟩⟩, ⟨.polynomial 1, [84, 82, 20], ⟨245, true, (41929/100000)⟩⟩, ⟨.polynomial 73, [85, 81, 25], ⟨247, true, (176613/500000)⟩⟩, ⟨.polynomial 102, [82, 39, 13], ⟨278, true, (392837/1000000)⟩⟩, ⟨.polynomial 103, [18, 79, 28], ⟨134, true, (246307/500000)⟩⟩, ⟨.polynomial 76, [80, 79, 27], ⟨137, true, (72391/200000)⟩⟩, ⟨.polynomial 77, [81, 26, 33], ⟨138, true, (378463/1000000)⟩⟩]
def state66 : List Endpoint := [⟨138, true, (378463/1000000)⟩, ⟨137, true, (72391/200000)⟩, ⟨134, true, (246307/500000)⟩, ⟨278, true, (392837/1000000)⟩, ⟨247, true, (176613/500000)⟩, ⟨245, true, (41929/100000)⟩, ⟨89, true, (509069/1000000)⟩, ⟨56, true, (350767/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 80, [14, 76, 52], ⟨145, true, (161081/500000)⟩⟩, ⟨.polynomial 109, [31, 46, 72], ⟨469, true, (369053/1000000)⟩⟩, ⟨.polynomial 110, [54, 76, 31], ⟨156, true, (184483/500000)⟩⟩, ⟨.polynomial 82, [20, 74, 73], ⟨689, true, (184749/500000)⟩⟩, ⟨.polynomial 83, [103, 10, 15, 100, 71], ⟨18, true, (169251/1000000)⟩⟩, ⟨.polynomial 104, [97, 94, 44, 53, 68], ⟨234, true, (73183/500000)⟩⟩, ⟨.polynomial 105, [47, 6, 90, 89, 38], ⟨358, true, (98763/500000)⟩⟩, ⟨.polynomial 112, [9, 87, 45, 89, 68], ⟨346, true, (142553/1000000)⟩⟩]
def state67 : List Endpoint := [⟨346, true, (142553/1000000)⟩, ⟨358, true, (98763/500000)⟩, ⟨234, true, (73183/500000)⟩, ⟨18, true, (169251/1000000)⟩, ⟨689, true, (184749/500000)⟩, ⟨156, true, (184483/500000)⟩, ⟨469, true, (369053/1000000)⟩, ⟨145, true, (161081/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 85, [18, 86, 16, 92, 63], ⟨48, true, (232349/1000000)⟩⟩, ⟨.polynomial 9, [3, 87, 14, 93, 64], ⟨248, true, (34383/200000)⟩⟩, ⟨.polynomial 11, [12, 88, 94, 9, 65], ⟨148, true, (61907/250000)⟩⟩, ⟨.polynomial 86, [95, 88, 49, 89, 66], ⟨489, true, (32739/200000)⟩⟩, ⟨.polynomial 87, [5, 89, 65, 90, 67], ⟨589, true, (161491/1000000)⟩⟩, ⟨.polynomial 14, [112, 49, 109, 104, 77], ⟨14, true, (10787/62500)⟩⟩, ⟨.polynomial 111, [104, 87, 102, 12, 36], ⟨269, true, (167753/1000000)⟩⟩, ⟨.polynomial 89, [24, 85, 34, 94, 75], ⟨79, true, (79959/500000)⟩⟩]
def state68 : List Endpoint := [⟨79, true, (79959/500000)⟩, ⟨269, true, (167753/1000000)⟩, ⟨14, true, (10787/62500)⟩, ⟨589, true, (161491/1000000)⟩, ⟨489, true, (32739/200000)⟩, ⟨148, true, (61907/250000)⟩, ⟨248, true, (34383/200000)⟩, ⟨48, true, (232349/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 106, [109, 86, 19, 95, 76], ⟨279, true, (173931/1000000)⟩⟩, ⟨.polynomial 19, [18, 87, 96, 57, 77], ⟨179, true, (7273/50000)⟩⟩, ⟨.polynomial 24, [107, 88, 1, 6, 81], ⟨479, true, (21803/200000)⟩⟩, ⟨.polynomial 25, [60, 114, 97, 42, 103, 26, 81], ⟨46, true, (158833/1000000)⟩⟩, ⟨.polynomial 90, [98, 114, 13, 110, 104, 108, 75], ⟨268, true, (116561/1000000)⟩⟩, ⟨.polynomial 33, [91, 23, 58, 97, 100, 10, 79], ⟨378, true, (23673/100000)⟩⟩, ⟨.polynomial 34, [92, 21, 9, 98, 94, 11, 80], ⟨578, true, (74461/500000)⟩⟩, ⟨.polynomial 36, [101, 24, 16, 99, 107, 75, 35], ⟨345, true, (183819/1000000)⟩⟩]
def state69 : List Endpoint := [⟨345, true, (183819/1000000)⟩, ⟨578, true, (74461/500000)⟩, ⟨378, true, (23673/100000)⟩, ⟨268, true, (116561/1000000)⟩, ⟨46, true, (158833/1000000)⟩, ⟨479, true, (21803/200000)⟩, ⟨179, true, (7273/50000)⟩, ⟨279, true, (173931/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨345, true, (183819/1000000)⟩, ⟨578, true, (74461/500000)⟩, ⟨378, true, (23673/100000)⟩, ⟨268, true, (116561/1000000)⟩, ⟨46, true, (158833/1000000)⟩, ⟨479, true, (21803/200000)⟩, ⟨179, true, (7273/50000)⟩, ⟨79, true, (79959/500000)⟩, ⟨269, true, (167753/1000000)⟩, ⟨14, true, (10787/62500)⟩, ⟨489, true, (32739/200000)⟩, ⟨148, true, (61907/250000)⟩, ⟨248, true, (34383/200000)⟩, ⟨48, true, (232349/1000000)⟩, ⟨346, true, (142553/1000000)⟩, ⟨358, true, (98763/500000)⟩, ⟨234, true, (73183/500000)⟩, ⟨18, true, (169251/1000000)⟩, ⟨689, true, (184749/500000)⟩, ⟨156, true, (184483/500000)⟩, ⟨145, true, (161081/500000)⟩, ⟨137, true, (72391/200000)⟩, ⟨134, true, (246307/500000)⟩, ⟨247, true, (176613/500000)⟩, ⟨245, true, (41929/100000)⟩, ⟨56, true, (350767/1000000)⟩, ⟨17, true, (13831/125000)⟩, ⟨478, true, (62539/500000)⟩, ⟨137, false, (502919/1000000)⟩, ⟨78, true, (64287/250000)⟩, ⟨247, false, (264731/500000)⟩, ⟨36, true, (20559/200000)⟩, ⟨689, false, (2427/5000)⟩, ⟨26, true, (6647/50000)⟩, ⟨368, true, (64547/500000)⟩, ⟨467, true, (83613/500000)⟩, ⟨146, true, (64299/250000)⟩, ⟨13, true, (124337/1000000)⟩, ⟨389, true, (211107/500000)⟩, ⟨157, true, (100011/1000000)⟩, ⟨359, true, (41729/125000)⟩, ⟨356, true, (19521/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 28, 29, 31, 37, 40, 42, 43, 44, 47, 48, 49, 51, 54, 55, 57, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 36, [65, 21, 15, 63, 71, 39, 42], ⟨178, true, (200433/1000000)⟩⟩, ⟨.polynomial 93, [23, 58, 64, 39, 22, 11, 44], ⟨347, true, (61207/250000)⟩⟩, ⟨.polynomial 94, [35, 6, 79], ⟨24, true, (384773/1000000)⟩⟩, ⟨.polynomial 97, [32, 10, 60], ⟨89, true, (255033/500000)⟩⟩, ⟨.polynomial 98, [85, 12, 71], ⟨239, true, (353753/1000000)⟩⟩, ⟨.polynomial 107, [19, 74, 41], ⟨134, true, (492749/1000000)⟩⟩, ⟨.polynomial 47, [4, 72, 11], ⟨349, true, (446843/1000000)⟩⟩, ⟨.polynomial 52, [9, 73, 64], ⟨389, true, (42273/100000)⟩⟩]
def state70 : List Endpoint := [⟨389, true, (42273/100000)⟩, ⟨349, true, (446843/1000000)⟩, ⟨134, true, (492749/1000000)⟩, ⟨239, true, (353753/1000000)⟩, ⟨89, true, (255033/500000)⟩, ⟨24, true, (384773/1000000)⟩, ⟨347, true, (61207/250000)⟩, ⟨178, true, (200433/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 54, [71, 13, 14], ⟨149, true, (13899/40000)⟩⟩, ⟨.polynomial 55, [44, 14, 67], ⟨469, true, (369241/1000000)⟩⟩, ⟨.polynomial 57, [9, 16, 67], ⟨189, true, (438893/1000000)⟩⟩, ⟨.polynomial 100, [34, 67], ⟨47, true, (139003/1000000)⟩⟩, ⟨.polynomial 108, [1, 44], ⟨169, true, (57661/250000)⟩⟩, ⟨.polynomial 59, [31, 56], ⟨168, true, (156571/1000000)⟩⟩, ⟨.polynomial 62, [34], ⟨134, false, (338919/500000)⟩⟩, ⟨.polynomial 62, [9], ⟨145, false, (507251/1000000)⟩⟩]
def state71 : List Endpoint := [⟨145, false, (507251/1000000)⟩, ⟨134, false, (338919/500000)⟩, ⟨168, true, (156571/1000000)⟩, ⟨169, true, (57661/250000)⟩, ⟨47, true, (139003/1000000)⟩, ⟨189, true, (438893/1000000)⟩, ⟨469, true, (369241/1000000)⟩, ⟨149, true, (13899/40000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 63, [16], ⟨135, false, (816181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [72, 20, 99, 50, 26, 95, 28], ⟨146, true, (32181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 21, 100, 51, 6, 41, 45], ⟨467, true, (167503/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [72, 53, 101, 50, 45, 40, 18], ⟨167, true, (176541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [50, 1, 93, 97, 106, 29, 46], ⟨16, true, (344/3125)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [73, 11, 29, 98, 100, 92, 13], ⟨368, true, (129151/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 40, 30, 25, 46, 87, 86], ⟨456, true, (3661/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [8, 5, 92, 37, 110, 20, 109], ⟨26, true, (133031/1000000)⟩⟩]
def state72 : List Endpoint := [⟨26, true, (133031/1000000)⟩, ⟨456, true, (3661/15625)⟩, ⟨368, true, (129151/1000000)⟩, ⟨16, true, (344/3125)⟩, ⟨167, true, (176541/1000000)⟩, ⟨467, true, (167503/1000000)⟩, ⟨146, true, (32181/125000)⟩, ⟨135, false, (816181/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [9, 6, 93, 38, 70, 34, 67], ⟨689, false, (485303/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [8, 44, 94, 66, 110, 62], ⟨36, true, (25717/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [9, 45, 95, 67, 68, 10], ⟨456, false, (179237/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [55, 7, 95, 96, 98, 38, 54], ⟨468, true, (5101/40000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [76, 15, 95, 97, 22, 21], ⟨346, true, (142761/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [77, 16, 96, 98, 12, 91], ⟨156, false, (554031/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [76, 87, 96, 32, 46, 42, 82], ⟨247, false, (264581/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [76, 37, 36, 94, 44, 48, 27], ⟨78, true, (129377/500000)⟩⟩]
def state73 : List Endpoint := [⟨78, true, (129377/500000)⟩, ⟨247, false, (264581/500000)⟩, ⟨156, false, (554031/1000000)⟩, ⟨346, true, (142761/1000000)⟩, ⟨468, true, (5101/40000)⟩, ⟨456, false, (179237/500000)⟩, ⟨36, true, (25717/250000)⟩, ⟨689, false, (485303/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨78, true, (129377/500000)⟩, ⟨247, false, (264581/500000)⟩, ⟨156, false, (554031/1000000)⟩, ⟨346, true, (142761/1000000)⟩, ⟨468, true, (5101/40000)⟩, ⟨456, false, (179237/500000)⟩, ⟨36, true, (25717/250000)⟩, ⟨689, false, (485303/1000000)⟩, ⟨26, true, (133031/1000000)⟩, ⟨456, true, (3661/15625)⟩, ⟨368, true, (129151/1000000)⟩, ⟨16, true, (344/3125)⟩, ⟨167, true, (176541/1000000)⟩, ⟨467, true, (167503/1000000)⟩, ⟨146, true, (32181/125000)⟩, ⟨134, false, (338919/500000)⟩, ⟨168, true, (156571/1000000)⟩, ⟨47, true, (139003/1000000)⟩, ⟨149, true, (13899/40000)⟩, ⟨389, true, (42273/100000)⟩, ⟨349, true, (446843/1000000)⟩, ⟨239, true, (353753/1000000)⟩, ⟨178, true, (200433/1000000)⟩, ⟨345, true, (183819/1000000)⟩, ⟨578, true, (74461/500000)⟩, ⟨268, true, (116561/1000000)⟩, ⟨46, true, (158833/1000000)⟩, ⟨479, true, (21803/200000)⟩, ⟨179, true, (7273/50000)⟩, ⟨79, true, (79959/500000)⟩, ⟨148, true, (61907/250000)⟩, ⟨248, true, (34383/200000)⟩, ⟨18, true, (169251/1000000)⟩, ⟨689, true, (184749/500000)⟩, ⟨145, true, (161081/500000)⟩, ⟨56, true, (350767/1000000)⟩, ⟨13, true, (124337/1000000)⟩, ⟨157, true, (100011/1000000)⟩, ⟨359, true, (41729/125000)⟩, ⟨356, true, (19521/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 20, 23, 24, 25, 27, 31, 32, 33, 35, 36, 37, 38, 39, 43, 44, 49, 50, 52, 57, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [43, 28, 27, 61, 15, 46], ⟨137, false, (251319/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [44, 29, 28, 62, 5, 17, 34], ⟨678, true, (36747/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 14, 61, 39, 65, 32, 6], ⟨478, true, (31297/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [45, 25, 27, 40, 38, 14, 83], ⟨67, true, (6607/40000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [45, 59, 32, 26, 38, 67, 66], ⟨457, true, (2018/15625)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 60, 61, 3, 16, 37, 86], ⟨17, true, (22177/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [13, 61, 62, 4, 22, 47], ⟨178, false, (5212/15625)⟩⟩, ⟨.polynomial 65, [15, 87, 32], ⟨28, true, (5353/15625)⟩⟩]
def state74 : List Endpoint := [⟨28, true, (5353/15625)⟩, ⟨178, false, (5212/15625)⟩, ⟨17, true, (22177/200000)⟩, ⟨457, true, (2018/15625)⟩, ⟨67, true, (6607/40000)⟩, ⟨478, true, (31297/250000)⟩, ⟨678, true, (36747/200000)⟩, ⟨137, false, (251319/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 66, [14, 34, 11], ⟨34, true, (202231/500000)⟩⟩, ⟨.polynomial 67, [15, 5, 75], ⟨37, true, (361043/1000000)⟩⟩, ⟨.polynomial 69, [27, 92, 5], ⟨45, true, (72231/200000)⟩⟩, ⟨.polynomial 70, [93, 7, 70], ⟨56, true, (14047/40000)⟩⟩, ⟨.polynomial 101, [12, 41, 67], ⟨89, true, (63959/125000)⟩⟩, ⟨.polynomial 1, [88, 86, 22], ⟨245, true, (26269/62500)⟩⟩, ⟨.polynomial 73, [89, 85, 27], ⟨247, true, (353503/1000000)⟩⟩, ⟨.polynomial 102, [86, 40, 13], ⟨278, true, (24581/62500)⟩⟩]
def state75 : List Endpoint := [⟨278, true, (24581/62500)⟩, ⟨247, true, (353503/1000000)⟩, ⟨245, true, (26269/62500)⟩, ⟨89, true, (63959/125000)⟩, ⟨56, true, (14047/40000)⟩, ⟨45, true, (72231/200000)⟩, ⟨37, true, (361043/1000000)⟩, ⟨34, true, (202231/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 103, [19, 83, 30], ⟨134, true, (493209/1000000)⟩⟩, ⟨.polynomial 76, [84, 83, 29], ⟨137, true, (362541/1000000)⟩⟩, ⟨.polynomial 77, [85, 28, 34], ⟨138, true, (189361/500000)⟩⟩, ⟨.polynomial 80, [14, 80, 56], ⟨145, true, (322163/1000000)⟩⟩, ⟨.polynomial 109, [33, 47, 76], ⟨469, true, (184759/500000)⟩⟩, ⟨.polynomial 110, [58, 80, 33], ⟨156, true, (23097/62500)⟩⟩, ⟨.polynomial 82, [20, 78, 77], ⟨689, true, (73947/200000)⟩⟩, ⟨.polynomial 83, [107, 10, 15, 104, 75], ⟨18, true, (169831/1000000)⟩⟩]
def state76 : List Endpoint := [⟨18, true, (169831/1000000)⟩, ⟨689, true, (73947/200000)⟩, ⟨156, true, (23097/62500)⟩, ⟨469, true, (184759/500000)⟩, ⟨145, true, (322163/1000000)⟩, ⟨138, true, (189361/500000)⟩, ⟨137, true, (362541/1000000)⟩, ⟨134, true, (493209/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 104, [101, 98, 45, 55, 72], ⟨234, true, (146923/1000000)⟩⟩, ⟨.polynomial 105, [48, 6, 94, 93, 40], ⟨358, true, (1237/6250)⟩⟩, ⟨.polynomial 112, [9, 91, 46, 93, 72], ⟨346, true, (142831/1000000)⟩⟩, ⟨.polynomial 85, [18, 90, 16, 96, 67], ⟨48, true, (232687/1000000)⟩⟩, ⟨.polynomial 9, [3, 91, 14, 97, 68], ⟨248, true, (21549/125000)⟩⟩, ⟨.polynomial 11, [12, 92, 98, 9, 69], ⟨148, true, (247809/1000000)⟩⟩, ⟨.polynomial 86, [99, 92, 50, 93, 70], ⟨489, true, (164069/1000000)⟩⟩, ⟨.polynomial 87, [5, 93, 69, 94, 71], ⟨589, true, (16161/100000)⟩⟩]
def state77 : List Endpoint := [⟨589, true, (16161/100000)⟩, ⟨489, true, (164069/1000000)⟩, ⟨148, true, (247809/1000000)⟩, ⟨248, true, (21549/125000)⟩, ⟨48, true, (232687/1000000)⟩, ⟨346, true, (142831/1000000)⟩, ⟨358, true, (1237/6250)⟩, ⟨234, true, (146923/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨589, true, (16161/100000)⟩, ⟨489, true, (164069/1000000)⟩, ⟨148, true, (247809/1000000)⟩, ⟨248, true, (21549/125000)⟩, ⟨48, true, (232687/1000000)⟩, ⟨346, true, (142831/1000000)⟩, ⟨358, true, (1237/6250)⟩, ⟨234, true, (146923/1000000)⟩, ⟨18, true, (169831/1000000)⟩, ⟨689, true, (73947/200000)⟩, ⟨156, true, (23097/62500)⟩, ⟨469, true, (184759/500000)⟩, ⟨145, true, (322163/1000000)⟩, ⟨137, true, (362541/1000000)⟩, ⟨134, true, (493209/1000000)⟩, ⟨278, true, (24581/62500)⟩, ⟨247, true, (353503/1000000)⟩, ⟨56, true, (14047/40000)⟩, ⟨37, true, (361043/1000000)⟩, ⟨178, false, (5212/15625)⟩, ⟨17, true, (22177/200000)⟩, ⟨478, true, (31297/250000)⟩, ⟨137, false, (251319/500000)⟩, ⟨78, true, (129377/500000)⟩, ⟨247, false, (264581/500000)⟩, ⟨456, false, (179237/500000)⟩, ⟨36, true, (25717/250000)⟩, ⟨689, false, (485303/1000000)⟩, ⟨26, true, (133031/1000000)⟩, ⟨368, true, (129151/1000000)⟩, ⟨467, true, (167503/1000000)⟩, ⟨146, true, (32181/125000)⟩, ⟨149, true, (13899/40000)⟩, ⟨389, true, (42273/100000)⟩, ⟨178, true, (200433/1000000)⟩, ⟨345, true, (183819/1000000)⟩, ⟨13, true, (124337/1000000)⟩, ⟨157, true, (100011/1000000)⟩, ⟨356, true, (19521/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 22, 25, 26, 29, 31, 32, 33, 37, 38, 39, 40, 42, 45, 46, 50, 51, 54, 55, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 14, [83, 32, 80, 75, 48], ⟨14, true, (172723/1000000)⟩⟩, ⟨.polynomial 111, [75, 58, 73, 12, 26], ⟨269, true, (84123/500000)⟩⟩, ⟨.polynomial 89, [20, 56, 25, 65, 46], ⟨79, true, (80229/500000)⟩⟩, ⟨.polynomial 106, [80, 57, 18, 66, 47], ⟨279, true, (3481/20000)⟩⟩, ⟨.polynomial 19, [17, 58, 67, 38, 48], ⟨179, true, (36437/250000)⟩⟩, ⟨.polynomial 24, [78, 59, 1, 6, 52], ⟨479, true, (54557/500000)⟩⟩, ⟨.polynomial 25, [41, 85, 68, 32, 74, 23, 52], ⟨46, true, (159097/1000000)⟩⟩, ⟨.polynomial 90, [69, 85, 13, 81, 75, 79, 46], ⟨268, true, (116681/1000000)⟩⟩]
def state78 : List Endpoint := [⟨268, true, (116681/1000000)⟩, ⟨46, true, (159097/1000000)⟩, ⟨479, true, (54557/500000)⟩, ⟨179, true, (36437/250000)⟩, ⟨279, true, (3481/20000)⟩, ⟨79, true, (80229/500000)⟩, ⟨269, true, (84123/500000)⟩, ⟨14, true, (172723/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 33, [62, 22, 41, 68, 71, 10, 50], ⟨378, true, (236993/1000000)⟩⟩, ⟨.polynomial 34, [63, 21, 9, 69, 65, 11, 51], ⟨578, true, (18623/125000)⟩⟩, ⟨.polynomial 36, [72, 23, 16, 70, 78, 47, 29], ⟨345, true, (92071/500000)⟩⟩, ⟨.polynomial 36, [73, 24, 17, 71, 79, 48, 50], ⟨178, true, (200731/1000000)⟩⟩, ⟨.polynomial 93, [26, 66, 72, 45, 25, 13, 52], ⟨347, true, (61349/250000)⟩⟩, ⟨.polynomial 94, [41, 6, 87], ⟨24, true, (48141/125000)⟩⟩, ⟨.polynomial 97, [37, 11, 68], ⟨89, true, (128053/250000)⟩⟩, ⟨.polynomial 107, [20, 81, 46], ⟨134, true, (493279/1000000)⟩⟩]
def state79 : List Endpoint := [⟨134, true, (493279/1000000)⟩, ⟨89, true, (128053/250000)⟩, ⟨24, true, (48141/125000)⟩, ⟨347, true, (61349/250000)⟩, ⟨178, true, (200731/1000000)⟩, ⟨345, true, (92071/500000)⟩, ⟨578, true, (18623/125000)⟩, ⟨378, true, (236993/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 47, [3, 79, 10], ⟨349, true, (44751/100000)⟩⟩, ⟨.polynomial 52, [8, 80, 71], ⟨389, true, (422993/1000000)⟩⟩, ⟨.polynomial 54, [78, 12, 13], ⟨149, true, (173931/500000)⟩⟩, ⟨.polynomial 55, [49, 13, 74], ⟨469, true, (369617/1000000)⟩⟩, ⟨.polynomial 57, [8, 15, 74], ⟨189, true, (439479/1000000)⟩⟩, ⟨.polynomial 100, [37, 74], ⟨47, true, (17389/125000)⟩⟩, ⟨.polynomial 108, [1, 49], ⟨169, true, (230993/1000000)⟩⟩, ⟨.polynomial 59, [32, 63], ⟨168, true, (2448/15625)⟩⟩]
def state80 : List Endpoint := [⟨168, true, (2448/15625)⟩, ⟨169, true, (230993/1000000)⟩, ⟨47, true, (17389/125000)⟩, ⟨189, true, (439479/1000000)⟩, ⟨469, true, (369617/1000000)⟩, ⟨149, true, (173931/500000)⟩, ⟨389, true, (422993/1000000)⟩, ⟨349, true, (44751/100000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 62, [36], ⟨134, false, (677837/1000000)⟩⟩, ⟨.polynomial 62, [9], ⟨145, false, (506721/1000000)⟩⟩, ⟨.polynomial 63, [15], ⟨135, false, (407929/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [79, 19, 106, 55, 26, 102, 29], ⟨146, true, (128791/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [80, 20, 107, 56, 6, 44, 49], ⟨467, true, (33529/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [79, 58, 108, 55, 49, 42, 17], ⟨167, true, (17687/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [54, 1, 100, 104, 113, 29, 50], ⟨16, true, (55077/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [80, 11, 29, 105, 107, 99, 13], ⟨368, true, (129179/1000000)⟩⟩]
def state81 : List Endpoint := [⟨368, true, (129179/1000000)⟩, ⟨16, true, (55077/500000)⟩, ⟨167, true, (17687/100000)⟩, ⟨467, true, (33529/200000)⟩, ⟨146, true, (128791/500000)⟩, ⟨135, false, (407929/500000)⟩, ⟨145, false, (506721/1000000)⟩, ⟨134, false, (677837/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [7, 4, 98, 37, 116, 18, 115], ⟨26, true, (3327/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [8, 5, 99, 38, 76, 34, 73], ⟨689, false, (485251/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [7, 44, 100, 72, 116, 70], ⟨36, true, (102909/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [8, 45, 101, 73, 74, 9], ⟨456, false, (358041/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [58, 6, 101, 102, 104, 38, 57], ⟨468, true, (63799/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [82, 14, 101, 103, 21, 20], ⟨346, true, (142943/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [83, 15, 102, 104, 11, 97], ⟨156, false, (276903/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [82, 93, 102, 30, 46, 42, 88], ⟨247, false, (264499/500000)⟩⟩]
def state82 : List Endpoint := [⟨247, false, (264499/500000)⟩, ⟨156, false, (276903/500000)⟩, ⟨346, true, (142943/1000000)⟩, ⟨468, true, (63799/500000)⟩, ⟨456, false, (358041/1000000)⟩, ⟨36, true, (102909/1000000)⟩, ⟨689, false, (485251/1000000)⟩, ⟨26, true, (3327/25000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨247, false, (264499/500000)⟩, ⟨156, false, (276903/500000)⟩, ⟨346, true, (142943/1000000)⟩, ⟨468, true, (63799/500000)⟩, ⟨456, false, (358041/1000000)⟩, ⟨36, true, (102909/1000000)⟩, ⟨689, false, (485251/1000000)⟩, ⟨26, true, (3327/25000)⟩, ⟨368, true, (129179/1000000)⟩, ⟨16, true, (55077/500000)⟩, ⟨167, true, (17687/100000)⟩, ⟨467, true, (33529/200000)⟩, ⟨146, true, (128791/500000)⟩, ⟨134, false, (677837/1000000)⟩, ⟨168, true, (2448/15625)⟩, ⟨149, true, (173931/500000)⟩, ⟨389, true, (422993/1000000)⟩, ⟨349, true, (44751/100000)⟩, ⟨89, true, (128053/250000)⟩, ⟨178, true, (200731/1000000)⟩, ⟨345, true, (92071/500000)⟩, ⟨578, true, (18623/125000)⟩, ⟨268, true, (116681/1000000)⟩, ⟨479, true, (54557/500000)⟩, ⟨179, true, (36437/250000)⟩, ⟨79, true, (80229/500000)⟩, ⟨148, true, (247809/1000000)⟩, ⟨48, true, (232687/1000000)⟩, ⟨18, true, (169831/1000000)⟩, ⟨689, true, (73947/200000)⟩, ⟨145, true, (322163/1000000)⟩, ⟨56, true, (14047/40000)⟩, ⟨13, true, (124337/1000000)⟩, ⟨157, true, (100011/1000000)⟩, ⟨356, true, (19521/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨158, false, (150213595709/200000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨358, false, (18643/50000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨129, false, (486763813527/1000000000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨29, false, (23389837347/50000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 21, 22, 23, 25, 28, 29, 30, 32, 34, 35, 37, 42, 44, 48, 49, 52, 57, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [38, 24, 23, 56, 27, 28, 18], ⟨78, true, (8113/31250)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [39, 25, 24, 57, 14, 42], ⟨137, false, (50249/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [40, 26, 25, 58, 5, 16, 31], ⟨678, true, (36771/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 13, 57, 36, 61, 29, 6], ⟨478, true, (31311/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [41, 23, 25, 37, 35, 13, 79], ⟨67, true, (82701/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [11, 55, 56, 2, 14, 33, 81], ⟨17, true, (27753/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [12, 56, 57, 3, 20, 42], ⟨178, false, (166761/500000)⟩⟩, ⟨.polynomial 65, [14, 82, 29], ⟨28, true, (342761/1000000)⟩⟩]
def state83 : List Endpoint := [⟨28, true, (342761/1000000)⟩, ⟨178, false, (166761/500000)⟩, ⟨17, true, (27753/250000)⟩, ⟨67, true, (82701/500000)⟩, ⟨478, true, (31311/250000)⟩, ⟨678, true, (36771/200000)⟩, ⟨137, false, (50249/100000)⟩, ⟨78, true, (8113/31250)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 70, [85, 3, 62], ⟨56, true, (175701/500000)⟩⟩, ⟨.polynomial 101, [8, 34, 59], ⟨89, true, (256537/500000)⟩⟩, ⟨.polynomial 73, [80, 76, 21], ⟨247, true, (70729/200000)⟩⟩, ⟨.polynomial 102, [77, 33, 8], ⟨278, true, (6149/15625)⟩⟩, ⟨.polynomial 103, [14, 74, 24], ⟨134, true, (19741/40000)⟩⟩, ⟨.polynomial 76, [75, 74, 23], ⟨137, true, (36287/100000)⟩⟩, ⟨.polynomial 77, [76, 22, 28], ⟨138, true, (378851/1000000)⟩⟩, ⟨.polynomial 109, [26, 38, 66], ⟨469, true, (369759/1000000)⟩⟩]
def state84 : List Endpoint := [⟨469, true, (369759/1000000)⟩, ⟨138, true, (378851/1000000)⟩, ⟨137, true, (36287/100000)⟩, ⟨134, true, (19741/40000)⟩, ⟨278, true, (6149/15625)⟩, ⟨247, true, (70729/200000)⟩, ⟨89, true, (256537/500000)⟩, ⟨56, true, (175701/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 110, [49, 70, 26], ⟨156, true, (369881/1000000)⟩⟩, ⟨.polynomial 82, [14, 68, 67], ⟨689, true, (73971/200000)⟩⟩, ⟨.polynomial 83, [97, 8, 10, 94, 65], ⟨18, true, (170143/1000000)⟩⟩, ⟨.polynomial 105, [39, 4, 83, 82, 32], ⟨358, true, (24767/125000)⟩⟩, ⟨.polynomial 112, [7, 80, 37, 82, 61], ⟨346, true, (7149/50000)⟩⟩, ⟨.polynomial 11, [8, 79, 85, 51, 56], ⟨148, true, (49581/200000)⟩⟩, ⟨.polynomial 86, [86, 79, 39, 80, 57], ⟨489, true, (10267/62500)⟩⟩, ⟨.polynomial 14, [102, 38, 99, 94, 67], ⟨14, true, (172797/1000000)⟩⟩]
def state85 : List Endpoint := [⟨14, true, (172797/1000000)⟩, ⟨489, true, (10267/62500)⟩, ⟨148, true, (49581/200000)⟩, ⟨346, true, (7149/50000)⟩, ⟨358, true, (24767/125000)⟩, ⟨18, true, (170143/1000000)⟩, ⟨689, true, (73971/200000)⟩, ⟨156, true, (369881/1000000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 111, [94, 77, 92, 8, 28], ⟨269, true, (168513/1000000)⟩⟩, ⟨.polynomial 106, [98, 75, 13, 84, 65], ⟨279, true, (5441/31250)⟩⟩, ⟨.polynomial 19, [12, 76, 85, 45, 66], ⟨179, true, (14591/100000)⟩⟩, ⟨.polynomial 24, [96, 77, 1, 4, 70], ⟨479, true, (109167/1000000)⟩⟩, ⟨.polynomial 25, [48, 103, 86, 33, 92, 19, 70], ⟨46, true, (31849/200000)⟩⟩, ⟨.polynomial 90, [87, 103, 9, 99, 93, 97, 64], ⟨268, true, (116747/1000000)⟩⟩, ⟨.polynomial 33, [80, 17, 46, 86, 89, 8, 68], ⟨378, true, (23713/100000)⟩⟩, ⟨.polynomial 36, [89, 17, 11, 87, 95, 64, 24], ⟨345, true, (184319/1000000)⟩⟩]
def state86 : List Endpoint := [⟨345, true, (184319/1000000)⟩, ⟨378, true, (23713/100000)⟩, ⟨268, true, (116747/1000000)⟩, ⟨46, true, (31849/200000)⟩, ⟨479, true, (109167/1000000)⟩, ⟨179, true, (14591/100000)⟩, ⟨279, true, (5441/31250)⟩, ⟨269, true, (168513/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨345, true, (184319/1000000)⟩, ⟨378, true, (23713/100000)⟩, ⟨268, true, (116747/1000000)⟩, ⟨46, true, (31849/200000)⟩, ⟨479, true, (109167/1000000)⟩, ⟨179, true, (14591/100000)⟩, ⟨269, true, (168513/1000000)⟩, ⟨14, true, (172797/1000000)⟩, ⟨489, true, (10267/62500)⟩, ⟨148, true, (49581/200000)⟩, ⟨346, true, (7149/50000)⟩, ⟨358, true, (24767/125000)⟩, ⟨18, true, (170143/1000000)⟩, ⟨689, true, (73971/200000)⟩, ⟨156, true, (369881/1000000)⟩, ⟨137, true, (36287/100000)⟩, ⟨134, true, (19741/40000)⟩, ⟨247, true, (70729/200000)⟩, ⟨17, true, (27753/250000)⟩, ⟨478, true, (31311/250000)⟩, ⟨137, false, (50249/100000)⟩, ⟨247, false, (264499/500000)⟩, ⟨36, true, (102909/1000000)⟩, ⟨689, false, (485251/1000000)⟩, ⟨26, true, (3327/25000)⟩, ⟨368, true, (129179/1000000)⟩, ⟨467, true, (33529/200000)⟩, ⟨146, true, (128791/500000)⟩, ⟨134, false, (677837/1000000)⟩, ⟨389, true, (422993/1000000)⟩, ⟨145, true, (322163/1000000)⟩, ⟨13, true, (124337/1000000)⟩, ⟨157, true, (100011/1000000)⟩, ⟨356, true, (19521/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨389, false, (458770211/781250000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨249, false, (53015249107/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨28, false, (1076746461/2000000000)⟩, ⟨24, false, (155105982669/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (556562876917/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 21, 26, 28, 30, 32, 37, 38, 39, 40, 43, 44, 45, 48, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 77, 78, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 36, [52, 15, 11, 50, 58, 32, 34], ⟨178, true, (200897/1000000)⟩⟩, ⟨.polynomial 93, [17, 46, 51, 30, 16, 9, 36], ⟨347, true, (30713/125000)⟩⟩, ⟨.polynomial 94, [26, 5, 66], ⟨24, true, (15413/40000)⟩⟩, ⟨.polynomial 107, [13, 59, 30], ⟨134, true, (246781/500000)⟩⟩, ⟨.polynomial 47, [2, 57, 8], ⟨349, true, (447871/1000000)⟩⟩, ⟨.polynomial 52, [6, 58, 50], ⟨389, true, (42313/100000)⟩⟩, ⟨.polynomial 55, [32, 10, 52], ⟨469, true, (92453/250000)⟩⟩, ⟨.polynomial 57, [6, 12, 52], ⟨189, true, (439807/1000000)⟩⟩]
def state87 : List Endpoint := [⟨189, true, (439807/1000000)⟩, ⟨469, true, (92453/250000)⟩, ⟨389, true, (42313/100000)⟩, ⟨349, true, (447871/1000000)⟩, ⟨134, true, (246781/500000)⟩, ⟨24, true, (15413/40000)⟩, ⟨347, true, (30713/125000)⟩, ⟨178, true, (200897/1000000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 100, [25, 52], ⟨47, true, (4349/31250)⟩⟩, ⟨.polynomial 108, [1, 32], ⟨169, true, (57797/250000)⟩⟩, ⟨.polynomial 59, [23, 45], ⟨168, true, (156723/1000000)⟩⟩, ⟨.polynomial 63, [11], ⟨135, false, (815681/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [55, 14, 81, 36, 19, 77, 21], ⟨146, true, (51531/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [56, 15, 82, 37, 4, 30, 32], ⟨467, true, (83859/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [56, 39, 83, 36, 32, 29, 13], ⟨167, true, (3541/20000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [36, 1, 75, 79, 87, 22, 33], ⟨16, true, (22039/200000)⟩⟩]
def state88 : List Endpoint := [⟨16, true, (22039/200000)⟩, ⟨167, true, (3541/20000)⟩, ⟨467, true, (83859/500000)⟩, ⟨146, true, (51531/200000)⟩, ⟨135, false, (815681/1000000)⟩, ⟨168, true, (156723/1000000)⟩, ⟨169, true, (57797/250000)⟩, ⟨47, true, (4349/31250)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 9, 22, 80, 82, 74, 10], ⟨368, true, (64597/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [45, 4, 73, 27, 90, 14, 89], ⟨26, true, (133107/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [46, 5, 74, 28, 55, 26, 53], ⟨689, false, (485223/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [7, 33, 75, 52, 90, 50], ⟨36, true, (102931/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [40, 5, 75, 76, 78, 29, 39], ⟨468, true, (127637/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [60, 11, 75, 77, 17, 16], ⟨346, true, (447/3125)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [61, 12, 76, 78, 10, 71], ⟨156, false, (553683/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [59, 28, 27, 73, 51, 62], ⟨137, false, (125603/250000)⟩⟩]
def state89 : List Endpoint := [⟨137, false, (125603/250000)⟩, ⟨156, false, (553683/1000000)⟩, ⟨346, true, (447/3125)⟩, ⟨468, true, (127637/1000000)⟩, ⟨36, true, (102931/1000000)⟩, ⟨689, false, (485223/1000000)⟩, ⟨26, true, (133107/1000000)⟩, ⟨368, true, (64597/500000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def kept90 : List Endpoint := [⟨137, false, (125603/250000)⟩, ⟨156, false, (553683/1000000)⟩, ⟨346, true, (447/3125)⟩, ⟨468, true, (127637/1000000)⟩, ⟨36, true, (102931/1000000)⟩, ⟨689, false, (485223/1000000)⟩, ⟨26, true, (133107/1000000)⟩, ⟨368, true, (64597/500000)⟩, ⟨16, true, (22039/200000)⟩, ⟨167, true, (3541/20000)⟩, ⟨146, true, (51531/200000)⟩, ⟨168, true, (156723/1000000)⟩, ⟨169, true, (57797/250000)⟩, ⟨349, true, (447871/1000000)⟩, ⟨178, true, (200897/1000000)⟩, ⟨345, true, (184319/1000000)⟩, ⟨268, true, (116747/1000000)⟩, ⟨479, true, (109167/1000000)⟩, ⟨179, true, (14591/100000)⟩, ⟨148, true, (49581/200000)⟩, ⟨18, true, (170143/1000000)⟩, ⟨689, true, (73971/200000)⟩, ⟨134, false, (677837/1000000)⟩, ⟨145, true, (322163/1000000)⟩, ⟨13, true, (124337/1000000)⟩, ⟨157, true, (100011/1000000)⟩, ⟨356, true, (19521/125000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (294755783253/500000000000)⟩, ⟨149, false, (228336611361/500000000000)⟩, ⟨378, false, (143690697611/400000000000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨289, false, (53326078999/62500000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked90 : references state89 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 19, 23, 24, 26, 28, 29, 33, 36, 37, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 95, 96] = some kept90 := by decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [29, 18, 17, 39, 3, 11, 21], ⟨678, true, (45979/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 10, 38, 26, 42, 20, 4], ⟨478, true, (5011/40000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [7, 36, 37, 1, 10, 22, 59], ⟨17, true, (111081/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [8, 37, 38, 2, 14, 31], ⟨178, false, (333497/1000000)⟩⟩, ⟨.polynomial 68, [8, 60, 11], ⟨38, true, (2601/8000)⟩⟩, ⟨.polynomial 102, [54, 21, 4], ⟨278, true, (393663/1000000)⟩⟩, ⟨.polynomial 103, [8, 51, 16], ⟨134, true, (98739/200000)⟩⟩, ⟨.polynomial 76, [52, 51, 16], ⟨137, true, (7261/20000)⟩⟩]
def state90 : List Endpoint := [⟨137, true, (7261/20000)⟩, ⟨134, true, (98739/200000)⟩, ⟨278, true, (393663/1000000)⟩, ⟨38, true, (2601/8000)⟩, ⟨178, false, (333497/1000000)⟩, ⟨17, true, (111081/1000000)⟩, ⟨478, true, (5011/40000)⟩, ⟨678, true, (45979/250000)⟩] ++ kept90
theorem checked90 : replayWithCorners facts clauses kept90 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 77, [53, 15, 19], ⟨138, true, (378917/1000000)⟩⟩, ⟨.polynomial 78, [54, 52, 21], ⟨139, true, (104297/250000)⟩⟩, ⟨.polynomial 110, [35, 47, 19], ⟨156, true, (370061/1000000)⟩⟩, ⟨.polynomial 105, [26, 2, 58, 57, 33], ⟨358, true, (198253/1000000)⟩⟩, ⟨.polynomial 11, [5, 53, 59, 35, 39], ⟨148, true, (61989/250000)⟩⟩, ⟨.polynomial 86, [60, 53, 26, 54, 40], ⟨489, true, (82191/500000)⟩⟩, ⟨.polynomial 106, [68, 48, 8, 56, 44], ⟨279, true, (34829/200000)⟩⟩, ⟨.polynomial 19, [7, 49, 57, 29, 45], ⟨179, true, (145999/1000000)⟩⟩]
def state91 : List Endpoint := [⟨179, true, (145999/1000000)⟩, ⟨279, true, (34829/200000)⟩, ⟨489, true, (82191/500000)⟩, ⟨148, true, (61989/250000)⟩, ⟨358, true, (198253/1000000)⟩, ⟨156, true, (370061/1000000)⟩, ⟨139, true, (104297/250000)⟩, ⟨138, true, (378917/1000000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 24, [68, 50, 1, 2, 48], ⟨479, true, (27299/250000)⟩⟩, ⟨.polynomial 90, [58, 72, 5, 70, 64, 68, 44], ⟨268, true, (58391/500000)⟩⟩, ⟨.polynomial 36, [59, 10, 6, 57, 65, 43, 14], ⟨345, true, (5763/31250)⟩⟩, ⟨.polynomial 36, [60, 11, 7, 58, 66, 44, 46], ⟨178, true, (200987/1000000)⟩⟩, ⟨.polynomial 113, [26, 76, 2], ⟨28, true, (342889/1000000)⟩⟩, ⟨.polynomial 46, [71, 6, 57], ⟨259, true, (72029/200000)⟩⟩, ⟨.polynomial 54, [61, 5, 6], ⟨149, true, (69639/200000)⟩⟩, ⟨.polynomial 57, [3, 7, 57], ⟨189, true, (219993/500000)⟩⟩]
def state92 : List Endpoint := [⟨189, true, (219993/500000)⟩, ⟨149, true, (69639/200000)⟩, ⟨259, true, (72029/200000)⟩, ⟨28, true, (342889/1000000)⟩, ⟨178, true, (200987/1000000)⟩, ⟨345, true, (5763/31250)⟩, ⟨268, true, (58391/500000)⟩, ⟨479, true, (27299/250000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def kept93 : List Endpoint := [⟨189, true, (219993/500000)⟩, ⟨149, true, (69639/200000)⟩, ⟨259, true, (72029/200000)⟩, ⟨28, true, (342889/1000000)⟩, ⟨178, true, (200987/1000000)⟩, ⟨345, true, (5763/31250)⟩, ⟨268, true, (58391/500000)⟩, ⟨479, true, (27299/250000)⟩, ⟨148, true, (61989/250000)⟩, ⟨156, true, (370061/1000000)⟩, ⟨139, true, (104297/250000)⟩, ⟨137, true, (7261/20000)⟩, ⟨38, true, (2601/8000)⟩, ⟨17, true, (111081/1000000)⟩, ⟨478, true, (5011/40000)⟩, ⟨137, false, (125603/250000)⟩, ⟨36, true, (102931/1000000)⟩, ⟨689, false, (485223/1000000)⟩, ⟨368, true, (64597/500000)⟩, ⟨134, false, (677837/1000000)⟩, ⟨13, true, (124337/1000000)⟩, ⟨157, true, (100011/1000000)⟩, ⟨356, true, (19521/125000)⟩, ⟨139, false, (306042591849/500000000000)⟩, ⟨38, false, (4947500221/10000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked93 : references state92 [0, 1, 2, 3, 4, 5, 6, 7, 11, 13, 14, 16, 19, 21, 22, 24, 28, 29, 31, 46, 48, 49, 50, 55, 57, 58, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 74, 76, 79, 80, 82, 83] = some kept93 := by decide +kernel

def steps93 : List Step := [⟨.polynomial 108, [0, 17], ⟨169, true, (115647/500000)⟩⟩, ⟨.polynomial 63, [6], ⟨135, false, (25487/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [26, 20, 41, 18, 15, 13, 6], ⟨167, true, (177149/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [1, 12, 35, 25, 43, 23], ⟨36, true, (102943/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [19, 1, 35, 36, 38, 12, 18], ⟨468, true, (127657/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [28, 4, 35, 37, 3, 32], ⟨156, false, (110723/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [0, 3, 32, 27, 35, 14, 1], ⟨478, true, (125291/1000000)⟩⟩]
def state93 : List Endpoint := [⟨478, true, (125291/1000000)⟩, ⟨156, false, (110723/200000)⟩, ⟨468, true, (127657/1000000)⟩, ⟨36, true, (102943/1000000)⟩, ⟨167, true, (177149/1000000)⟩, ⟨135, false, (25487/31250)⟩, ⟨169, true, (115647/500000)⟩] ++ kept93
theorem checked93 : replayWithCorners facts clauses kept93 steps93 = some state93 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-342889/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-2601/8000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-72029/200000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((677837/1000000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-104297/250000),[])]
def factor8 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-219993/500000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-69639/200000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-125291/1000000),[])]
def factor13 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-19521/125000),[])]
def factor15 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-27299/250000),[])]
def factor18 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-58391/500000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor25 : Polynomial := [(1,[4, 5]), (-1,[2, 5]), (1,[2]), ((-347/500),[])]
def factor26 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-102943/1000000),[])]
def factor28 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state93, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (342889/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((342889/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (2601/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((2601/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (72029/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((72029/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (677837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((677837/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (104297/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((104297/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (219993/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((219993/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (69639/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((69639/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (125291/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((125291/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (19521/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((19521/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (27299/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((27299/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (58391/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((58391/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨135, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,1)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (102943/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((102943/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((156821/500000),(264361/500000)), ((197993/1000000),(22827/62500)), ((81929/125000),(395113/500000)), ((242081/500000),(657593/1000000)), ((81929/125000),(395113/500000)), ((325103/500000),(391677/500000)), ((199583/500000),(627987/1000000)), ((195429/1000000),(95703/250000)), ((198269/400000),(603203/1000000)), ((639719/1000000),(769953/1000000)), ((906251/1000000),1), ((214259/1000000),(38769/100000)), ((216479/1000000),(86989/200000)), ((231191/250000),1)]

def box0 : Box := [((252251/1000000),(27567/50000)), ((76443/500000),(85801/200000)), ((31357/50000),(821119/1000000)), ((220027/500000),(11102/15625)), ((31357/50000),(165827/200000)), ((325103/500000),(860547/1000000)), ((21501/62500),(343371/500000)), ((27119/200000),(43069/100000)), ((198269/400000),(330601/500000)), ((59667/100000),(400427/500000)), ((848669/1000000),1), ((190631/1000000),(92221/200000)), ((40561/250000),(46899/100000)), ((107693/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(252251/1000000)⟩, ⟨1,1,true,(76443/500000)⟩, ⟨2,11,true,(190631/1000000)⟩, ⟨3,1,false,(85801/200000)⟩, ⟨3,10,true,(848669/1000000)⟩, ⟨4,12,false,(46899/100000)⟩, ⟨5,2,false,(821119/1000000)⟩, ⟨5,3,true,(220027/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((252251/1000000),(27567/50000)), ((76443/500000),(85801/200000)), ((31357/50000),(821119/1000000)), ((220027/500000),(329103/500000)), ((31357/50000),(165827/200000)), ((325103/500000),(33553/40000)), ((21501/62500),(343371/500000)), ((27119/200000),(43069/100000)), ((198269/400000),(330601/500000)), ((59667/100000),(400427/500000)), ((53629/62500),1), ((190631/1000000),(91579/200000)), ((199883/1000000),(46899/100000)), ((899841/1000000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(53629/62500)⟩, ⟨6,3,false,(138853/200000)⟩, ⟨7,12,true,(199883/1000000)⟩, ⟨8,11,false,(91579/200000)⟩, ⟨8,13,true,(174931/200000)⟩, ⟨9,3,false,(329103/500000)⟩, ⟨9,5,false,(33553/40000)⟩, ⟨9,13,true,(899841/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((252251/1000000),(27567/50000)), ((76443/500000),(85801/200000)), ((31357/50000),(821119/1000000)), ((220027/500000),(329103/500000)), ((31357/50000),(165827/200000)), ((325103/500000),(33553/40000)), ((8869/25000),(167101/250000)), ((139173/1000000),(422361/1000000)), ((198269/400000),(330601/500000)), ((604253/1000000),(194297/250000)), ((53629/62500),1), ((190631/1000000),(449921/1000000)), ((199883/1000000),(46899/100000)), ((899841/1000000),1)]
def cutGroup2 : List Cut := [⟨10,7,true,(139173/1000000)⟩, ⟨11,6,true,(8869/25000)⟩, ⟨12,11,false,(449921/1000000)⟩, ⟨13,6,false,(677203/1000000)⟩, ⟨14,6,false,(167101/250000)⟩, ⟨15,9,true,(604253/1000000)⟩, ⟨16,7,false,(422361/1000000)⟩, ⟨17,9,false,(194297/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((252251/1000000),(27567/50000)), ((76443/500000),(85801/200000)), ((634447/1000000),(400551/500000)), ((5563/12500),(329103/500000)), ((634447/1000000),(821119/1000000)), ((325103/500000),(33553/40000)), ((8869/25000),(167101/250000)), ((146021/1000000),(422361/1000000)), ((198269/400000),(323491/500000)), ((604253/1000000),(194297/250000)), ((53629/62500),1), ((190631/1000000),(403797/1000000)), ((199883/1000000),(46899/100000)), ((899841/1000000),1)]
def cutGroup3 : List Cut := [⟨18,7,true,(146021/1000000)⟩, ⟨19,4,true,(634447/1000000)⟩, ⟨19,8,false,(323491/500000)⟩, ⟨20,2,true,(634447/1000000)⟩, ⟨20,4,false,(821119/1000000)⟩, ⟨21,2,false,(400551/500000)⟩, ⟨21,3,true,(5563/12500)⟩, ⟨21,11,false,(403797/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((297127/1000000),(13391/25000)), ((85841/500000),(23617/62500)), ((634447/1000000),(400551/500000)), ((5563/12500),(329103/500000)), ((634447/1000000),(400551/500000)), ((325103/500000),(33553/40000)), ((8869/25000),(167101/250000)), ((146021/1000000),(422361/1000000)), ((198269/400000),(323491/500000)), ((604253/1000000),(194297/250000)), ((87143/100000),1), ((203831/1000000),(403797/1000000)), ((199883/1000000),(46899/100000)), ((899841/1000000),1)]
def cutGroup4 : List Cut := [⟨22,4,false,(400551/500000)⟩, ⟨23,1,true,(158547/1000000)⟩, ⟨24,0,false,(13391/25000)⟩, ⟨0,0,true,(297127/1000000)⟩, ⟨1,1,true,(85841/500000)⟩, ⟨2,11,true,(203831/1000000)⟩, ⟨3,1,false,(23617/62500)⟩, ⟨3,10,true,(87143/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((297127/1000000),(13391/25000)), ((85841/500000),(23617/62500)), ((634447/1000000),(198831/250000)), ((1432/3125),(657687/1000000)), ((63949/100000),(400551/500000)), ((325103/500000),(201121/250000)), ((8869/25000),(167101/250000)), ((146021/1000000),(422361/1000000)), ((198269/400000),(323491/500000)), ((604253/1000000),(194297/250000)), ((888943/1000000),1), ((203831/1000000),(403797/1000000)), ((668/3125),(440957/1000000)), ((899841/1000000),1)]
def cutGroup5 : List Cut := [⟨4,12,false,(440957/1000000)⟩, ⟨5,2,false,(198831/250000)⟩, ⟨5,3,true,(1432/3125)⟩, ⟨5,10,true,(888943/1000000)⟩, ⟨25,4,true,(63949/100000)⟩, ⟨7,12,true,(668/3125)⟩, ⟨9,3,false,(657687/1000000)⟩, ⟨9,5,false,(201121/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((297127/1000000),(13391/25000)), ((85841/500000),(23617/62500)), ((634447/1000000),(198831/250000)), ((1432/3125),(657687/1000000)), ((63949/100000),(400551/500000)), ((325103/500000),(201121/250000)), ((182677/500000),(641597/1000000)), ((37281/250000),(394471/1000000)), ((198269/400000),(323491/500000)), ((619007/1000000),(77117/100000)), ((888943/1000000),1), ((203831/1000000),(403797/1000000)), ((668/3125),(440957/1000000)), ((114219/125000),1)]
def cutGroup6 : List Cut := [⟨9,13,true,(114219/125000)⟩, ⟨10,7,true,(37281/250000)⟩, ⟨11,6,true,(182677/500000)⟩, ⟨13,6,false,(647199/1000000)⟩, ⟨14,6,false,(641597/1000000)⟩, ⟨15,9,true,(619007/1000000)⟩, ⟨16,7,false,(394471/1000000)⟩, ⟨17,9,false,(77117/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((297127/1000000),(13391/25000)), ((85841/500000),(23617/62500)), ((651223/1000000),(79509/100000)), ((1432/3125),(657687/1000000)), ((651223/1000000),(198831/250000)), ((325103/500000),(201121/250000)), ((182677/500000),(641597/1000000)), ((44897/250000),(394471/1000000)), ((198269/400000),(122251/200000)), ((619007/1000000),(77117/100000)), ((888943/1000000),1), ((203831/1000000),(403797/1000000)), ((668/3125),(440957/1000000)), ((114219/125000),1)]
def cutGroup7 : List Cut := [⟨26,8,false,(642217/1000000)⟩, ⟨27,7,true,(156219/1000000)⟩, ⟨18,7,true,(44897/250000)⟩, ⟨19,4,true,(651223/1000000)⟩, ⟨19,8,false,(122251/200000)⟩, ⟨20,2,true,(651223/1000000)⟩, ⟨20,4,false,(198831/250000)⟩, ⟨21,2,false,(79509/100000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((156821/500000),(532129/1000000)), ((18947/100000),(23617/62500)), ((651223/1000000),(79509/100000)), ((470477/1000000),(657687/1000000)), ((651223/1000000),(79509/100000)), ((325103/500000),(201121/250000)), ((182677/500000),(641597/1000000)), ((44897/250000),(394471/1000000)), ((198269/400000),(122251/200000)), ((619007/1000000),(77117/100000)), ((888943/1000000),1), ((214259/1000000),(391041/1000000)), ((668/3125),(440957/1000000)), ((114219/125000),1)]
def cutGroup8 : List Cut := [⟨21,3,true,(470477/1000000)⟩, ⟨21,11,false,(391041/1000000)⟩, ⟨22,4,false,(79509/100000)⟩, ⟨23,1,true,(91651/500000)⟩, ⟨24,0,false,(532129/1000000)⟩, ⟨0,0,true,(156821/500000)⟩, ⟨1,1,true,(18947/100000)⟩, ⟨2,11,true,(214259/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((156821/500000),(532129/1000000)), ((18947/100000),(22827/62500)), ((651223/1000000),(790271/1000000)), ((96181/200000),(657593/1000000)), ((651223/1000000),(79509/100000)), ((325103/500000),(201121/250000)), ((182677/500000),(641597/1000000)), ((44897/250000),(394471/1000000)), ((198269/400000),(122251/200000)), ((619007/1000000),(77117/100000)), ((906251/1000000),1), ((214259/1000000),(391041/1000000)), ((216479/1000000),(86989/200000)), ((114219/125000),1)]
def cutGroup9 : List Cut := [⟨3,1,false,(22827/62500)⟩, ⟨28,12,false,(87431/200000)⟩, ⟨4,12,false,(86989/200000)⟩, ⟨5,2,false,(790271/1000000)⟩, ⟨5,3,true,(96181/200000)⟩, ⟨5,10,true,(906251/1000000)⟩, ⟨7,12,true,(216479/1000000)⟩, ⟨9,3,false,(657593/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((156821/500000),(532129/1000000)), ((18947/100000),(22827/62500)), ((651223/1000000),(790271/1000000)), ((96181/200000),(657593/1000000)), ((651223/1000000),(79509/100000)), ((325103/500000),(391677/500000)), ((199583/500000),(627987/1000000)), ((195429/1000000),(95703/250000)), ((198269/400000),(122251/200000)), ((639719/1000000),(769953/1000000)), ((906251/1000000),1), ((214259/1000000),(391041/1000000)), ((216479/1000000),(86989/200000)), ((231191/250000),1)]
def cutGroup10 : List Cut := [⟨9,5,false,(391677/500000)⟩, ⟨9,13,true,(231191/250000)⟩, ⟨11,6,true,(199583/500000)⟩, ⟨13,6,false,(627987/1000000)⟩, ⟨15,9,true,(639719/1000000)⟩, ⟨16,7,false,(95703/250000)⟩, ⟨17,9,false,(769953/1000000)⟩, ⟨18,7,true,(195429/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((156821/500000),(532129/1000000)), ((18947/100000),(22827/62500)), ((81929/125000),(395113/500000)), ((242081/500000),(657593/1000000)), ((81929/125000),(395113/500000)), ((325103/500000),(391677/500000)), ((199583/500000),(627987/1000000)), ((195429/1000000),(95703/250000)), ((198269/400000),(603203/1000000)), ((639719/1000000),(769953/1000000)), ((906251/1000000),1), ((214259/1000000),(38769/100000)), ((216479/1000000),(86989/200000)), ((231191/250000),1)]
def cutGroup11 : List Cut := [⟨19,4,true,(81929/125000)⟩, ⟨19,8,false,(603203/1000000)⟩, ⟨20,2,true,(81929/125000)⟩, ⟨20,4,false,(790271/1000000)⟩, ⟨21,2,false,(395113/500000)⟩, ⟨21,3,true,(242081/500000)⟩, ⟨21,11,false,(38769/100000)⟩, ⟨22,4,false,(395113/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨23,0,false,(264361/500000)⟩, ⟨23,1,true,(197993/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state93, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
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
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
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
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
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
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hkept87 := retain_endpoints hstate86 retainChecked87
  have hstate87 := replayWithCorners_sound hs hx hr hkept87 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hkept90 := retain_endpoints hstate89 retainChecked90
  have hstate90 := replayWithCorners_sound hs hx hr hkept90 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hkept93 := retain_endpoints hstate92 retainChecked93
  have hstate93 := replayWithCorners_sound hs hx hr hkept93 checked93
  exact coordinate_bounds p hbox hs hstate93


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((26164474183/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-334823941249/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((13802671/12500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-33261626187/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-94836475931/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-170496826267/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1827698219/20000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-246595856503/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-23360253733/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-318459045551/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((14145110589/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-253841156671/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((67273493961/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-55294499019/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-17094979979/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-89680497483/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,7,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((6288593759/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-1312119101/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,7,8) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-20361205851/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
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
    have hl := p.domain.triangle_checked (t := (2,3,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
          [(1,[2]), (-1,[1])] ((592233/1000000))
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

def seeds : List Endpoint := [⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨145, false, (60125785743/125000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨138, false, (1023482721/1953125000)⟩, ⟨358, false, (43071/125000)⟩, ⟨357, false, (589107/2000000)⟩, ⟨135, false, (395113/500000)⟩, ⟨349, false, (633220420129/1000000000000)⟩, ⟨347, false, (5925726307/16000000000)⟩, ⟨345, false, (43071/125000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨249, false, (198264195317/250000000000)⟩, ⟨247, false, (59172824199/125000000000)⟩, ⟨124, false, (758454202327/1000000000000)⟩, ⟨245, false, (290266209441/500000000000)⟩, ⟨235, false, (592233/1000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨49, false, (16236100023/25000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨34, false, (315279607423/500000000000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨28, false, (62599831403/125000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨24, false, (35986863317/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨169, true, (71577497839/500000000000)⟩, ⟨167, true, (433346967/4000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (37004352957/200000000000)⟩, ⟨145, true, (37384222969/125000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (28573689483/250000000000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7023307601/31250000000)⟩, ⟨134, true, (64874214257/125000000000)⟩, ⟨345, true, (104887/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (215014021501/500000000000)⟩, ⟨127, true, (318459045551/1000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (9211897153/15625000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (471724453/2500000000)⟩, ⟨235, true, (1451/5000)⟩, ⟨89, true, (38944392487/100000000000)⟩, ⟨78, true, (170496826267/1000000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (259766522301/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨45, true, (184720392577/500000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (334823941249/1000000000000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (1329394577/3125000000)⟩, ⟨29, true, (23611848083/125000000000)⟩, ⟨27, true, (110012338853/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (8685094159/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (107881393583/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((107881393583/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (21100700379/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((21100700379/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (60125785743/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((60125785743/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (51474568857/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((51474568857/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,8) false (327238325859/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 8 false
              [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9])] ((327238325859/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (279610081057/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((279610081057/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (1023482721/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((1023482721/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (43071/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((43071/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,7) true (589107/2000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 true
              [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2])] ((589107/2000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (395113/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((395113/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (633220420129/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((633220420129/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (5925726307/16000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((5925726307/16000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (43071/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((43071/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (399023104063/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((399023104063/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (209920978701/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((209920978701/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (198264195317/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((198264195317/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (59172824199/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((59172824199/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (758454202327/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((758454202327/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (290266209441/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((290266209441/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (592233/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((592233/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (145916827787/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((145916827787/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (16236100023/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((16236100023/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (6816954909/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((6816954909/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (395113/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((395113/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (315279607423/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((315279607423/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (201045398393/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((201045398393/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (62599831403/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((62599831403/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (147483919417/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((147483919417/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (35986863317/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((35986863317/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (71577497839/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-71577497839/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (1,6,7) true (433346967/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 7 false
              [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8])] ((-433346967/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (4,5,6) true (37004352957/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 6 false
              [(-1,[4, 7]), (1,[3, 4]), (1,[7]), (1,[6]), (-1,[]), (-1,[3, 6])] ((-37004352957/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,5,1) true (37384222969/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-37384222969/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,7,8) false (28573689483/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 8 true
              [(1,[8, 11]), (-1,[2, 11]), (-1,[9, 10]), (1,[2, 9])] ((-28573689483/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (7023307601/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-7023307601/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (64874214257/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-64874214257/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (104887/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-104887/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (215014021501/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-215014021501/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,7) false (318459045551/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-318459045551/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (9211897153/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-9211897153/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (471724453/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-471724453/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,3,5) true (1451/5000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-1451/5000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,8,9) true (38944392487/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-38944392487/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,7,8) false (170496826267/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
              [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-170496826267/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (259766522301/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-259766522301/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (184720392577/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-184720392577/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,7) true (334823941249/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-334823941249/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (1329394577/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-1329394577/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (23611848083/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-23611848083/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (110012338853/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-110012338853/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (8685094159/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-8685094159/25000000000))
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(-1,[136, 389]), (-1,[138, 369]), (1,[139, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(1,[25, 457]), (-1,[45, 257]), (-1,[57, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(1,[35, 157]), (-1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,2,4,7,8⟩
def clause : Clause := [[(1,[124, 178]), (-1,[127, 148]), (-1,[128, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (-1,[57, 367]), (1,[67, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨7,0,3,8,9⟩
def clause : Clause := [[(-1,[37, 789]), (-1,[78, 379]), (1,[79, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (1,[378, 179]), (-1,[379, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (-1,[279, 489]), (1,[289, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (1,[456, 28]), (-1,[256, 48]), (-1,[246, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 8 2 4 1 6
def clause : Clause := [[(-1,[124, 68]), (1,[146, 28]), (-1,[126, 48]), (-1,[246, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (1,[169, 38]), (-1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 2 6 3 4 5 8
def clause : Clause := [[(1,[345, 268]), (-1,[458, 236]), (-1,[358, 246]), (-1,[348, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (-1,[17, 345]), (1,[47, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (-1,[689, 13]), (-1,[89, 136]), (1,[69, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 1 0 7 8 9
def clause : Clause := [[(1,[78, 149]), (-1,[789, 14]), (-1,[89, 147]), (-1,[79, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (-1,[379, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 1 6 7 8 9
def clause : Clause := [[(1,[678, 149]), (-1,[789, 146]), (-1,[689, 147]), (-1,[679, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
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
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.supportPent (8,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (6,8,9) 7
def clause : Clause := [[(1,[689]), (-1,[678]), (-1,[789]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨0,2,1,8,9⟩
def clause : Clause := [[(-1,[12, 89]), (-1,[28, 19]), (1,[29, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(-1,[246, 279]), (1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(1,[134, 178]), (-1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,2,3,1,7⟩
def clause : Clause := [[(1,[236, 167]), (-1,[126, 367]), (-1,[267, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (1,[368, 169]), (-1,[369, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,2,3,8,9⟩
def clause : Clause := [[(-1,[237, 789]), (-1,[278, 379]), (1,[279, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨9,5,6,7,8⟩
def clause : Clause := [[(-1,[569, 789]), (1,[579, 689]), (-1,[589, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 0 8 3 1 6 7
def clause : Clause := [[(-1,[136, 78]), (1,[167, 38]), (-1,[367, 18]), (-1,[137, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (1,[178, 346]), (-1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 6 8 0 2 1 9
def clause : Clause := [[(-1,[12, 689]), (-1,[129, 68]), (-1,[19, 268]), (1,[29, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 8 9 3 4 1 7
def clause : Clause := [[(-1,[134, 789]), (-1,[147, 389]), (-1,[137, 489]), (1,[347, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.supportPent (9,1,0,6,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C122

namespace C123
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨2,3,4,7,8⟩
def clause : Clause := [[(1,[234, 278]), (-1,[237, 248]), (-1,[238, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨2,4,6,7,8⟩
def clause : Clause := [[(-1,[246, 278]), (1,[247, 268]), (-1,[248, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨1,0,2,3,9⟩
def clause : Clause := [[(-1,[12, 139]), (1,[13, 129]), (-1,[19, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨6,2,3,7,8⟩
def clause : Clause := [[(1,[236, 678]), (-1,[267, 368]), (-1,[268, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(-1,[246, 678]), (-1,[267, 468]), (1,[268, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.plucker ⟨6,2,7,8,9⟩
def clause : Clause := [[(-1,[267, 689]), (-1,[268, 679]), (1,[269, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 0 6 3 1 8 9
def clause : Clause := [[(1,[138, 69]), (-1,[189, 36]), (-1,[389, 16]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 4 1 0 3 7 8
def clause : Clause := [[(-1,[37, 148]), (-1,[378, 14]), (1,[78, 134]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 4 1 5 7 8 9
def clause : Clause := [[(1,[578, 149]), (-1,[789, 145]), (-1,[589, 147]), (-1,[579, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 7 8 0 2 1 9
def clause : Clause := [[(-1,[12, 789]), (1,[129, 78]), (-1,[19, 278]), (-1,[29, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (-1,[17, 489]), (1,[47, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 8 9 3 5 6 7
def clause : Clause := [[(-1,[356, 789]), (-1,[567, 389]), (-1,[367, 589]), (1,[357, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 8 9 4 1 6 7
def clause : Clause := [[(-1,[146, 789]), (-1,[167, 489]), (1,[467, 189]), (-1,[147, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(1,[36, 156]), (-1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨7,5,6,8,9⟩
def clause : Clause := [[(-1,[567, 789]), (-1,[578, 679]), (1,[579, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 5 7 0 1 8 9
def clause : Clause := [[(-1,[18, 579]), (-1,[189, 57]), (1,[89, 157]), (-1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨5,0,1,6,7⟩
def clause : Clause := [[(-1,[15, 567]), (1,[56, 157]), (-1,[57, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (-1,[356, 157]), (1,[357, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨7,0,3,5,1⟩
def clause : Clause := [[(1,[37, 157]), (-1,[57, 137]), (-1,[17, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(-1,[157, 678]), (-1,[567, 178]), (1,[578, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨7,5,1,6,9⟩
def clause : Clause := [[(-1,[157, 679]), (-1,[567, 179]), (1,[579, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C72.terms (by simpa [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C73.terms (by
      have h := p.upper_area.1
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C74.terms (by
      have h := p.upper_area.2
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,6,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel false (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel false (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [92, 83, 65], ⟨25, true, (50753/125000)⟩⟩, ⟨.polynomial 1, [69, 67, 46], ⟨245, true, (371021/1000000)⟩⟩, ⟨.polynomial 2, [67, 65, 41], ⟨125, true, (504459/1000000)⟩⟩, ⟨.polynomial 3, [60, 50, 43], ⟨349, true, (82149/200000)⟩⟩, ⟨.polynomial 4, [56, 54, 38], ⟨137, true, (4599/15625)⟩⟩, ⟨.polynomial 5, [57, 54, 38], ⟨139, true, (164577/500000)⟩⟩, ⟨.polynomial 6, [54, 53, 35], ⟨389, true, (150147/500000)⟩⟩, ⟨.polynomial 7, [102, 92, 100, 96, 34], ⟨13, true, (62033/500000)⟩⟩]
def state0 : List Endpoint := [⟨13, true, (62033/500000)⟩, ⟨389, true, (150147/500000)⟩, ⟨139, true, (164577/500000)⟩, ⟨137, true, (4599/15625)⟩, ⟨349, true, (82149/200000)⟩, ⟨125, true, (504459/1000000)⟩, ⟨245, true, (371021/1000000)⟩, ⟨25, true, (50753/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [7, 87, 101, 89, 33], ⟨15, true, (115419/1000000)⟩⟩, ⟨.polynomial 9, [103, 75, 8, 77, 27], ⟨26, true, (120697/1000000)⟩⟩, ⟨.polynomial 10, [78, 74, 77, 76, 28], ⟨269, true, (4871/31250)⟩⟩, ⟨.polynomial 11, [80, 72, 79, 74, 27], ⟨126, true, (44597/250000)⟩⟩, ⟨.polynomial 12, [101, 68, 99, 71, 36], ⟨358, true, (97587/500000)⟩⟩, ⟨.polynomial 13, [102, 65, 5, 67, 22], ⟨36, true, (24069/250000)⟩⟩, ⟨.polynomial 14, [72, 63, 10, 66, 19], ⟨346, true, (77309/500000)⟩⟩, ⟨.polynomial 15, [70, 64, 68, 67, 20], ⟨356, true, (40453/250000)⟩⟩]
def state1 : List Endpoint := [⟨356, true, (40453/250000)⟩, ⟨346, true, (77309/500000)⟩, ⟨36, true, (24069/250000)⟩, ⟨358, true, (97587/500000)⟩, ⟨126, true, (44597/250000)⟩, ⟨269, true, (4871/31250)⟩, ⟨26, true, (120697/1000000)⟩, ⟨15, true, (115419/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 9, 67, 65, 21], ⟨368, true, (48169/500000)⟩⟩, ⟨.polynomial 17, [75, 61, 73, 63, 29], ⟨148, true, (220799/1000000)⟩⟩, ⟨.polynomial 18, [74, 61, 14, 62, 30], ⟨489, true, (67981/500000)⟩⟩, ⟨.polynomial 19, [108, 84, 102, 94, 46], ⟨357, true, (155153/1000000)⟩⟩, ⟨.polynomial 20, [106, 85, 103, 18, 47], ⟨457, true, (116729/1000000)⟩⟩, ⟨.polynomial 21, [12, 1, 104, 76, 44], ⟨157, true, (6521/62500)⟩⟩, ⟨.polynomial 22, [115, 63, 101, 91, 36], ⟨14, true, (48099/250000)⟩⟩, ⟨.polynomial 23, [116, 55, 102, 85, 37], ⟨18, true, (78529/500000)⟩⟩]
def state2 : List Endpoint := [⟨18, true, (78529/500000)⟩, ⟨14, true, (48099/250000)⟩, ⟨157, true, (6521/62500)⟩, ⟨457, true, (116729/1000000)⟩, ⟨357, true, (155153/1000000)⟩, ⟨489, true, (67981/500000)⟩, ⟨148, true, (220799/1000000)⟩, ⟨368, true, (48169/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [16, 62, 103, 79, 29], ⟨15, true, (68023/500000)⟩⟩, ⟨.polynomial 25, [88, 7, 87, 67, 42], ⟨178, true, (145437/1000000)⟩⟩, ⟨.polynomial 26, [114, 63, 109, 76, 34], ⟨67, true, (135077/1000000)⟩⟩, ⟨.polynomial 27, [115, 56, 104, 74, 31], ⟨79, true, (14361/100000)⟩⟩, ⟨.polynomial 28, [23, 57, 75, 2, 32], ⟨179, true, (124981/1000000)⟩⟩, ⟨.polynomial 29, [116, 73, 111, 85, 36], ⟨48, true, (107763/500000)⟩⟩, ⟨.polynomial 30, [101, 11, 90, 86, 33], ⟨248, true, (2999/20000)⟩⟩, ⟨.polynomial 31, [101, 60, 91, 78, 34], ⟨279, true, (175793/1000000)⟩⟩]
def state3 : List Endpoint := [⟨279, true, (175793/1000000)⟩, ⟨248, true, (2999/20000)⟩, ⟨48, true, (107763/500000)⟩, ⟨179, true, (124981/1000000)⟩, ⟨79, true, (14361/100000)⟩, ⟨67, true, (135077/1000000)⟩, ⟨178, true, (145437/1000000)⟩, ⟨15, true, (68023/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [99, 61, 0, 13, 45], ⟨479, true, (13853/125000)⟩⟩, ⟨.polynomial 33, [92, 111, 77, 19, 89, 117, 40], ⟨46, true, (78953/500000)⟩⟩, ⟨.polynomial 34, [32, 112, 100, 4, 102, 116, 60], ⟨456, true, (102701/500000)⟩⟩, ⟨.polynomial 35, [104, 113, 23, 5, 103, 11, 61], ⟨146, true, (215421/1000000)⟩⟩, ⟨.polynomial 36, [88, 112, 85, 12, 30, 114, 58], ⟨169, true, (186657/1000000)⟩⟩, ⟨.polynomial 37, [89, 102, 87, 34, 32, 103, 56], ⟨167, true, (140041/1000000)⟩⟩, ⟨.polynomial 38, [82, 111, 25, 106, 94, 104, 50], ⟨268, true, (643/6250)⟩⟩, ⟨.polynomial 39, [16, 19, 81, 128, 119, 98, 48], ⟨47, true, (72069/500000)⟩⟩]
def state4 : List Endpoint := [⟨47, true, (72069/500000)⟩, ⟨268, true, (643/6250)⟩, ⟨167, true, (140041/1000000)⟩, ⟨169, true, (186657/1000000)⟩, ⟨146, true, (215421/1000000)⟩, ⟨456, true, (102701/500000)⟩, ⟨46, true, (78953/500000)⟩, ⟨479, true, (13853/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [118, 34, 70, 32, 116, 92, 46], ⟨69, true, (96793/500000)⟩⟩, ⟨.polynomial 41, [40, 83, 106, 18, 124, 110, 43], ⟨27, true, (229689/1000000)⟩⟩, ⟨.polynomial 42, [71, 19, 118, 84, 14, 24, 43], ⟨78, true, (101679/500000)⟩⟩, ⟨.polynomial 43, [72, 101, 36, 85, 90, 25, 44], ⟨378, true, (45841/200000)⟩⟩, ⟨.polynomial 44, [73, 8, 74, 86, 75, 26, 45], ⟨678, true, (78807/500000)⟩⟩, ⟨.polynomial 45, [89, 40, 32, 87, 101, 23, 57], ⟨178, true, (4007/25000)⟩⟩, ⟨.polynomial 46, [105, 8, 92, 96, 104, 83, 55], ⟨467, true, (133451/1000000)⟩⟩, ⟨.polynomial 47, [5, 130, 112], ⟨25, true, (415689/1000000)⟩⟩]
def state5 : List Endpoint := [⟨25, true, (415689/1000000)⟩, ⟨467, true, (133451/1000000)⟩, ⟨178, true, (4007/25000)⟩, ⟨678, true, (78807/500000)⟩, ⟨378, true, (45841/200000)⟩, ⟨78, true, (101679/500000)⟩, ⟨27, true, (229689/1000000)⟩, ⟨69, true, (96793/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨25, true, (415689/1000000)⟩, ⟨467, true, (133451/1000000)⟩, ⟨178, true, (4007/25000)⟩, ⟨678, true, (78807/500000)⟩, ⟨378, true, (45841/200000)⟩, ⟨78, true, (101679/500000)⟩, ⟨27, true, (229689/1000000)⟩, ⟨69, true, (96793/500000)⟩, ⟨47, true, (72069/500000)⟩, ⟨268, true, (643/6250)⟩, ⟨167, true, (140041/1000000)⟩, ⟨169, true, (186657/1000000)⟩, ⟨456, true, (102701/500000)⟩, ⟨46, true, (78953/500000)⟩, ⟨479, true, (13853/125000)⟩, ⟨279, true, (175793/1000000)⟩, ⟨248, true, (2999/20000)⟩, ⟨48, true, (107763/500000)⟩, ⟨179, true, (124981/1000000)⟩, ⟨79, true, (14361/100000)⟩, ⟨67, true, (135077/1000000)⟩, ⟨15, true, (68023/500000)⟩, ⟨18, true, (78529/500000)⟩, ⟨14, true, (48099/250000)⟩, ⟨157, true, (6521/62500)⟩, ⟨457, true, (116729/1000000)⟩, ⟨357, true, (155153/1000000)⟩, ⟨148, true, (220799/1000000)⟩, ⟨368, true, (48169/500000)⟩, ⟨356, true, (40453/250000)⟩, ⟨346, true, (77309/500000)⟩, ⟨36, true, (24069/250000)⟩, ⟨126, true, (44597/250000)⟩, ⟨269, true, (4871/31250)⟩, ⟨26, true, (120697/1000000)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨145, false, (60125785743/125000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨138, false, (1023482721/1953125000)⟩, ⟨358, false, (43071/125000)⟩, ⟨135, false, (395113/500000)⟩, ⟨349, false, (633220420129/1000000000000)⟩, ⟨347, false, (5925726307/16000000000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨249, false, (198264195317/250000000000)⟩, ⟨247, false, (59172824199/125000000000)⟩, ⟨124, false, (758454202327/1000000000000)⟩, ⟨245, false, (290266209441/500000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨49, false, (16236100023/25000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨34, false, (315279607423/500000000000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨28, false, (62599831403/125000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨24, false, (35986863317/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7023307601/31250000000)⟩, ⟨134, true, (64874214257/125000000000)⟩, ⟨345, true, (104887/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (318459045551/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (9211897153/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (471724453/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (259766522301/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (184720392577/500000000000)⟩, ⟨37, true, (334823941249/1000000000000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (1329394577/3125000000)⟩, ⟨29, true, (23611848083/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 36, 37, 38, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 83, 84, 85, 86, 90, 91, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 116, 117, 119, 120, 121, 122, 126, 127, 128, 130, 131, 134, 136, 137, 138, 139, 141, 143] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [34, 91, 9], ⟨28, true, (316577/1000000)⟩⟩, ⟨.polynomial 49, [32, 92, 29], ⟨38, true, (142807/500000)⟩⟩, ⟨.polynomial 50, [33, 9, 73], ⟨39, true, (191431/500000)⟩⟩, ⟨.polynomial 51, [98, 23, 68], ⟨56, true, (321077/1000000)⟩⟩, ⟨.polynomial 52, [9, 23, 65], ⟨89, true, (13749/31250)⟩⟩, ⟨.polynomial 53, [94, 88, 34], ⟨235, true, (86953/250000)⟩⟩, ⟨.polynomial 54, [95, 39, 77], ⟨239, true, (21367/62500)⟩⟩, ⟨.polynomial 55, [92, 90, 19], ⟨245, true, (195701/500000)⟩⟩]
def state6 : List Endpoint := [⟨245, true, (195701/500000)⟩, ⟨239, true, (21367/62500)⟩, ⟨235, true, (86953/250000)⟩, ⟨89, true, (13749/31250)⟩, ⟨56, true, (321077/1000000)⟩, ⟨39, true, (191431/500000)⟩, ⟨38, true, (142807/500000)⟩, ⟨28, true, (316577/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [93, 88, 9], ⟨247, true, (319451/1000000)⟩⟩, ⟨.polynomial 57, [91, 24, 72], ⟨259, true, (361793/1000000)⟩⟩, ⟨.polynomial 58, [86, 80, 24], ⟨349, true, (428569/1000000)⟩⟩, ⟨.polynomial 59, [37, 81, 74], ⟨359, true, (341153/1000000)⟩⟩, ⟨.polynomial 60, [85, 84, 22], ⟨137, true, (326041/1000000)⟩⟩, ⟨.polynomial 61, [86, 84, 24], ⟨139, true, (372657/1000000)⟩⟩, ⟨.polynomial 62, [18, 84, 75], ⟨389, true, (83041/200000)⟩⟩, ⟨.polynomial 63, [40, 82, 39], ⟨145, true, (62813/200000)⟩⟩]
def state7 : List Endpoint := [⟨145, true, (62813/200000)⟩, ⟨389, true, (83041/200000)⟩, ⟨139, true, (372657/1000000)⟩, ⟨137, true, (326041/1000000)⟩, ⟨359, true, (341153/1000000)⟩, ⟨349, true, (428569/1000000)⟩, ⟨259, true, (361793/1000000)⟩, ⟨247, true, (319451/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [17, 30, 78], ⟨469, true, (13491/40000)⟩⟩, ⟨.polynomial 65, [41, 82, 27], ⟨156, true, (337377/1000000)⟩⟩, ⟨.polynomial 66, [20, 36, 79], ⟨189, true, (378261/1000000)⟩⟩, ⟨.polynomial 67, [22, 81, 80], ⟨689, true, (171807/500000)⟩⟩, ⟨.polynomial 68, [10, 79], ⟨59, true, (153157/1000000)⟩⟩, ⟨.polynomial 69, [1, 56], ⟨168, true, (162433/1000000)⟩⟩, ⟨.polynomial 70, [16, 73], ⟨234, true, (30087/200000)⟩⟩, ⟨.polynomial 71, [11, 61], ⟨589, true, (84747/500000)⟩⟩]
def state8 : List Endpoint := [⟨589, true, (84747/500000)⟩, ⟨234, true, (30087/200000)⟩, ⟨168, true, (162433/1000000)⟩, ⟨59, true, (153157/1000000)⟩, ⟨689, true, (171807/500000)⟩, ⟨189, true, (378261/1000000)⟩, ⟨156, true, (337377/1000000)⟩, ⟨469, true, (13491/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 72, [45], ⟨13, true, (68023/500000)⟩⟩, ⟨.polynomial 73, [9], ⟨134, false, (137187/200000)⟩⟩, ⟨.polynomial 74, [100], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [87, 112, 40, 61, 25, 114, 102], ⟨368, true, (12411/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [87, 110, 123, 34, 126, 22], ⟨357, true, (32847/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [88, 111, 124, 35, 46, 45, 98], ⟨478, true, (121293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [88, 39, 121, 64, 53, 116, 57], ⟨146, true, (68249/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [89, 40, 122, 65, 39, 22, 1], ⟨467, true, (5087/31250)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (5087/31250)⟩, ⟨146, true, (68249/250000)⟩, ⟨478, true, (121293/1000000)⟩, ⟨357, true, (32847/200000)⟩, ⟨368, true, (12411/100000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (137187/200000)⟩, ⟨13, true, (68023/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [87, 3, 127, 129, 53, 106], ⟨157, true, (2199/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [87, 5, 124, 64, 126, 20, 35], ⟨167, true, (78761/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,9, true⟩, [88, 6, 125, 65, 126, 20, 15], ⟨169, true, (215561/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 3,1, false⟩, [87, 96, 54, 40, 10, 76, 75], ⟨137, false, (463667/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 7, 4,5, false⟩, [88, 97, 55, 41, 132, 105, 104], ⟨457, true, (128237/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,1, true⟩, [88, 49, 120, 122, 138, 60, 58], ⟨16, true, (57909/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [88, 7, 70, 123, 85, 74], ⟨169, false, (184743/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [88, 7, 119, 124, 123, 54], ⟨269, true, (85439/500000)⟩⟩]
def state10 : List Endpoint := [⟨269, true, (85439/500000)⟩, ⟨169, false, (184743/500000)⟩, ⟨16, true, (57909/500000)⟩, ⟨457, true, (128237/1000000)⟩, ⟨137, false, (463667/1000000)⟩, ⟨169, true, (215561/1000000)⟩, ⟨167, true, (78761/500000)⟩, ⟨157, true, (2199/20000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨269, true, (85439/500000)⟩, ⟨169, false, (184743/500000)⟩, ⟨16, true, (57909/500000)⟩, ⟨457, true, (128237/1000000)⟩, ⟨137, false, (463667/1000000)⟩, ⟨169, true, (215561/1000000)⟩, ⟨167, true, (78761/500000)⟩, ⟨157, true, (2199/20000)⟩, ⟨467, true, (5087/31250)⟩, ⟨146, true, (68249/250000)⟩, ⟨478, true, (121293/1000000)⟩, ⟨357, true, (32847/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (137187/200000)⟩, ⟨13, true, (68023/500000)⟩, ⟨589, true, (84747/500000)⟩, ⟨234, true, (30087/200000)⟩, ⟨168, true, (162433/1000000)⟩, ⟨59, true, (153157/1000000)⟩, ⟨689, true, (171807/500000)⟩, ⟨189, true, (378261/1000000)⟩, ⟨156, true, (337377/1000000)⟩, ⟨469, true, (13491/40000)⟩, ⟨145, true, (62813/200000)⟩, ⟨389, true, (83041/200000)⟩, ⟨139, true, (372657/1000000)⟩, ⟨359, true, (341153/1000000)⟩, ⟨349, true, (428569/1000000)⟩, ⟨245, true, (195701/500000)⟩, ⟨239, true, (21367/62500)⟩, ⟨89, true, (13749/31250)⟩, ⟨56, true, (321077/1000000)⟩, ⟨39, true, (191431/500000)⟩, ⟨28, true, (316577/1000000)⟩, ⟨25, true, (415689/1000000)⟩, ⟨178, true, (4007/25000)⟩, ⟨378, true, (45841/200000)⟩, ⟨46, true, (78953/500000)⟩, ⟨479, true, (13853/125000)⟩, ⟨248, true, (2999/20000)⟩, ⟨48, true, (107763/500000)⟩, ⟨15, true, (68023/500000)⟩, ⟨18, true, (78529/500000)⟩, ⟨14, true, (48099/250000)⟩, ⟨148, true, (220799/1000000)⟩, ⟨356, true, (40453/250000)⟩, ⟨346, true, (77309/500000)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨145, false, (60125785743/125000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨138, false, (1023482721/1953125000)⟩, ⟨358, false, (43071/125000)⟩, ⟨135, false, (395113/500000)⟩, ⟨349, false, (633220420129/1000000000000)⟩, ⟨347, false, (5925726307/16000000000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨249, false, (198264195317/250000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨49, false, (16236100023/25000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨34, false, (315279607423/500000000000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨28, false, (62599831403/125000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (64874214257/125000000000)⟩, ⟨345, true, (104887/500000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (318459045551/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (9211897153/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨123, true, (471724453/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (259766522301/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (184720392577/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (1329394577/3125000000)⟩, ⟨29, true, (23611848083/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 33, 35, 36, 37, 39, 40, 42, 44, 53, 54, 56, 57, 61, 62, 63, 67, 69, 70, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 134, 135, 136, 138, 139, 140, 141, 142] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [60, 22, 0, 91, 39, 85], ⟨268, true, (113693/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [61, 23, 1, 92, 94, 83, 25], ⟨368, true, (4087/31250)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [60, 21, 2, 1, 30, 78, 77], ⟨456, true, (110741/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 12, 83, 49, 15, 52], ⟨456, false, (17307/50000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [59, 25, 84, 49, 105, 18], ⟨36, true, (109533/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [9, 11, 84, 85, 100, 99], ⟨236, true, (46903/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [10, 12, 85, 86, 19, 80], ⟨146, false, (392119/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 13, 86, 87, 89, 51, 17], ⟨468, true, (31077/250000)⟩⟩]
def state11 : List Endpoint := [⟨468, true, (31077/250000)⟩, ⟨146, false, (392119/1000000)⟩, ⟨236, true, (46903/500000)⟩, ⟨36, true, (109533/1000000)⟩, ⟨456, false, (17307/50000)⟩, ⟨456, true, (110741/500000)⟩, ⟨368, true, (4087/31250)⟩, ⟨268, true, (113693/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 1,8, false⟩, [12, 14, 87, 88, 61, 43], ⟨168, false, (4401/15625)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [62, 26, 7, 89, 114, 113, 42], ⟨26, true, (66339/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 8,9, true⟩, [63, 27, 8, 90, 60, 57], ⟨689, false, (436033/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 0,5, false⟩, [63, 16, 89, 91, 75, 52, 29], ⟨56, false, (479297/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [64, 17, 90, 92, 95, 39], ⟨346, true, (78791/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [65, 18, 91, 93, 94, 39], ⟨356, true, (172149/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,9, true⟩, [66, 19, 92, 94, 70, 62], ⟨469, false, (49279/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [67, 20, 93, 95, 70, 88], ⟨156, false, (255963/500000)⟩⟩]
def state12 : List Endpoint := [⟨156, false, (255963/500000)⟩, ⟨469, false, (49279/100000)⟩, ⟨356, true, (172149/1000000)⟩, ⟨346, true, (78791/500000)⟩, ⟨56, false, (479297/1000000)⟩, ⟨689, false, (436033/1000000)⟩, ⟨26, true, (66339/500000)⟩, ⟨168, false, (4401/15625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [66, 85, 93, 52, 48, 46], ⟨79, true, (74331/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,4, true⟩, [67, 86, 94, 53, 33, 56, 77], ⟨247, false, (22611/50000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,8, true⟩, [68, 87, 95, 54, 111, 76], ⟨278, false, (3943/8000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [69, 88, 96, 55, 48, 104], ⟨279, true, (11697/62500)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 3,1, false⟩, [70, 89, 97, 56, 73, 72], ⟨137, false, (225913/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 4,1, false⟩, [71, 90, 98, 57, 104, 65, 69], ⟨147, false, (135863/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [72, 91, 99, 58, 47, 42], ⟨179, true, (135669/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [72, 30, 97, 26, 60, 54, 25], ⟨67, true, (41281/250000)⟩⟩]
def state13 : List Endpoint := [⟨67, true, (41281/250000)⟩, ⟨179, true, (135669/1000000)⟩, ⟨147, false, (135863/1000000)⟩, ⟨137, false, (225913/500000)⟩, ⟨279, true, (11697/62500)⟩, ⟨278, false, (3943/8000)⟩, ⟨247, false, (22611/50000)⟩, ⟨79, true, (74331/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [73, 31, 98, 27, 64, 122, 66], ⟨78, true, (48101/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [73, 2, 63, 99, 17, 42, 44], ⟨678, true, (22831/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 96, 64, 34, 69, 28, 123], ⟨17, true, (116889/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [11, 33, 99, 34, 111, 110, 14], ⟨347, true, (119649/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [12, 34, 100, 35, 104, 72, 20], ⟨478, true, (122941/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [76, 98, 6, 64, 52, 105, 104], ⟨457, true, (65557/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [19, 99, 100, 4, 67, 70, 92], ⟨47, false, (292761/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 5,9, false⟩, [20, 100, 101, 5, 102, 46], ⟨579, true, (95657/1000000)⟩⟩]
def state14 : List Endpoint := [⟨579, true, (95657/1000000)⟩, ⟨47, false, (292761/1000000)⟩, ⟨457, true, (65557/500000)⟩, ⟨478, true, (122941/1000000)⟩, ⟨347, true, (119649/500000)⟩, ⟨17, true, (116889/1000000)⟩, ⟨678, true, (22831/125000)⟩, ⟨78, true, (48101/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨579, true, (95657/1000000)⟩, ⟨47, false, (292761/1000000)⟩, ⟨457, true, (65557/500000)⟩, ⟨478, true, (122941/1000000)⟩, ⟨347, true, (119649/500000)⟩, ⟨17, true, (116889/1000000)⟩, ⟨678, true, (22831/125000)⟩, ⟨78, true, (48101/200000)⟩, ⟨67, true, (41281/250000)⟩, ⟨179, true, (135669/1000000)⟩, ⟨147, false, (135863/1000000)⟩, ⟨137, false, (225913/500000)⟩, ⟨279, true, (11697/62500)⟩, ⟨278, false, (3943/8000)⟩, ⟨247, false, (22611/50000)⟩, ⟨79, true, (74331/500000)⟩, ⟨356, true, (172149/1000000)⟩, ⟨346, true, (78791/500000)⟩, ⟨56, false, (479297/1000000)⟩, ⟨689, false, (436033/1000000)⟩, ⟨26, true, (66339/500000)⟩, ⟨168, false, (4401/15625)⟩, ⟨146, false, (392119/1000000)⟩, ⟨236, true, (46903/500000)⟩, ⟨36, true, (109533/1000000)⟩, ⟨456, false, (17307/50000)⟩, ⟨456, true, (110741/500000)⟩, ⟨368, true, (4087/31250)⟩, ⟨268, true, (113693/1000000)⟩, ⟨169, false, (184743/500000)⟩, ⟨169, true, (215561/1000000)⟩, ⟨167, true, (78761/500000)⟩, ⟨157, true, (2199/20000)⟩, ⟨467, true, (5087/31250)⟩, ⟨146, true, (68249/250000)⟩, ⟨357, true, (32847/200000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (137187/200000)⟩, ⟨13, true, (68023/500000)⟩, ⟨168, true, (162433/1000000)⟩, ⟨389, true, (83041/200000)⟩, ⟨25, true, (415689/1000000)⟩, ⟨46, true, (78953/500000)⟩, ⟨479, true, (13853/125000)⟩, ⟨15, true, (68023/500000)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨145, false, (60125785743/125000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨138, false, (1023482721/1953125000)⟩, ⟨358, false, (43071/125000)⟩, ⟨135, false, (395113/500000)⟩, ⟨349, false, (633220420129/1000000000000)⟩, ⟨347, false, (5925726307/16000000000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨249, false, (198264195317/250000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨49, false, (16236100023/25000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨34, false, (315279607423/500000000000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨28, false, (62599831403/125000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (104887/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (318459045551/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (9211897153/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (471724453/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (184720392577/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (1329394577/3125000000)⟩, ⟨29, true, (23611848083/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 37, 38, 39, 40, 41, 43, 44, 45, 46, 49, 56, 66, 69, 70, 73, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 129, 131, 132, 133, 134, 135, 136, 137] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [19, 67, 68, 6, 39, 45], ⟨178, false, (137333/500000)⟩⟩, ⟨.polynomial 75, [21, 91, 29], ⟨28, true, (339371/1000000)⟩⟩, ⟨.polynomial 76, [26, 10, 78], ⟨37, true, (367657/1000000)⟩⟩, ⟨.polynomial 77, [27, 93, 30], ⟨38, true, (333317/1000000)⟩⟩, ⟨.polynomial 78, [96, 12, 73], ⟨56, true, (87781/250000)⟩⟩, ⟨.polynomial 79, [12, 20, 72], ⟨89, true, (482167/1000000)⟩⟩, ⟨.polynomial 80, [29, 90, 22], ⟨235, true, (71791/200000)⟩⟩, ⟨.polynomial 81, [30, 88, 83], ⟨237, true, (139903/500000)⟩⟩]
def state15 : List Endpoint := [⟨237, true, (139903/500000)⟩, ⟨235, true, (71791/200000)⟩, ⟨89, true, (482167/1000000)⟩, ⟨56, true, (87781/250000)⟩, ⟨38, true, (333317/1000000)⟩, ⟨37, true, (367657/1000000)⟩, ⟨28, true, (339371/1000000)⟩, ⟨178, false, (137333/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 1, [94, 92, 34], ⟨245, true, (203741/500000)⟩⟩, ⟨.polynomial 82, [95, 90, 42], ⟨247, true, (21799/62500)⟩⟩, ⟨.polynomial 83, [91, 38, 16], ⟨278, true, (389341/1000000)⟩⟩, ⟨.polynomial 84, [28, 88, 45], ⟨134, true, (261789/500000)⟩⟩, ⟨.polynomial 3, [16, 86, 55], ⟨349, true, (221561/500000)⟩⟩, ⟨.polynomial 85, [48, 87, 13], ⟨359, true, (88223/250000)⟩⟩, ⟨.polynomial 4, [91, 90, 45], ⟨137, true, (171761/500000)⟩⟩, ⟨.polynomial 4, [26, 92, 91], ⟨167, false, (132913/500000)⟩⟩]
def state16 : List Endpoint := [⟨167, false, (132913/500000)⟩, ⟨137, true, (171761/500000)⟩, ⟨359, true, (88223/250000)⟩, ⟨349, true, (221561/500000)⟩, ⟨134, true, (261789/500000)⟩, ⟨278, true, (389341/1000000)⟩, ⟨247, true, (21799/62500)⟩, ⟨245, true, (203741/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 86, [93, 43, 55], ⟨138, true, (386217/1000000)⟩⟩, ⟨.polynomial 5, [94, 92, 47], ⟨139, true, (401561/1000000)⟩⟩, ⟨.polynomial 87, [20, 89, 50], ⟨145, true, (20879/62500)⟩⟩, ⟨.polynomial 88, [90, 62, 28], ⟨149, true, (339493/1000000)⟩⟩, ⟨.polynomial 89, [53, 63, 88], ⟨469, true, (22913/62500)⟩⟩, ⟨.polynomial 90, [90, 21, 89], ⟨569, true, (281657/1000000)⟩⟩, ⟨.polynomial 91, [28, 90, 89], ⟨689, true, (46081/125000)⟩⟩, ⟨.polynomial 92, [120, 17, 21, 114, 87], ⟨18, true, (95007/500000)⟩⟩]
def state17 : List Endpoint := [⟨18, true, (95007/500000)⟩, ⟨689, true, (46081/125000)⟩, ⟨569, true, (281657/1000000)⟩, ⟨469, true, (22913/62500)⟩, ⟨149, true, (339493/1000000)⟩, ⟨145, true, (20879/62500)⟩, ⟨139, true, (401561/1000000)⟩, ⟨138, true, (386217/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 11, [111, 105, 110, 106, 38], ⟨126, true, (11671/62500)⟩⟩, ⟨.polynomial 93, [111, 37, 110, 106, 39], ⟨269, true, (18121/100000)⟩⟩, ⟨.polynomial 12, [120, 105, 22, 106, 89], ⟨358, true, (53311/250000)⟩⟩, ⟨.polynomial 13, [121, 104, 65, 43, 80], ⟨36, true, (6957/62500)⟩⟩, ⟨.polynomial 94, [21, 107, 116, 108, 80], ⟨234, true, (153501/1000000)⟩⟩, ⟨.polynomial 95, [107, 105, 64, 106, 40], ⟨356, true, (176651/1000000)⟩⟩, ⟨.polynomial 96, [125, 103, 123, 109, 66], ⟨48, true, (241571/1000000)⟩⟩, ⟨.polynomial 97, [2, 104, 22, 110, 67], ⟨248, true, (85247/500000)⟩⟩]
def state18 : List Endpoint := [⟨248, true, (85247/500000)⟩, ⟨48, true, (241571/1000000)⟩, ⟨356, true, (176651/1000000)⟩, ⟨234, true, (153501/1000000)⟩, ⟨36, true, (6957/62500)⟩, ⟨358, true, (53311/250000)⟩, ⟨269, true, (18121/100000)⟩, ⟨126, true, (11671/62500)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 17, [20, 105, 111, 13, 68], ⟨148, true, (52131/200000)⟩⟩, ⟨.polynomial 18, [112, 105, 20, 106, 69], ⟨489, true, (162939/1000000)⟩⟩, ⟨.polynomial 19, [128, 117, 126, 27, 100], ⟨357, true, (20749/125000)⟩⟩, ⟨.polynomial 21, [79, 0, 127, 113, 97], ⟨157, true, (27563/250000)⟩⟩, ⟨.polynomial 98, [130, 105, 128, 6, 54], ⟨357, true, (21117/125000)⟩⟩, ⟨.polynomial 99, [10, 109, 23, 110, 73], ⟨589, true, (8603/50000)⟩⟩, ⟨.polynomial 22, [135, 18, 129, 125, 95], ⟨14, true, (51449/250000)⟩⟩, ⟨.polynomial 24, [77, 109, 130, 117, 89], ⟨15, true, (138039/1000000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (138039/1000000)⟩, ⟨14, true, (51449/250000)⟩, ⟨589, true, (8603/50000)⟩, ⟨357, true, (21117/125000)⟩, ⟨157, true, (27563/250000)⟩, ⟨357, true, (20749/125000)⟩, ⟨489, true, (162939/1000000)⟩, ⟨148, true, (52131/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨15, true, (138039/1000000)⟩, ⟨14, true, (51449/250000)⟩, ⟨589, true, (8603/50000)⟩, ⟨357, true, (21117/125000)⟩, ⟨157, true, (27563/250000)⟩, ⟨489, true, (162939/1000000)⟩, ⟨148, true, (52131/200000)⟩, ⟨248, true, (85247/500000)⟩, ⟨48, true, (241571/1000000)⟩, ⟨356, true, (176651/1000000)⟩, ⟨36, true, (6957/62500)⟩, ⟨358, true, (53311/250000)⟩, ⟨269, true, (18121/100000)⟩, ⟨126, true, (11671/62500)⟩, ⟨18, true, (95007/500000)⟩, ⟨689, true, (46081/125000)⟩, ⟨569, true, (281657/1000000)⟩, ⟨469, true, (22913/62500)⟩, ⟨149, true, (339493/1000000)⟩, ⟨139, true, (401561/1000000)⟩, ⟨138, true, (386217/1000000)⟩, ⟨167, false, (132913/500000)⟩, ⟨137, true, (171761/500000)⟩, ⟨134, true, (261789/500000)⟩, ⟨278, true, (389341/1000000)⟩, ⟨247, true, (21799/62500)⟩, ⟨245, true, (203741/500000)⟩, ⟨237, true, (139903/500000)⟩, ⟨89, true, (482167/1000000)⟩, ⟨56, true, (87781/250000)⟩, ⟨37, true, (367657/1000000)⟩, ⟨178, false, (137333/500000)⟩, ⟨47, false, (292761/1000000)⟩, ⟨457, true, (65557/500000)⟩, ⟨478, true, (122941/1000000)⟩, ⟨17, true, (116889/1000000)⟩, ⟨78, true, (48101/200000)⟩, ⟨67, true, (41281/250000)⟩, ⟨147, false, (135863/1000000)⟩, ⟨137, false, (225913/500000)⟩, ⟨278, false, (3943/8000)⟩, ⟨247, false, (22611/50000)⟩, ⟨689, false, (436033/1000000)⟩, ⟨168, false, (4401/15625)⟩, ⟨146, false, (392119/1000000)⟩, ⟨456, false, (17307/50000)⟩, ⟨169, false, (184743/500000)⟩, ⟨467, true, (5087/31250)⟩, ⟨146, true, (68249/250000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (137187/200000)⟩, ⟨13, true, (68023/500000)⟩, ⟨168, true, (162433/1000000)⟩, ⟨389, true, (83041/200000)⟩, ⟨25, true, (415689/1000000)⟩, ⟨46, true, (78953/500000)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨145, false, (60125785743/125000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨138, false, (1023482721/1953125000)⟩, ⟨358, false, (43071/125000)⟩, ⟨135, false, (395113/500000)⟩, ⟨349, false, (633220420129/1000000000000)⟩, ⟨347, false, (5925726307/16000000000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨249, false, (198264195317/250000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨49, false, (16236100023/25000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨28, false, (62599831403/125000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (104887/500000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (9211897153/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (471724453/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (23611848083/125000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 28, 29, 30, 31, 32, 34, 35, 37, 39, 41, 42, 43, 45, 47, 48, 50, 51, 53, 54, 59, 61, 62, 65, 69, 73, 74, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 136, 137, 138] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 100, [22, 6, 20, 81, 50], ⟨178, true, (91451/500000)⟩⟩, ⟨.polynomial 101, [56, 94, 30, 96, 46], ⟨26, true, (34191/250000)⟩⟩, ⟨.polynomial 102, [15, 88, 93, 89, 23], ⟨236, true, (48933/500000)⟩⟩, ⟨.polynomial 103, [90, 18, 88, 55, 49], ⟨368, true, (133673/1000000)⟩⟩, ⟨.polynomial 27, [34, 81, 40, 88, 64], ⟨79, true, (172837/1000000)⟩⟩, ⟨.polynomial 104, [32, 82, 29, 89, 65], ⟨279, true, (190169/1000000)⟩⟩, ⟨.polynomial 28, [28, 83, 90, 5, 66], ⟨179, true, (149607/1000000)⟩⟩, ⟨.polynomial 105, [110, 25, 107, 101, 78], ⟨129, true, (49531/250000)⟩⟩]
def state20 : List Endpoint := [⟨129, true, (49531/250000)⟩, ⟨179, true, (149607/1000000)⟩, ⟨279, true, (190169/1000000)⟩, ⟨79, true, (172837/1000000)⟩, ⟨368, true, (133673/1000000)⟩, ⟨236, true, (48933/500000)⟩, ⟨26, true, (34191/250000)⟩, ⟨178, true, (91451/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [102, 85, 2, 13, 75], ⟨479, true, (59851/500000)⟩⟩, ⟨.polynomial 106, [25, 86, 11, 87, 51], ⟨579, true, (96771/1000000)⟩⟩, ⟨.polynomial 33, [100, 109, 93, 20, 99, 39, 73], ⟨46, true, (181431/1000000)⟩⟩, ⟨.polynomial 107, [98, 47, 97, 25, 33, 110, 83], ⟨167, true, (164997/1000000)⟩⟩, ⟨.polynomial 36, [99, 40, 97, 26, 31, 111, 84], ⟨169, true, (114441/500000)⟩⟩, ⟨.polynomial 38, [96, 10, 24, 108, 102, 106, 62], ⟨268, true, (122817/1000000)⟩⟩, ⟨.polynomial 39, [15, 17, 95, 116, 49, 104, 78], ⟨47, true, (1567/10000)⟩⟩, ⟨.polynomial 40, [114, 34, 30, 66, 43, 102, 77], ⟨69, true, (50509/200000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (50509/200000)⟩, ⟨47, true, (1567/10000)⟩, ⟨268, true, (122817/1000000)⟩, ⟨169, true, (114441/500000)⟩, ⟨167, true, (164997/1000000)⟩, ⟨46, true, (181431/1000000)⟩, ⟨579, true, (96771/1000000)⟩, ⟨479, true, (59851/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 108, [97, 12, 50, 103, 22, 102, 47], ⟨346, true, (175143/1000000)⟩⟩, ⟨.polynomial 41, [71, 98, 109, 18, 118, 113, 75], ⟨27, true, (234149/1000000)⟩⟩, ⟨.polynomial 42, [95, 19, 46, 99, 13, 24, 75], ⟨78, true, (258359/1000000)⟩⟩, ⟨.polynomial 43, [96, 42, 72, 100, 103, 25, 76], ⟨378, true, (132161/500000)⟩⟩, ⟨.polynomial 44, [97, 68, 35, 101, 98, 26, 77], ⟨678, true, (198841/1000000)⟩⟩, ⟨.polynomial 109, [125, 38, 13, 10, 121, 116, 65], ⟨29, true, (200677/1000000)⟩⟩, ⟨.polynomial 110, [126, 13, 122, 47, 0, 103, 54], ⟨129, true, (212569/1000000)⟩⟩, ⟨.polynomial 45, [106, 45, 34, 104, 112, 27, 54], ⟨345, true, (225847/1000000)⟩⟩]
def state22 : List Endpoint := [⟨345, true, (225847/1000000)⟩, ⟨129, true, (212569/1000000)⟩, ⟨29, true, (200677/1000000)⟩, ⟨678, true, (198841/1000000)⟩, ⟨378, true, (132161/500000)⟩, ⟨78, true, (258359/1000000)⟩, ⟨27, true, (234149/1000000)⟩, ⟨346, true, (175143/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [107, 46, 35, 105, 113, 28, 73], ⟨178, true, (202721/1000000)⟩⟩, ⟨.polynomial 111, [129, 40, 2, 124, 125, 11, 68], ⟨29, true, (116229/500000)⟩⟩, ⟨.polynomial 111, [130, 41, 3, 125, 126, 12, 100], ⟨168, true, (40709/250000)⟩⟩, ⟨.polynomial 112, [53, 42, 120, 32, 122, 29, 94], ⟨456, true, (22727/100000)⟩⟩, ⟨.polynomial 113, [51, 105, 109, 81, 50, 33, 84], ⟨347, true, (33203/125000)⟩⟩, ⟨.polynomial 47, [11, 130, 121], ⟨25, true, (420149/1000000)⟩⟩, ⟨.polynomial 48, [28, 129, 16], ⟨28, true, (352581/1000000)⟩⟩, ⟨.polynomial 114, [41, 68, 117], ⟨37, true, (92359/250000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (92359/250000)⟩, ⟨28, true, (352581/1000000)⟩, ⟨25, true, (420149/1000000)⟩, ⟨347, true, (33203/125000)⟩, ⟨456, true, (22727/100000)⟩, ⟨168, true, (40709/250000)⟩, ⟨29, true, (116229/500000)⟩, ⟨178, true, (202721/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨37, true, (92359/250000)⟩, ⟨28, true, (352581/1000000)⟩, ⟨25, true, (420149/1000000)⟩, ⟨347, true, (33203/125000)⟩, ⟨456, true, (22727/100000)⟩, ⟨168, true, (40709/250000)⟩, ⟨29, true, (116229/500000)⟩, ⟨178, true, (202721/1000000)⟩, ⟨345, true, (225847/1000000)⟩, ⟨678, true, (198841/1000000)⟩, ⟨378, true, (132161/500000)⟩, ⟨78, true, (258359/1000000)⟩, ⟨27, true, (234149/1000000)⟩, ⟨346, true, (175143/1000000)⟩, ⟨69, true, (50509/200000)⟩, ⟨47, true, (1567/10000)⟩, ⟨268, true, (122817/1000000)⟩, ⟨169, true, (114441/500000)⟩, ⟨167, true, (164997/1000000)⟩, ⟨46, true, (181431/1000000)⟩, ⟨579, true, (96771/1000000)⟩, ⟨479, true, (59851/500000)⟩, ⟨179, true, (149607/1000000)⟩, ⟨279, true, (190169/1000000)⟩, ⟨79, true, (172837/1000000)⟩, ⟨368, true, (133673/1000000)⟩, ⟨236, true, (48933/500000)⟩, ⟨26, true, (34191/250000)⟩, ⟨15, true, (138039/1000000)⟩, ⟨14, true, (51449/250000)⟩, ⟨357, true, (21117/125000)⟩, ⟨157, true, (27563/250000)⟩, ⟨489, true, (162939/1000000)⟩, ⟨148, true, (52131/200000)⟩, ⟨248, true, (85247/500000)⟩, ⟨48, true, (241571/1000000)⟩, ⟨356, true, (176651/1000000)⟩, ⟨36, true, (6957/62500)⟩, ⟨269, true, (18121/100000)⟩, ⟨18, true, (95007/500000)⟩, ⟨247, true, (21799/62500)⟩, ⟨56, true, (87781/250000)⟩, ⟨457, true, (65557/500000)⟩, ⟨17, true, (116889/1000000)⟩, ⟨147, false, (135863/1000000)⟩, ⟨137, false, (225913/500000)⟩, ⟨278, false, (3943/8000)⟩, ⟨247, false, (22611/50000)⟩, ⟨689, false, (436033/1000000)⟩, ⟨467, true, (5087/31250)⟩, ⟨146, true, (68249/250000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨138, false, (1023482721/1953125000)⟩, ⟨358, false, (43071/125000)⟩, ⟨349, false, (633220420129/1000000000000)⟩, ⟨347, false, (5925726307/16000000000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨249, false, (198264195317/250000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨49, false, (16236100023/25000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨28, false, (62599831403/125000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (9211897153/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (471724453/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 44, 46, 57, 61, 65, 67, 70, 71, 72, 73, 74, 79, 80, 81, 88, 89, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 136, 137] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 50, [37, 14, 79], ⟨39, true, (456857/1000000)⟩⟩, ⟨.polynomial 115, [16, 25, 22], ⟨49, true, (449239/1000000)⟩⟩, ⟨.polynomial 52, [13, 26, 73], ⟨89, true, (131049/250000)⟩⟩, ⟨.polynomial 116, [29, 87, 83], ⟨237, true, (141933/500000)⟩⟩, ⟨.polynomial 54, [30, 42, 83], ⟨239, true, (93019/250000)⟩⟩, ⟨.polynomial 55, [93, 91, 9], ⟨245, true, (41327/100000)⟩⟩, ⟨.polynomial 117, [90, 22, 15], ⟨278, true, (207329/500000)⟩⟩, ⟨.polynomial 118, [0, 30, 78], ⟨289, true, (697827/1000000)⟩⟩]
def state24 : List Endpoint := [⟨289, true, (697827/1000000)⟩, ⟨278, true, (207329/500000)⟩, ⟨245, true, (41327/100000)⟩, ⟨239, true, (93019/250000)⟩, ⟨237, true, (141933/500000)⟩, ⟨89, true, (131049/250000)⟩, ⟨49, true, (449239/1000000)⟩, ⟨39, true, (456857/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 119, [21, 89, 58], ⟨134, true, (541139/1000000)⟩⟩, ⟨.polynomial 58, [12, 87, 30], ⟨349, true, (239163/500000)⟩⟩, ⟨.polynomial 59, [40, 88, 30], ⟨359, true, (358707/1000000)⟩⟩, ⟨.polynomial 60, [92, 91, 29], ⟨137, true, (350997/1000000)⟩⟩, ⟨.polynomial 120, [93, 37, 17], ⟨138, true, (389509/1000000)⟩⟩, ⟨.polynomial 61, [94, 92, 30], ⟨139, true, (207441/500000)⟩⟩, ⟨.polynomial 62, [24, 92, 85], ⟨389, true, (225161/500000)⟩⟩, ⟨.polynomial 63, [57, 90, 46], ⟨145, true, (167183/500000)⟩⟩]
def state25 : List Endpoint := [⟨145, true, (167183/500000)⟩, ⟨389, true, (225161/500000)⟩, ⟨139, true, (207441/500000)⟩, ⟨138, true, (389509/1000000)⟩, ⟨137, true, (350997/1000000)⟩, ⟨359, true, (358707/1000000)⟩, ⟨349, true, (239163/500000)⟩, ⟨134, true, (541139/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 64, [65, 37, 88], ⟨469, true, (187743/500000)⟩⟩, ⟨.polynomial 65, [48, 90, 35], ⟨156, true, (368249/1000000)⟩⟩, ⟨.polynomial 121, [91, 38, 90], ⟨569, true, (282771/1000000)⟩⟩, ⟨.polynomial 66, [26, 41, 90], ⟨189, true, (27833/62500)⟩⟩, ⟨.polynomial 67, [29, 92, 91], ⟨689, true, (384841/1000000)⟩⟩, ⟨.polynomial 122, [1, 69], ⟨169, true, (51103/200000)⟩⟩, ⟨.polynomial 69, [1, 74], ⟨168, true, (90961/500000)⟩⟩, ⟨.polynomial 71, [12, 77], ⟨589, true, (35643/200000)⟩⟩]
def state26 : List Endpoint := [⟨589, true, (35643/200000)⟩, ⟨168, true, (90961/500000)⟩, ⟨169, true, (51103/200000)⟩, ⟨689, true, (384841/1000000)⟩, ⟨189, true, (27833/62500)⟩, ⟨569, true, (282771/1000000)⟩, ⟨156, true, (368249/1000000)⟩, ⟨469, true, (187743/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 72, [52], ⟨13, true, (138039/1000000)⟩⟩, ⟨.polynomial 73, [9], ⟨134, false, (332817/500000)⟩⟩, ⟨.polynomial 73, [17], ⟨145, false, (458861/1000000)⟩⟩, ⟨.polynomial 74, [35], ⟨135, false, (774153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [98, 113, 122, 40, 63, 62, 105], ⟨478, true, (128637/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [98, 45, 121, 56, 58, 118, 62], ⟨146, true, (73011/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [99, 46, 122, 57, 45, 70, 1], ⟨467, true, (176401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [98, 61, 125, 31, 59, 113], ⟨157, true, (22237/200000)⟩⟩]
def state27 : List Endpoint := [⟨157, true, (22237/200000)⟩, ⟨467, true, (176401/1000000)⟩, ⟨146, true, (73011/250000)⟩, ⟨478, true, (128637/1000000)⟩, ⟨135, false, (774153/1000000)⟩, ⟨145, false, (458861/1000000)⟩, ⟨134, false, (332817/500000)⟩, ⟨13, true, (138039/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [98, 57, 124, 69, 75, 20, 39], ⟨167, true, (188691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [80, 2, 117, 121, 129, 62, 76], ⟨16, true, (121109/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,9, true⟩, [81, 3, 118, 122, 121, 57], ⟨269, true, (181831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [98, 18, 0, 123, 125, 118, 20], ⟨368, true, (67451/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 2,4, true⟩, [82, 45, 52, 120, 83, 70], ⟨246, false, (76141/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [98, 16, 2, 53, 31, 114, 113], ⟨456, true, (247443/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 8, 119, 51, 89, 11], ⟨456, false, (81921/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, true⟩, [13, 9, 120, 52, 98, 92], ⟨469, false, (489177/1000000)⟩⟩]
def state28 : List Endpoint := [⟨469, false, (489177/1000000)⟩, ⟨456, false, (81921/250000)⟩, ⟨456, true, (247443/1000000)⟩, ⟨246, false, (76141/500000)⟩, ⟨368, true, (67451/500000)⟩, ⟨269, true, (181831/1000000)⟩, ⟨16, true, (121109/1000000)⟩, ⟨167, true, (188691/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨469, false, (489177/1000000)⟩, ⟨456, false, (81921/250000)⟩, ⟨456, true, (247443/1000000)⟩, ⟨246, false, (76141/500000)⟩, ⟨368, true, (67451/500000)⟩, ⟨16, true, (121109/1000000)⟩, ⟨167, true, (188691/1000000)⟩, ⟨157, true, (22237/200000)⟩, ⟨467, true, (176401/1000000)⟩, ⟨146, true, (73011/250000)⟩, ⟨135, false, (774153/1000000)⟩, ⟨145, false, (458861/1000000)⟩, ⟨134, false, (332817/500000)⟩, ⟨13, true, (138039/1000000)⟩, ⟨589, true, (35643/200000)⟩, ⟨168, true, (90961/500000)⟩, ⟨169, true, (51103/200000)⟩, ⟨689, true, (384841/1000000)⟩, ⟨189, true, (27833/62500)⟩, ⟨569, true, (282771/1000000)⟩, ⟨156, true, (368249/1000000)⟩, ⟨145, true, (167183/500000)⟩, ⟨389, true, (225161/500000)⟩, ⟨139, true, (207441/500000)⟩, ⟨138, true, (389509/1000000)⟩, ⟨137, true, (350997/1000000)⟩, ⟨349, true, (239163/500000)⟩, ⟨289, true, (697827/1000000)⟩, ⟨239, true, (93019/250000)⟩, ⟨237, true, (141933/500000)⟩, ⟨89, true, (131049/250000)⟩, ⟨49, true, (449239/1000000)⟩, ⟨39, true, (456857/1000000)⟩, ⟨28, true, (352581/1000000)⟩, ⟨25, true, (420149/1000000)⟩, ⟨29, true, (116229/500000)⟩, ⟨178, true, (202721/1000000)⟩, ⟨345, true, (225847/1000000)⟩, ⟨378, true, (132161/500000)⟩, ⟨346, true, (175143/1000000)⟩, ⟨268, true, (122817/1000000)⟩, ⟨46, true, (181431/1000000)⟩, ⟨479, true, (59851/500000)⟩, ⟨14, true, (51449/250000)⟩, ⟨357, true, (21117/125000)⟩, ⟨489, true, (162939/1000000)⟩, ⟨148, true, (52131/200000)⟩, ⟨248, true, (85247/500000)⟩, ⟨48, true, (241571/1000000)⟩, ⟨356, true, (176651/1000000)⟩, ⟨18, true, (95007/500000)⟩, ⟨56, true, (87781/250000)⟩, ⟨457, true, (65557/500000)⟩, ⟨147, false, (135863/1000000)⟩, ⟨137, false, (225913/500000)⟩, ⟨278, false, (3943/8000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨138, false, (1023482721/1953125000)⟩, ⟨358, false, (43071/125000)⟩, ⟨347, false, (5925726307/16000000000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨249, false, (198264195317/250000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨49, false, (16236100023/25000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨28, false, (62599831403/125000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (9211897153/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (471724453/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 35, 36, 37, 38, 39, 41, 42, 46, 47, 48, 50, 53, 56, 59, 61, 69, 70, 72, 73, 74, 75, 76, 79, 81, 82, 84, 85, 86, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [12, 9, 85, 39, 59, 45, 57], ⟨689, false, (215229/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [11, 21, 86, 50, 100, 14], ⟨36, true, (114869/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 9, 27, 46, 103, 36, 102], ⟨27, true, (241327/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [13, 10, 28, 47, 90, 84, 49], ⟨478, true, (25917/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [58, 10, 88, 89, 90, 48], ⟨356, true, (177619/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [59, 11, 89, 90, 17, 84], ⟨146, false, (14899/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [60, 12, 90, 91, 70, 59], ⟨467, false, (245861/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [61, 13, 91, 92, 94, 53, 3], ⟨468, true, (135039/1000000)⟩⟩]
def state29 : List Endpoint := [⟨468, true, (135039/1000000)⟩, ⟨467, false, (245861/1000000)⟩, ⟨146, false, (14899/40000)⟩, ⟨356, true, (177619/1000000)⟩, ⟨478, true, (25917/200000)⟩, ⟨27, true, (241327/1000000)⟩, ⟨36, true, (114869/1000000)⟩, ⟨689, false, (215229/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 1,8, false⟩, [62, 14, 92, 93, 70, 44], ⟨168, false, (16661/62500)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [71, 24, 13, 94, 110, 109, 42], ⟨26, true, (34767/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [71, 26, 93, 95, 34, 32], ⟨368, true, (69833/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [72, 27, 94, 96, 21, 89], ⟨156, false, (501199/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [71, 87, 94, 50, 44, 42], ⟨79, true, (5539/31250)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [72, 88, 95, 51, 41, 40], ⟨279, true, (193301/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 1,9, true⟩, [73, 89, 96, 52, 37, 32], ⟨179, true, (31083/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 22, 94, 67, 56, 66, 20], ⟨67, true, (182343/1000000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (182343/1000000)⟩, ⟨179, true, (31083/200000)⟩, ⟨279, true, (193301/1000000)⟩, ⟨79, true, (5539/31250)⟩, ⟨156, false, (501199/1000000)⟩, ⟨368, true, (69833/500000)⟩, ⟨26, true, (34767/250000)⟩, ⟨168, false, (16661/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [74, 1, 58, 95, 59, 47], ⟨47, true, (39343/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [75, 2, 59, 96, 65, 67, 47], ⟨78, true, (56529/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 6,8, false⟩, [76, 3, 60, 97, 10, 33, 35], ⟨678, true, (101693/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [19, 95, 61, 27, 62, 24, 116], ⟨17, true, (60661/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [8, 26, 97, 27, 101, 66, 12], ⟨478, true, (26687/200000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [78, 96, 6, 57, 42, 102, 101], ⟨457, true, (67307/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,4, true⟩, [21, 97, 98, 3, 63, 70, 91], ⟨47, false, (34679/125000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,8, true⟩, [22, 98, 99, 4, 119, 91], ⟨78, false, (1232/3125)⟩⟩]
def state31 : List Endpoint := [⟨78, false, (1232/3125)⟩, ⟨47, false, (34679/125000)⟩, ⟨457, true, (67307/500000)⟩, ⟨478, true, (26687/200000)⟩, ⟨17, true, (60661/500000)⟩, ⟨678, true, (101693/500000)⟩, ⟨78, true, (56529/200000)⟩, ⟨47, true, (39343/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 2,4, true⟩, [23, 99, 100, 5, 27, 71, 91], ⟨247, false, (111611/250000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 5,9, false⟩, [24, 100, 101, 6, 44, 39], ⟨579, true, (19919/200000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [25, 101, 102, 7, 41, 83], ⟨178, false, (267027/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 6,8, true⟩, [26, 102, 103, 8, 26], ⟨678, false, (122229/500000)⟩⟩, ⟨.polynomial 0, [25, 126, 117], ⟨25, true, (427327/1000000)⟩⟩, ⟨.polynomial 75, [19, 125, 69], ⟨28, true, (70977/200000)⟩⟩, ⟨.polynomial 123, [28, 71, 69], ⟨34, true, (471443/1000000)⟩⟩, ⟨.polynomial 76, [29, 15, 115], ⟨37, true, (97553/250000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (97553/250000)⟩, ⟨34, true, (471443/1000000)⟩, ⟨28, true, (70977/200000)⟩, ⟨25, true, (427327/1000000)⟩, ⟨678, false, (122229/500000)⟩, ⟨178, false, (267027/1000000)⟩, ⟨579, true, (19919/200000)⟩, ⟨247, false, (111611/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨37, true, (97553/250000)⟩, ⟨34, true, (471443/1000000)⟩, ⟨28, true, (70977/200000)⟩, ⟨25, true, (427327/1000000)⟩, ⟨678, false, (122229/500000)⟩, ⟨178, false, (267027/1000000)⟩, ⟨579, true, (19919/200000)⟩, ⟨247, false, (111611/250000)⟩, ⟨78, false, (1232/3125)⟩, ⟨47, false, (34679/125000)⟩, ⟨457, true, (67307/500000)⟩, ⟨478, true, (26687/200000)⟩, ⟨17, true, (60661/500000)⟩, ⟨678, true, (101693/500000)⟩, ⟨78, true, (56529/200000)⟩, ⟨47, true, (39343/250000)⟩, ⟨67, true, (182343/1000000)⟩, ⟨179, true, (31083/200000)⟩, ⟨279, true, (193301/1000000)⟩, ⟨79, true, (5539/31250)⟩, ⟨368, true, (69833/500000)⟩, ⟨168, false, (16661/62500)⟩, ⟨468, true, (135039/1000000)⟩, ⟨467, false, (245861/1000000)⟩, ⟨146, false, (14899/40000)⟩, ⟨356, true, (177619/1000000)⟩, ⟨36, true, (114869/1000000)⟩, ⟨689, false, (215229/500000)⟩, ⟨456, false, (81921/250000)⟩, ⟨456, true, (247443/1000000)⟩, ⟨16, true, (121109/1000000)⟩, ⟨167, true, (188691/1000000)⟩, ⟨157, true, (22237/200000)⟩, ⟨467, true, (176401/1000000)⟩, ⟨146, true, (73011/250000)⟩, ⟨135, false, (774153/1000000)⟩, ⟨145, false, (458861/1000000)⟩, ⟨134, false, (332817/500000)⟩, ⟨13, true, (138039/1000000)⟩, ⟨168, true, (90961/500000)⟩, ⟨169, true, (51103/200000)⟩, ⟨389, true, (225161/500000)⟩, ⟨349, true, (239163/500000)⟩, ⟨237, true, (141933/500000)⟩, ⟨29, true, (116229/500000)⟩, ⟨178, true, (202721/1000000)⟩, ⟨345, true, (225847/1000000)⟩, ⟨378, true, (132161/500000)⟩, ⟨346, true, (175143/1000000)⟩, ⟨268, true, (122817/1000000)⟩, ⟨46, true, (181431/1000000)⟩, ⟨479, true, (59851/500000)⟩, ⟨357, true, (21117/125000)⟩, ⟨248, true, (85247/500000)⟩, ⟨137, false, (225913/500000)⟩, ⟨278, false, (3943/8000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨138, false, (1023482721/1953125000)⟩, ⟨358, false, (43071/125000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨28, false, (62599831403/125000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (9211897153/15625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (471724453/2500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 30, 31, 33, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 54, 58, 61, 67, 68, 69, 70, 71, 72, 73, 74, 76, 79, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 77, [26, 93, 20], ⟨38, true, (69507/200000)⟩⟩, ⟨.polynomial 124, [16, 96, 11], ⟨45, true, (192493/500000)⟩⟩, ⟨.polynomial 78, [97, 18, 76], ⟨56, true, (368343/1000000)⟩⟩, ⟨.polynomial 79, [17, 22, 75], ⟨89, true, (552893/1000000)⟩⟩, ⟨.polynomial 1, [93, 91, 33], ⟨245, true, (433443/1000000)⟩⟩, ⟨.polynomial 82, [94, 90, 38], ⟨247, true, (362401/1000000)⟩⟩, ⟨.polynomial 83, [91, 55, 19], ⟨278, true, (419203/1000000)⟩⟩, ⟨.polynomial 125, [0, 25, 79], ⟨289, true, (22047/31250)⟩⟩]
def state33 : List Endpoint := [⟨289, true, (22047/31250)⟩, ⟨278, true, (419203/1000000)⟩, ⟨247, true, (362401/1000000)⟩, ⟨245, true, (433443/1000000)⟩, ⟨89, true, (552893/1000000)⟩, ⟨56, true, (368343/1000000)⟩, ⟨45, true, (192493/500000)⟩, ⟨38, true, (69507/200000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 84, [56, 90, 42], ⟨134, true, (560187/1000000)⟩⟩, ⟨.polynomial 85, [61, 88, 15], ⟨359, true, (361531/1000000)⟩⟩, ⟨.polynomial 4, [92, 91, 41], ⟨137, true, (374691/1000000)⟩⟩, ⟨.polynomial 86, [93, 31, 50], ⟨138, true, (103647/250000)⟩⟩, ⟨.polynomial 5, [94, 92, 52], ⟨139, true, (88303/200000)⟩⟩, ⟨.polynomial 87, [23, 89, 45], ⟨145, true, (338799/1000000)⟩⟩, ⟨.polynomial 88, [90, 65, 31], ⟨149, true, (368117/1000000)⟩⟩, ⟨.polynomial 89, [48, 66, 88], ⟨469, true, (389103/1000000)⟩⟩]
def state34 : List Endpoint := [⟨469, true, (389103/1000000)⟩, ⟨149, true, (368117/1000000)⟩, ⟨145, true, (338799/1000000)⟩, ⟨139, true, (88303/200000)⟩, ⟨138, true, (103647/250000)⟩, ⟨137, true, (374691/1000000)⟩, ⟨359, true, (361531/1000000)⟩, ⟨134, true, (560187/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 126, [48, 90, 47], ⟨156, true, (98219/250000)⟩⟩, ⟨.polynomial 90, [91, 23, 90], ⟨569, true, (57119/200000)⟩⟩, ⟨.polynomial 127, [63, 35, 90], ⟨189, true, (7049/15625)⟩⟩, ⟨.polynomial 91, [32, 92, 91], ⟨689, true, (194693/500000)⟩⟩, ⟨.polynomial 92, [117, 16, 22, 114, 89], ⟨18, true, (5249/25000)⟩⟩, ⟨.polynomial 128, [64, 74, 112, 15, 76], ⟨234, true, (6663/40000)⟩⟩, ⟨.polynomial 129, [111, 15, 75, 107, 29], ⟨268, true, (122841/1000000)⟩⟩, ⟨.polynomial 13, [119, 105, 61, 48, 58], ⟨36, true, (57521/500000)⟩⟩]
def state35 : List Endpoint := [⟨36, true, (57521/500000)⟩, ⟨268, true, (122841/1000000)⟩, ⟨234, true, (6663/40000)⟩, ⟨18, true, (5249/25000)⟩, ⟨689, true, (194693/500000)⟩, ⟨189, true, (7049/15625)⟩, ⟨569, true, (57119/200000)⟩, ⟨156, true, (98219/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 130, [70, 12, 108, 107, 61], ⟨358, true, (237631/1000000)⟩⟩, ⟨.polynomial 16, [107, 66, 13, 105, 86], ⟨368, true, (143837/1000000)⟩⟩, ⟨.polynomial 96, [27, 104, 24, 110, 82], ⟨48, true, (260287/1000000)⟩⟩, ⟨.polynomial 97, [5, 105, 22, 111, 83], ⟨248, true, (91179/500000)⟩⟩, ⟨.polynomial 17, [19, 106, 112, 14, 84], ⟨148, true, (273221/1000000)⟩⟩, ⟨.polynomial 18, [113, 106, 71, 107, 85], ⟨489, true, (86819/500000)⟩⟩, ⟨.polynomial 99, [5, 107, 20, 108, 86], ⟨589, true, (91049/500000)⟩⟩, ⟨.polynomial 131, [128, 18, 125, 123, 96], ⟨13, true, (139597/1000000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (139597/1000000)⟩, ⟨589, true, (91049/500000)⟩, ⟨489, true, (86819/500000)⟩, ⟨148, true, (273221/1000000)⟩, ⟨248, true, (91179/500000)⟩, ⟨48, true, (260287/1000000)⟩, ⟨368, true, (143837/1000000)⟩, ⟨358, true, (237631/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 22, [129, 17, 126, 122, 97], ⟨14, true, (212137/1000000)⟩⟩, ⟨.polynomial 24, [1, 108, 127, 116, 94], ⟨15, true, (138629/1000000)⟩⟩, ⟨.polynomial 100, [23, 5, 22, 110, 71], ⟨178, true, (211723/1000000)⟩⟩, ⟨.polynomial 101, [85, 122, 32, 124, 63], ⟨26, true, (156031/1000000)⟩⟩, ⟨.polynomial 132, [121, 10, 13, 117, 40], ⟨236, true, (101453/1000000)⟩⟩, ⟨.polynomial 133, [126, 20, 124, 71, 65], ⟨126, true, (194387/1000000)⟩⟩, ⟨.polynomial 134, [127, 51, 123, 60, 61], ⟨268, true, (128013/1000000)⟩⟩, ⟨.polynomial 135, [124, 19, 0, 112, 43], ⟨269, true, (39367/200000)⟩⟩]
def state37 : List Endpoint := [⟨269, true, (39367/200000)⟩, ⟨268, true, (128013/1000000)⟩, ⟨126, true, (194387/1000000)⟩, ⟨236, true, (101453/1000000)⟩, ⟨26, true, (156031/1000000)⟩, ⟨178, true, (211723/1000000)⟩, ⟨15, true, (138629/1000000)⟩, ⟨14, true, (212137/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨269, true, (39367/200000)⟩, ⟨126, true, (194387/1000000)⟩, ⟨236, true, (101453/1000000)⟩, ⟨26, true, (156031/1000000)⟩, ⟨178, true, (211723/1000000)⟩, ⟨15, true, (138629/1000000)⟩, ⟨14, true, (212137/1000000)⟩, ⟨13, true, (139597/1000000)⟩, ⟨589, true, (91049/500000)⟩, ⟨489, true, (86819/500000)⟩, ⟨148, true, (273221/1000000)⟩, ⟨248, true, (91179/500000)⟩, ⟨48, true, (260287/1000000)⟩, ⟨368, true, (143837/1000000)⟩, ⟨358, true, (237631/1000000)⟩, ⟨36, true, (57521/500000)⟩, ⟨18, true, (5249/25000)⟩, ⟨689, true, (194693/500000)⟩, ⟨189, true, (7049/15625)⟩, ⟨569, true, (57119/200000)⟩, ⟨156, true, (98219/250000)⟩, ⟨469, true, (389103/1000000)⟩, ⟨145, true, (338799/1000000)⟩, ⟨139, true, (88303/200000)⟩, ⟨137, true, (374691/1000000)⟩, ⟨134, true, (560187/1000000)⟩, ⟨289, true, (22047/31250)⟩, ⟨278, true, (419203/1000000)⟩, ⟨247, true, (362401/1000000)⟩, ⟨245, true, (433443/1000000)⟩, ⟨89, true, (552893/1000000)⟩, ⟨56, true, (368343/1000000)⟩, ⟨38, true, (69507/200000)⟩, ⟨37, true, (97553/250000)⟩, ⟨25, true, (427327/1000000)⟩, ⟨178, false, (267027/1000000)⟩, ⟨247, false, (111611/250000)⟩, ⟨78, false, (1232/3125)⟩, ⟨47, false, (34679/125000)⟩, ⟨457, true, (67307/500000)⟩, ⟨478, true, (26687/200000)⟩, ⟨17, true, (60661/500000)⟩, ⟨78, true, (56529/200000)⟩, ⟨67, true, (182343/1000000)⟩, ⟨168, false, (16661/62500)⟩, ⟨146, false, (14899/40000)⟩, ⟨356, true, (177619/1000000)⟩, ⟨689, false, (215229/500000)⟩, ⟨16, true, (121109/1000000)⟩, ⟨167, true, (188691/1000000)⟩, ⟨157, true, (22237/200000)⟩, ⟨146, true, (73011/250000)⟩, ⟨145, false, (458861/1000000)⟩, ⟨134, false, (332817/500000)⟩, ⟨168, true, (90961/500000)⟩, ⟨389, true, (225161/500000)⟩, ⟨237, true, (141933/500000)⟩, ⟨29, true, (116229/500000)⟩, ⟨345, true, (225847/1000000)⟩, ⟨378, true, (132161/500000)⟩, ⟨137, false, (225913/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨138, false, (1023482721/1953125000)⟩, ⟨358, false, (43071/125000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨28, false, (62599831403/125000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (9211897153/15625000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 39, 40, 43, 45, 47, 48, 49, 50, 51, 52, 54, 56, 61, 64, 65, 67, 70, 71, 72, 74, 76, 77, 79, 81, 83, 84, 86, 87, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 133, 134, 135, 136, 137] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 27, [33, 77, 42, 84, 65], ⟨79, true, (191223/1000000)⟩⟩, ⟨.polynomial 104, [57, 78, 28, 85, 66], ⟨279, true, (199809/1000000)⟩⟩, ⟨.polynomial 28, [26, 79, 86, 6, 67], ⟨179, true, (2604/15625)⟩⟩, ⟨.polynomial 136, [60, 21, 100, 29, 74], ⟨129, true, (23367/100000)⟩⟩, ⟨.polynomial 32, [97, 81, 2, 13, 73], ⟨479, true, (124349/1000000)⟩⟩, ⟨.polynomial 106, [24, 82, 13, 83, 52], ⟨579, true, (25261/250000)⟩⟩, ⟨.polynomial 33, [64, 102, 89, 21, 95, 37, 74], ⟨46, true, (191423/1000000)⟩⟩, ⟨.polynomial 137, [25, 22, 62, 55, 30, 103, 74], ⟨69, true, (281473/1000000)⟩⟩]
def state38 : List Endpoint := [⟨69, true, (281473/1000000)⟩, ⟨46, true, (191423/1000000)⟩, ⟨579, true, (25261/250000)⟩, ⟨479, true, (124349/1000000)⟩, ⟨129, true, (23367/100000)⟩, ⟨179, true, (2604/15625)⟩, ⟨279, true, (199809/1000000)⟩, ⟨79, true, (191223/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 38, [91, 10, 22, 102, 97, 100, 69], ⟨268, true, (131319/1000000)⟩⟩, ⟨.polynomial 108, [90, 22, 49, 96, 19, 95, 44], ⟨346, true, (7669/40000)⟩⟩, ⟨.polynomial 41, [44, 91, 101, 16, 108, 105, 62], ⟨27, true, (249093/1000000)⟩⟩, ⟨.polynomial 138, [44, 21, 70, 17, 43, 92, 64], ⟨78, true, (73241/250000)⟩⟩, ⟨.polynomial 43, [89, 37, 67, 93, 96, 22, 75], ⟨378, true, (282897/1000000)⟩⟩, ⟨.polynomial 139, [90, 35, 21, 94, 7, 23, 76], ⟨578, true, (180209/1000000)⟩⟩, ⟨.polynomial 44, [91, 65, 31, 95, 92, 24, 77], ⟨678, true, (105189/500000)⟩⟩, ⟨.polynomial 109, [115, 36, 11, 8, 112, 109, 60], ⟨29, true, (12023/50000)⟩⟩]
def state39 : List Endpoint := [⟨29, true, (12023/50000)⟩, ⟨678, true, (105189/500000)⟩, ⟨578, true, (180209/1000000)⟩, ⟨378, true, (282897/1000000)⟩, ⟨78, true, (73241/250000)⟩, ⟨27, true, (249093/1000000)⟩, ⟨346, true, (7669/40000)⟩, ⟨268, true, (131319/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 110, [116, 11, 113, 44, 0, 97, 54], ⟨129, true, (243773/1000000)⟩⟩, ⟨.polynomial 45, [100, 41, 31, 98, 106, 67, 52], ⟨345, true, (125991/500000)⟩⟩, ⟨.polynomial 45, [101, 42, 32, 99, 107, 68, 79], ⟨178, true, (219889/1000000)⟩⟩, ⟨.polynomial 111, [119, 36, 2, 115, 116, 10, 63], ⟨29, true, (133351/500000)⟩⟩, ⟨.polynomial 140, [120, 97, 117, 47, 0, 1, 57], ⟨129, true, (269581/1000000)⟩⟩, ⟨.polynomial 141, [27, 98, 102, 51, 62, 30, 83], ⟨47, true, (85477/500000)⟩⟩, ⟨.polynomial 112, [51, 39, 114, 31, 116, 30, 91], ⟨456, true, (126471/500000)⟩⟩, ⟨.polynomial 113, [48, 100, 104, 78, 47, 32, 85], ⟨347, true, (147419/500000)⟩⟩]
def state40 : List Endpoint := [⟨347, true, (147419/500000)⟩, ⟨456, true, (126471/500000)⟩, ⟨47, true, (85477/500000)⟩, ⟨129, true, (269581/1000000)⟩, ⟨29, true, (133351/500000)⟩, ⟨178, true, (219889/1000000)⟩, ⟨345, true, (125991/500000)⟩, ⟨129, true, (243773/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨347, true, (147419/500000)⟩, ⟨456, true, (126471/500000)⟩, ⟨47, true, (85477/500000)⟩, ⟨129, true, (269581/1000000)⟩, ⟨29, true, (133351/500000)⟩, ⟨178, true, (219889/1000000)⟩, ⟨345, true, (125991/500000)⟩, ⟨678, true, (105189/500000)⟩, ⟨578, true, (180209/1000000)⟩, ⟨378, true, (282897/1000000)⟩, ⟨78, true, (73241/250000)⟩, ⟨27, true, (249093/1000000)⟩, ⟨346, true, (7669/40000)⟩, ⟨268, true, (131319/1000000)⟩, ⟨69, true, (281473/1000000)⟩, ⟨46, true, (191423/1000000)⟩, ⟨579, true, (25261/250000)⟩, ⟨479, true, (124349/1000000)⟩, ⟨179, true, (2604/15625)⟩, ⟨279, true, (199809/1000000)⟩, ⟨79, true, (191223/1000000)⟩, ⟨269, true, (39367/200000)⟩, ⟨126, true, (194387/1000000)⟩, ⟨236, true, (101453/1000000)⟩, ⟨26, true, (156031/1000000)⟩, ⟨15, true, (138629/1000000)⟩, ⟨14, true, (212137/1000000)⟩, ⟨13, true, (139597/1000000)⟩, ⟨589, true, (91049/500000)⟩, ⟨489, true, (86819/500000)⟩, ⟨148, true, (273221/1000000)⟩, ⟨248, true, (91179/500000)⟩, ⟨48, true, (260287/1000000)⟩, ⟨368, true, (143837/1000000)⟩, ⟨36, true, (57521/500000)⟩, ⟨18, true, (5249/25000)⟩, ⟨689, true, (194693/500000)⟩, ⟨156, true, (98219/250000)⟩, ⟨145, true, (338799/1000000)⟩, ⟨137, true, (374691/1000000)⟩, ⟨56, true, (368343/1000000)⟩, ⟨247, false, (111611/250000)⟩, ⟨457, true, (67307/500000)⟩, ⟨17, true, (60661/500000)⟩, ⟨67, true, (182343/1000000)⟩, ⟨356, true, (177619/1000000)⟩, ⟨689, false, (215229/500000)⟩, ⟨167, true, (188691/1000000)⟩, ⟨146, true, (73011/250000)⟩, ⟨168, true, (90961/500000)⟩, ⟨389, true, (225161/500000)⟩, ⟨137, false, (225913/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨138, false, (1023482721/1953125000)⟩, ⟨358, false, (43071/125000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨28, false, (62599831403/125000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 44, 46, 48, 55, 60, 63, 65, 67, 70, 71, 73, 75, 78, 79, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 120, 121, 122, 123, 124] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 142, [45, 68, 70, 50, 77, 28, 46], ⟨357, true, (5469/31250)⟩⟩, ⟨.polynomial 143, [49, 69, 48, 30, 73, 37, 54], ⟨467, true, (178227/1000000)⟩⟩, ⟨.polynomial 144, [26, 17, 86], ⟨24, true, (220227/500000)⟩⟩, ⟨.polynomial 48, [27, 88, 16], ⟨28, true, (7607/20000)⟩⟩, ⟨.polynomial 114, [38, 48, 81], ⟨37, true, (78077/200000)⟩⟩, ⟨.polynomial 50, [39, 19, 81], ⟨39, true, (97903/200000)⟩⟩, ⟨.polynomial 52, [16, 26, 74], ⟨89, true, (577187/1000000)⟩⟩, ⟨.polynomial 116, [30, 88, 84], ⟨237, true, (287453/1000000)⟩⟩]
def state41 : List Endpoint := [⟨237, true, (287453/1000000)⟩, ⟨89, true, (577187/1000000)⟩, ⟨39, true, (97903/200000)⟩, ⟨37, true, (78077/200000)⟩, ⟨28, true, (7607/20000)⟩, ⟨24, true, (220227/500000)⟩, ⟨467, true, (178227/1000000)⟩, ⟨357, true, (5469/31250)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 54, [31, 29, 84], ⟨239, true, (48911/125000)⟩⟩, ⟨.polynomial 55, [93, 92, 10], ⟨245, true, (219471/500000)⟩⟩, ⟨.polynomial 56, [94, 91, 8], ⟨247, true, (364227/1000000)⟩⟩, ⟨.polynomial 57, [93, 30, 27], ⟨259, true, (393853/1000000)⟩⟩, ⟨.polynomial 117, [93, 25, 19], ⟨278, true, (434697/1000000)⟩⟩, ⟨.polynomial 118, [0, 32, 81], ⟨289, true, (363753/500000)⟩⟩, ⟨.polynomial 119, [26, 92, 62], ⟨134, true, (576769/1000000)⟩⟩, ⟨.polynomial 58, [15, 90, 32], ⟨349, true, (512187/1000000)⟩⟩]
def state42 : List Endpoint := [⟨349, true, (512187/1000000)⟩, ⟨134, true, (576769/1000000)⟩, ⟨289, true, (363753/500000)⟩, ⟨278, true, (434697/1000000)⟩, ⟨259, true, (393853/1000000)⟩, ⟨247, true, (364227/1000000)⟩, ⟨245, true, (219471/500000)⟩, ⟨239, true, (48911/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 59, [15, 91, 32], ⟨359, true, (92263/250000)⟩⟩, ⟨.polynomial 120, [95, 50, 66], ⟨138, true, (418759/1000000)⟩⟩, ⟨.polynomial 62, [27, 93, 86], ⟨389, true, (468897/1000000)⟩⟩, ⟨.polynomial 145, [91, 36, 37], ⟨149, true, (76801/200000)⟩⟩, ⟨.polynomial 121, [90, 36, 89], ⟨569, true, (71761/250000)⟩⟩, ⟨.polynomial 66, [26, 39, 89], ⟨189, true, (95909/200000)⟩⟩, ⟨.polynomial 67, [29, 91, 90], ⟨689, true, (198189/500000)⟩⟩, ⟨.polynomial 68, [11, 90], ⟨59, true, (20841/125000)⟩⟩]
def state43 : List Endpoint := [⟨59, true, (20841/125000)⟩, ⟨689, true, (198189/500000)⟩, ⟨189, true, (95909/200000)⟩, ⟨569, true, (71761/250000)⟩, ⟨149, true, (76801/200000)⟩, ⟨389, true, (468897/1000000)⟩, ⟨138, true, (418759/1000000)⟩, ⟨359, true, (92263/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 122, [2, 70], ⟨169, true, (138881/500000)⟩⟩, ⟨.polynomial 69, [2, 78], ⟨168, true, (1499/8000)⟩⟩, ⟨.polynomial 71, [9, 81], ⟨589, true, (36671/200000)⟩⟩, ⟨.polynomial 73, [65], ⟨134, false, (661201/1000000)⟩⟩, ⟨.polynomial 73, [13], ⟨145, false, (423231/1000000)⟩⟩, ⟨.polynomial 74, [35], ⟨135, false, (374009/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [97, 112, 117, 41, 62, 61, 104], ⟨478, true, (66729/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [97, 44, 116, 55, 33, 20, 0], ⟨467, true, (5817/31250)⟩⟩]
def state44 : List Endpoint := [⟨467, true, (5817/31250)⟩, ⟨478, true, (66729/500000)⟩, ⟨135, false, (374009/500000)⟩, ⟨145, false, (423231/1000000)⟩, ⟨134, false, (661201/1000000)⟩, ⟨589, true, (36671/200000)⟩, ⟨168, true, (1499/8000)⟩, ⟨169, true, (138881/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,1, false⟩, [96, 31, 119, 27, 57, 111], ⟨157, true, (14047/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [96, 66, 118, 67, 59, 18, 63], ⟨146, true, (30597/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [97, 67, 119, 68, 77, 73, 39], ⟨167, true, (201321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [76, 3, 116, 119, 124, 61, 78], ⟨16, true, (123717/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [96, 13, 57, 49, 26, 110, 109], ⟨456, true, (33103/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,8, false⟩, [9, 3, 115, 49, 95, 67], ⟨168, false, (12997/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [10, 4, 116, 50, 93, 67, 91], ⟨689, false, (427703/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [9, 76, 117, 84, 127, 66], ⟨36, true, (119431/1000000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (119431/1000000)⟩, ⟨689, false, (427703/1000000)⟩, ⟨168, false, (12997/50000)⟩, ⟨456, true, (33103/125000)⟩, ⟨16, true, (123717/1000000)⟩, ⟨167, true, (201321/1000000)⟩, ⟨146, true, (30597/100000)⟩, ⟨157, true, (14047/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨36, true, (119431/1000000)⟩, ⟨689, false, (427703/1000000)⟩, ⟨168, false, (12997/50000)⟩, ⟨456, true, (33103/125000)⟩, ⟨16, true, (123717/1000000)⟩, ⟨167, true, (201321/1000000)⟩, ⟨146, true, (30597/100000)⟩, ⟨157, true, (14047/125000)⟩, ⟨467, true, (5817/31250)⟩, ⟨135, false, (374009/500000)⟩, ⟨145, false, (423231/1000000)⟩, ⟨134, false, (661201/1000000)⟩, ⟨589, true, (36671/200000)⟩, ⟨168, true, (1499/8000)⟩, ⟨169, true, (138881/500000)⟩, ⟨59, true, (20841/125000)⟩, ⟨689, true, (198189/500000)⟩, ⟨189, true, (95909/200000)⟩, ⟨569, true, (71761/250000)⟩, ⟨149, true, (76801/200000)⟩, ⟨389, true, (468897/1000000)⟩, ⟨138, true, (418759/1000000)⟩, ⟨349, true, (512187/1000000)⟩, ⟨289, true, (363753/500000)⟩, ⟨278, true, (434697/1000000)⟩, ⟨239, true, (48911/125000)⟩, ⟨237, true, (287453/1000000)⟩, ⟨89, true, (577187/1000000)⟩, ⟨39, true, (97903/200000)⟩, ⟨28, true, (7607/20000)⟩, ⟨24, true, (220227/500000)⟩, ⟨357, true, (5469/31250)⟩, ⟨47, true, (85477/500000)⟩, ⟨129, true, (269581/1000000)⟩, ⟨29, true, (133351/500000)⟩, ⟨178, true, (219889/1000000)⟩, ⟨345, true, (125991/500000)⟩, ⟨678, true, (105189/500000)⟩, ⟨578, true, (180209/1000000)⟩, ⟨378, true, (282897/1000000)⟩, ⟨346, true, (7669/40000)⟩, ⟨46, true, (191423/1000000)⟩, ⟨479, true, (124349/1000000)⟩, ⟨179, true, (2604/15625)⟩, ⟨126, true, (194387/1000000)⟩, ⟨148, true, (273221/1000000)⟩, ⟨48, true, (260287/1000000)⟩, ⟨18, true, (5249/25000)⟩, ⟨156, true, (98219/250000)⟩, ⟨145, true, (338799/1000000)⟩, ⟨137, true, (374691/1000000)⟩, ⟨56, true, (368343/1000000)⟩, ⟨457, true, (67307/500000)⟩, ⟨356, true, (177619/1000000)⟩, ⟨137, false, (225913/500000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨358, false, (43071/125000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 31, 32, 33, 34, 36, 37, 39, 42, 43, 44, 45, 46, 47, 48, 49, 52, 55, 57, 58, 62, 70, 72, 75, 77, 78, 79, 80, 82, 85, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 4,5, true⟩, [9, 48, 79, 53, 55, 10], ⟨456, false, (309039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 5,1, true⟩, [10, 49, 80, 54, 10], ⟨156, false, (477399/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [11, 9, 52, 33, 83, 77, 47], ⟨478, true, (33791/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [57, 8, 81, 82, 83, 34], ⟨356, true, (178869/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [58, 9, 82, 83, 85, 49, 1], ⟨468, true, (138773/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,8, false⟩, [65, 19, 82, 84, 26, 25], ⟨368, true, (147619/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [64, 75, 82, 45, 34, 33], ⟨79, true, (96361/500000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 2,9, true⟩, [65, 76, 83, 46, 32, 30], ⟨279, true, (101067/500000)⟩⟩]
def state46 : List Endpoint := [⟨279, true, (101067/500000)⟩, ⟨79, true, (96361/500000)⟩, ⟨368, true, (147619/1000000)⟩, ⟨468, true, (138773/1000000)⟩, ⟨356, true, (178869/1000000)⟩, ⟨478, true, (33791/250000)⟩, ⟨156, false, (477399/1000000)⟩, ⟨456, false, (309039/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 15, 81, 60, 49, 59, 12], ⟨67, true, (195447/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [66, 52, 51, 82, 39, 98, 43], ⟨27, true, (26849/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [67, 53, 52, 83, 56, 57, 37], ⟨78, true, (7769/25000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,1, false⟩, [68, 54, 53, 84, 22, 71], ⟨137, false, (443901/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [10, 17, 83, 19, 92, 8], ⟨357, true, (177299/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [11, 18, 84, 20, 88, 58, 8], ⟨478, true, (69441/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 4,5, false⟩, [70, 83, 57, 49, 63, 89, 88], ⟨457, true, (67689/500000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [16, 84, 85, 52, 19, 62, 102], ⟨17, true, (12511/100000)⟩⟩]
def state47 : List Endpoint := [⟨17, true, (12511/100000)⟩, ⟨457, true, (67689/500000)⟩, ⟨478, true, (69441/500000)⟩, ⟨357, true, (177299/1000000)⟩, ⟨137, false, (443901/1000000)⟩, ⟨78, true, (7769/25000)⟩, ⟨27, true, (26849/100000)⟩, ⟨67, true, (195447/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(6,8,9), 7, 5,9, false⟩, [17, 85, 86, 53, 34, 28], ⟨579, true, (102283/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 1,8, true⟩, [18, 86, 87, 54, 30, 73], ⟨178, false, (264087/1000000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 6,8, true⟩, [19, 87, 88, 55, 19], ⟨678, false, (241703/1000000)⟩⟩, ⟨.polynomial 0, [9, 107, 102], ⟨25, true, (45449/100000)⟩⟩, ⟨.polynomial 123, [20, 61, 60], ⟨34, true, (502579/1000000)⟩⟩, ⟨.polynomial 76, [21, 12, 99], ⟨37, true, (203939/500000)⟩⟩, ⟨.polynomial 77, [22, 108, 16], ⟨38, true, (7201/20000)⟩⟩, ⟨.polynomial 124, [55, 111, 8], ⟨45, true, (99833/250000)⟩⟩]
def state48 : List Endpoint := [⟨45, true, (99833/250000)⟩, ⟨38, true, (7201/20000)⟩, ⟨37, true, (203939/500000)⟩, ⟨34, true, (502579/1000000)⟩, ⟨25, true, (45449/100000)⟩, ⟨678, false, (241703/1000000)⟩, ⟨178, false, (264087/1000000)⟩, ⟨579, true, (102283/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 78, [112, 15, 95], ⟨56, true, (381447/1000000)⟩⟩, ⟨.polynomial 79, [14, 18, 94], ⟨89, true, (298241/500000)⟩⟩, ⟨.polynomial 1, [111, 110, 29], ⟨245, true, (56353/125000)⟩⟩, ⟨.polynomial 146, [112, 71, 33], ⟨124, true, (593357/1000000)⟩⟩, ⟨.polynomial 82, [113, 110, 36], ⟨247, true, (23259/62500)⟩⟩, ⟨.polynomial 147, [0, 21, 71], ⟨249, true, (698627/1000000)⟩⟩, ⟨.polynomial 84, [70, 109, 36], ⟨134, true, (118139/200000)⟩⟩, ⟨.polynomial 148, [40, 27, 110], ⟨156, false, (476149/1000000)⟩⟩]
def state49 : List Endpoint := [⟨156, false, (476149/1000000)⟩, ⟨134, true, (118139/200000)⟩, ⟨249, true, (698627/1000000)⟩, ⟨247, true, (23259/62500)⟩, ⟨124, true, (593357/1000000)⟩, ⟨245, true, (56353/125000)⟩, ⟨89, true, (298241/500000)⟩, ⟨56, true, (381447/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨156, false, (476149/1000000)⟩, ⟨134, true, (118139/200000)⟩, ⟨249, true, (698627/1000000)⟩, ⟨124, true, (593357/1000000)⟩, ⟨245, true, (56353/125000)⟩, ⟨89, true, (298241/500000)⟩, ⟨56, true, (381447/1000000)⟩, ⟨45, true, (99833/250000)⟩, ⟨38, true, (7201/20000)⟩, ⟨37, true, (203939/500000)⟩, ⟨34, true, (502579/1000000)⟩, ⟨25, true, (45449/100000)⟩, ⟨678, false, (241703/1000000)⟩, ⟨178, false, (264087/1000000)⟩, ⟨579, true, (102283/1000000)⟩, ⟨17, true, (12511/100000)⟩, ⟨457, true, (67689/500000)⟩, ⟨478, true, (69441/500000)⟩, ⟨357, true, (177299/1000000)⟩, ⟨137, false, (443901/1000000)⟩, ⟨78, true, (7769/25000)⟩, ⟨368, true, (147619/1000000)⟩, ⟨456, false, (309039/1000000)⟩, ⟨689, false, (427703/1000000)⟩, ⟨168, false, (12997/50000)⟩, ⟨16, true, (123717/1000000)⟩, ⟨167, true, (201321/1000000)⟩, ⟨146, true, (30597/100000)⟩, ⟨157, true, (14047/125000)⟩, ⟨467, true, (5817/31250)⟩, ⟨135, false, (374009/500000)⟩, ⟨134, false, (661201/1000000)⟩, ⟨168, true, (1499/8000)⟩, ⟨169, true, (138881/500000)⟩, ⟨59, true, (20841/125000)⟩, ⟨689, true, (198189/500000)⟩, ⟨189, true, (95909/200000)⟩, ⟨149, true, (76801/200000)⟩, ⟨389, true, (468897/1000000)⟩, ⟨349, true, (512187/1000000)⟩, ⟨278, true, (434697/1000000)⟩, ⟨237, true, (287453/1000000)⟩, ⟨28, true, (7607/20000)⟩, ⟨129, true, (269581/1000000)⟩, ⟨345, true, (125991/500000)⟩, ⟨578, true, (180209/1000000)⟩, ⟨378, true, (282897/1000000)⟩, ⟨346, true, (7669/40000)⟩, ⟨46, true, (191423/1000000)⟩, ⟨479, true, (124349/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨139, false, (279610081057/500000000000)⟩, ⟨358, false, (43071/125000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨129, false, (209920978701/500000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 31, 33, 34, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 48, 49, 51, 52, 54, 56, 58, 61, 65, 68, 70, 71, 72, 73, 74, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 85, [18, 71, 14], ⟨359, true, (186291/500000)⟩⟩, ⟨.polynomial 4, [75, 74, 27], ⟨137, true, (387321/1000000)⟩⟩, ⟨.polynomial 86, [76, 23, 34], ⟨138, true, (213997/500000)⟩⟩, ⟨.polynomial 5, [77, 75, 36], ⟨139, true, (231881/500000)⟩⟩, ⟨.polynomial 87, [20, 72, 32], ⟨145, true, (170377/500000)⟩⟩, ⟨.polynomial 89, [34, 54, 70], ⟨469, true, (403493/1000000)⟩⟩, ⟨.polynomial 90, [72, 20, 71], ⟨569, true, (288283/1000000)⟩⟩, ⟨.polynomial 8, [18, 89, 91, 41, 69], ⟨15, true, (71841/500000)⟩⟩]
def state50 : List Endpoint := [⟨15, true, (71841/500000)⟩, ⟨569, true, (288283/1000000)⟩, ⟨469, true, (403493/1000000)⟩, ⟨145, true, (170377/500000)⟩, ⟨139, true, (231881/500000)⟩, ⟨138, true, (213997/500000)⟩, ⟨137, true, (387321/1000000)⟩, ⟨359, true, (186291/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 92, [92, 13, 50, 90, 70], ⟨18, true, (56483/250000)⟩⟩, ⟨.polynomial 130, [53, 6, 85, 84, 40], ⟨358, true, (3259/12500)⟩⟩, ⟨.polynomial 95, [85, 83, 28, 84, 29], ⟨356, true, (91271/500000)⟩⟩, ⟨.polynomial 16, [85, 49, 8, 83, 66], ⟨368, true, (29831/200000)⟩⟩, ⟨.polynomial 96, [22, 82, 19, 88, 62], ⟨48, true, (27411/100000)⟩⟩, ⟨.polynomial 17, [14, 83, 89, 8, 63], ⟨148, true, (283087/1000000)⟩⟩, ⟨.polynomial 18, [90, 83, 53, 84, 64], ⟨489, true, (183929/1000000)⟩⟩, ⟨.polynomial 99, [5, 84, 14, 85, 65], ⟨589, true, (96237/500000)⟩⟩]
def state51 : List Endpoint := [⟨589, true, (96237/500000)⟩, ⟨489, true, (183929/1000000)⟩, ⟨148, true, (283087/1000000)⟩, ⟨48, true, (27411/100000)⟩, ⟨368, true, (29831/200000)⟩, ⟨356, true, (91271/500000)⟩, ⟨358, true, (3259/12500)⟩, ⟨18, true, (56483/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 22, [100, 53, 98, 19, 74], ⟨14, true, (216497/1000000)⟩⟩, ⟨.polynomial 100, [15, 3, 14, 85, 48], ⟨178, true, (113013/500000)⟩⟩, ⟨.polynomial 101, [66, 97, 24, 98, 40], ⟨26, true, (34479/200000)⟩⟩, ⟨.polynomial 149, [25, 93, 44, 8, 19], ⟨36, true, (30483/250000)⟩⟩, ⟨.polynomial 150, [100, 9, 99, 67, 42], ⟨236, true, (112629/1000000)⟩⟩, ⟨.polynomial 151, [101, 14, 100, 15, 43], ⟨269, true, (104089/500000)⟩⟩, ⟨.polynomial 27, [31, 86, 42, 93, 76], ⟨79, true, (102117/500000)⟩⟩, ⟨.polynomial 104, [64, 87, 63, 94, 77], ⟨279, true, (12827/62500)⟩⟩]
def state52 : List Endpoint := [⟨279, true, (12827/62500)⟩, ⟨79, true, (102117/500000)⟩, ⟨269, true, (104089/500000)⟩, ⟨236, true, (112629/1000000)⟩, ⟨36, true, (30483/250000)⟩, ⟨26, true, (34479/200000)⟩, ⟨178, true, (113013/500000)⟩, ⟨14, true, (216497/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 28, [22, 88, 95, 6, 78], ⟨179, true, (174311/1000000)⟩⟩, ⟨.polynomial 152, [91, 89, 70, 90, 37], ⟨579, true, (52561/500000)⟩⟩, ⟨.polynomial 32, [28, 90, 2, 11, 83], ⟨479, true, (64357/500000)⟩⟩, ⟨.polynomial 33, [71, 108, 97, 7, 103, 33, 83], ⟨46, true, (101937/500000)⟩⟩, ⟨.polynomial 153, [95, 8, 24, 34, 27, 53, 58], ⟨69, true, (156637/500000)⟩⟩, ⟨.polynomial 38, [99, 8, 19, 109, 105, 108, 79], ⟨268, true, (141733/1000000)⟩⟩, ⟨.polynomial 108, [98, 18, 47, 104, 16, 103, 43], ⟨346, true, (1609/8000)⟩⟩, ⟨.polynomial 138, [40, 17, 77, 14, 39, 99, 62], ⟨78, true, (3179/10000)⟩⟩]
def state53 : List Endpoint := [⟨78, true, (3179/10000)⟩, ⟨346, true, (1609/8000)⟩, ⟨268, true, (141733/1000000)⟩, ⟨69, true, (156637/500000)⟩, ⟨46, true, (101937/500000)⟩, ⟨479, true, (64357/500000)⟩, ⟨579, true, (52561/500000)⟩, ⟨179, true, (174311/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨78, true, (3179/10000)⟩, ⟨346, true, (1609/8000)⟩, ⟨268, true, (141733/1000000)⟩, ⟨69, true, (156637/500000)⟩, ⟨46, true, (101937/500000)⟩, ⟨479, true, (64357/500000)⟩, ⟨579, true, (52561/500000)⟩, ⟨179, true, (174311/1000000)⟩, ⟨79, true, (102117/500000)⟩, ⟨269, true, (104089/500000)⟩, ⟨36, true, (30483/250000)⟩, ⟨26, true, (34479/200000)⟩, ⟨14, true, (216497/1000000)⟩, ⟨589, true, (96237/500000)⟩, ⟨489, true, (183929/1000000)⟩, ⟨148, true, (283087/1000000)⟩, ⟨48, true, (27411/100000)⟩, ⟨368, true, (29831/200000)⟩, ⟨356, true, (91271/500000)⟩, ⟨358, true, (3259/12500)⟩, ⟨18, true, (56483/250000)⟩, ⟨15, true, (71841/500000)⟩, ⟨145, true, (170377/500000)⟩, ⟨137, true, (387321/1000000)⟩, ⟨134, true, (118139/200000)⟩, ⟨245, true, (56353/125000)⟩, ⟨178, false, (264087/1000000)⟩, ⟨17, true, (12511/100000)⟩, ⟨457, true, (67689/500000)⟩, ⟨456, false, (309039/1000000)⟩, ⟨689, false, (427703/1000000)⟩, ⟨168, false, (12997/50000)⟩, ⟨167, true, (201321/1000000)⟩, ⟨146, true, (30597/100000)⟩, ⟨168, true, (1499/8000)⟩, ⟨689, true, (198189/500000)⟩, ⟨189, true, (95909/200000)⟩, ⟨389, true, (468897/1000000)⟩, ⟨129, true, (269581/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 30, 33, 36, 45, 47, 48, 54, 55, 56, 58, 59, 64, 67, 68, 70, 75, 82, 83, 84, 85, 86, 89, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 43, [50, 24, 37, 53, 56, 15, 41], ⟨378, true, (18493/62500)⟩⟩, ⟨.polynomial 139, [51, 23, 14, 54, 7, 16, 42], ⟨578, true, (23503/125000)⟩⟩, ⟨.polynomial 44, [52, 35, 37, 55, 53, 17, 43], ⟨678, true, (108581/500000)⟩⟩, ⟨.polynomial 154, [23, 9, 39, 71, 70, 1, 48], ⟨157, true, (7353/62500)⟩⟩, ⟨.polynomial 45, [59, 27, 23, 57, 65, 0, 30], ⟨345, true, (134821/500000)⟩⟩, ⟨.polynomial 45, [60, 28, 24, 58, 66, 1, 44], ⟨178, true, (232709/1000000)⟩⟩, ⟨.polynomial 111, [75, 41, 44, 72, 73, 8, 37], ⟨29, true, (288971/1000000)⟩⟩, ⟨.polynomial 155, [32, 58, 71, 12, 72, 13, 36], ⟨279, true, (51509/250000)⟩⟩]
def state54 : List Endpoint := [⟨279, true, (51509/250000)⟩, ⟨29, true, (288971/1000000)⟩, ⟨178, true, (232709/1000000)⟩, ⟨345, true, (134821/500000)⟩, ⟨157, true, (7353/62500)⟩, ⟨678, true, (108581/500000)⟩, ⟨578, true, (23503/125000)⟩, ⟨378, true, (18493/62500)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 112, [33, 43, 72, 22, 73, 21, 52], ⟨456, true, (267781/1000000)⟩⟩, ⟨.polynomial 142, [27, 59, 61, 46, 67, 22, 39], ⟨357, true, (367/2000)⟩⟩, ⟨.polynomial 143, [43, 60, 42, 24, 63, 45, 50], ⟨467, true, (9487/50000)⟩⟩, ⟨.polynomial 144, [22, 15, 76], ⟨24, true, (469269/1000000)⟩⟩, ⟨.polynomial 48, [23, 78, 14], ⟨28, true, (50891/125000)⟩⟩, ⟨.polynomial 50, [23, 16, 70], ⟨39, true, (264103/500000)⟩⟩, ⟨.polynomial 52, [14, 22, 64], ⟨89, true, (307567/500000)⟩⟩, ⟨.polynomial 55, [80, 79, 6], ⟨245, true, (453781/1000000)⟩⟩]
def state55 : List Endpoint := [⟨245, true, (453781/1000000)⟩, ⟨89, true, (307567/500000)⟩, ⟨39, true, (264103/500000)⟩, ⟨28, true, (50891/125000)⟩, ⟨24, true, (469269/1000000)⟩, ⟨467, true, (9487/50000)⟩, ⟨357, true, (367/2000)⟩, ⟨456, true, (267781/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 56, [81, 78, 5], ⟨247, true, (18787/50000)⟩⟩, ⟨.polynomial 156, [0, 9, 22], ⟨249, true, (71049/100000)⟩⟩, ⟨.polynomial 57, [81, 10, 24], ⟨259, true, (202079/500000)⟩⟩, ⟨.polynomial 117, [81, 21, 16], ⟨278, true, (90379/200000)⟩⟩, ⟨.polynomial 119, [21, 79, 53], ⟨134, true, (120019/200000)⟩⟩, ⟨.polynomial 120, [80, 38, 55], ⟨138, true, (42953/100000)⟩⟩, ⟨.polynomial 63, [50, 75, 18], ⟨145, true, (173013/500000)⟩⟩, ⟨.polynomial 66, [17, 30, 73], ⟨189, true, (25001/50000)⟩⟩]
def state56 : List Endpoint := [⟨189, true, (25001/50000)⟩, ⟨145, true, (173013/500000)⟩, ⟨138, true, (42953/100000)⟩, ⟨134, true, (120019/200000)⟩, ⟨278, true, (90379/200000)⟩, ⟨259, true, (202079/500000)⟩, ⟨249, true, (71049/100000)⟩, ⟨247, true, (18787/50000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨189, true, (25001/50000)⟩, ⟨145, true, (173013/500000)⟩, ⟨138, true, (42953/100000)⟩, ⟨134, true, (120019/200000)⟩, ⟨278, true, (90379/200000)⟩, ⟨259, true, (202079/500000)⟩, ⟨249, true, (71049/100000)⟩, ⟨245, true, (453781/1000000)⟩, ⟨89, true, (307567/500000)⟩, ⟨39, true, (264103/500000)⟩, ⟨28, true, (50891/125000)⟩, ⟨24, true, (469269/1000000)⟩, ⟨357, true, (367/2000)⟩, ⟨279, true, (51509/250000)⟩, ⟨29, true, (288971/1000000)⟩, ⟨178, true, (232709/1000000)⟩, ⟨345, true, (134821/500000)⟩, ⟨157, true, (7353/62500)⟩, ⟨678, true, (108581/500000)⟩, ⟨378, true, (18493/62500)⟩, ⟨346, true, (1609/8000)⟩, ⟨268, true, (141733/1000000)⟩, ⟨179, true, (174311/1000000)⟩, ⟨269, true, (104089/500000)⟩, ⟨36, true, (30483/250000)⟩, ⟨14, true, (216497/1000000)⟩, ⟨489, true, (183929/1000000)⟩, ⟨148, true, (283087/1000000)⟩, ⟨48, true, (27411/100000)⟩, ⟨368, true, (29831/200000)⟩, ⟨18, true, (56483/250000)⟩, ⟨15, true, (71841/500000)⟩, ⟨137, true, (387321/1000000)⟩, ⟨17, true, (12511/100000)⟩, ⟨345, false, (153/500)⟩, ⟨189, false, (107881393583/200000000000)⟩, ⟨149, false, (21100700379/50000000000)⟩, ⟨389, false, (51474568857/100000000000)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨289, false, (399023104063/500000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨38, false, (6816954909/15625000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨25, false, (147483919417/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 23, 25, 26, 31, 33, 34, 36, 38, 39, 40, 41, 44, 45, 47, 51, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 90, 91, 92, 93] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 67, [18, 46, 45], ⟨689, true, (201581/500000)⟩⟩, ⟨.polynomial 68, [6, 45], ⟨59, true, (171091/1000000)⟩⟩, ⟨.polynomial 69, [1, 37], ⟨168, true, (95291/500000)⟩⟩, ⟨.polynomial 73, [4], ⟨134, false, (326987/500000)⟩⟩, ⟨.polynomial 74, [20], ⟨135, false, (365179/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [46, 34, 62, 29, 30, 8, 32], ⟨146, true, (79219/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [47, 35, 63, 30, 39, 38, 21], ⟨167, true, (8443/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [46, 6, 30, 28, 67, 37, 65], ⟨16, true, (31919/250000)⟩⟩]
def state57 : List Endpoint := [⟨16, true, (31919/250000)⟩, ⟨167, true, (8443/40000)⟩, ⟨146, true, (79219/250000)⟩, ⟨135, false, (365179/500000)⟩, ⟨134, false, (326987/500000)⟩, ⟨168, true, (95291/500000)⟩, ⟨59, true, (171091/1000000)⟩, ⟨689, true, (201581/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [47, 7, 31, 29, 15, 58, 57], ⟨456, true, (275261/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,9, false⟩, [48, 54, 22, 13, 15, 35], ⟨479, true, (65141/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 8,9, true⟩, [6, 4, 63, 30, 47, 36, 45], ⟨689, false, (212297/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,5, false⟩, [6, 28, 43, 23, 53, 42], ⟨57, false, (27303/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [7, 29, 44, 24, 7], ⟨137, false, (42921/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,1, true⟩, [8, 30, 45, 25, 8], ⟨157, false, (159537/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [1, 7, 66, 67, 56, 45, 2], ⟨56, false, (223113/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [2, 8, 67, 68, 69, 27], ⟨356, true, (95067/500000)⟩⟩]
def state58 : List Endpoint := [⟨356, true, (95067/500000)⟩, ⟨56, false, (223113/500000)⟩, ⟨157, false, (159537/1000000)⟩, ⟨137, false, (42921/100000)⟩, ⟨57, false, (27303/200000)⟩, ⟨689, false, (212297/500000)⟩, ⟨479, true, (65141/500000)⟩, ⟨456, true, (275261/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [3, 9, 68, 69, 18, 35], ⟨368, true, (157181/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [4, 10, 69, 70, 12, 3], ⟨156, false, (448423/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,9), 7, 0,9, true⟩, [55, 63, 69, 37, 27, 26], ⟨79, true, (206569/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,2, false⟩, [55, 41, 9, 67, 30, 79, 33], ⟨27, true, (145801/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [56, 42, 10, 68, 48, 50, 28], ⟨78, true, (829/2500)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,5, false⟩, [3, 14, 68, 38, 75, 5], ⟨357, true, (96907/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,5, false⟩, [4, 15, 69, 39, 23, 13], ⟨457, true, (7199/50000)⟩⟩, ⟨.barycentric ⟨(6,8,9), 7, 0,1, true⟩, [12, 68, 69, 41, 15, 53, 81], ⟨17, true, (129711/1000000)⟩⟩]
def state59 : List Endpoint := [⟨17, true, (129711/1000000)⟩, ⟨457, true, (7199/50000)⟩, ⟨357, true, (96907/500000)⟩, ⟨78, true, (829/2500)⟩, ⟨27, true, (145801/500000)⟩, ⟨79, true, (206569/1000000)⟩, ⟨156, false, (448423/1000000)⟩, ⟨368, true, (157181/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨17, true, (129711/1000000)⟩, ⟨457, true, (7199/50000)⟩, ⟨357, true, (96907/500000)⟩, ⟨78, true, (829/2500)⟩, ⟨27, true, (145801/500000)⟩, ⟨79, true, (206569/1000000)⟩, ⟨368, true, (157181/1000000)⟩, ⟨356, true, (95067/500000)⟩, ⟨56, false, (223113/500000)⟩, ⟨167, true, (8443/40000)⟩, ⟨146, true, (79219/250000)⟩, ⟨135, false, (365179/500000)⟩, ⟨134, false, (326987/500000)⟩, ⟨168, true, (95291/500000)⟩, ⟨59, true, (171091/1000000)⟩, ⟨189, true, (25001/50000)⟩, ⟨28, true, (50891/125000)⟩, ⟨157, true, (7353/62500)⟩, ⟨678, true, (108581/500000)⟩, ⟨346, true, (1609/8000)⟩, ⟨137, true, (387321/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨378, false, (327238325859/1000000000000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨35, false, (395113/500000)⟩, ⟨29, false, (201045398393/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 7, 8, 9, 17, 18, 19, 20, 21, 22, 24, 34, 41, 42, 44, 56, 58, 62, 64, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 82, 83, 84] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 0, [4, 37, 35], ⟨25, true, (238801/500000)⟩⟩, ⟨.polynomial 157, [25, 38, 3], ⟨37, false, (125853/250000)⟩⟩, ⟨.polynomial 79, [5, 7, 28], ⟨89, true, (631169/1000000)⟩⟩, ⟨.polynomial 84, [22, 36, 13], ⟨134, true, (611001/1000000)⟩⟩, ⟨.polynomial 148, [15, 11, 37], ⟨156, false, (55903/125000)⟩⟩, ⟨.polynomial 158, [7, 25, 22], ⟨135, true, (698783/1000000)⟩⟩, ⟨.polynomial 158, [17, 8, 23], ⟨137, false, (26181/62500)⟩⟩, ⟨.polynomial 4, [40, 39, 16], ⟨137, true, (15883/40000)⟩⟩]
def state60 : List Endpoint := [⟨137, true, (15883/40000)⟩, ⟨137, false, (26181/62500)⟩, ⟨135, true, (698783/1000000)⟩, ⟨156, false, (55903/125000)⟩, ⟨134, true, (611001/1000000)⟩, ⟨89, true, (631169/1000000)⟩, ⟨37, false, (125853/250000)⟩, ⟨25, true, (238801/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 4, [1, 41, 40], ⟨167, false, (3639/15625)⟩⟩, ⟨.polynomial 86, [42, 15, 22], ⟨138, true, (440763/1000000)⟩⟩, ⟨.polynomial 87, [11, 39, 27], ⟨145, true, (88657/250000)⟩⟩, ⟨.polynomial 126, [28, 39, 20], ⟨156, true, (421723/1000000)⟩⟩, ⟨.polynomial 8, [11, 48, 50, 26, 37], ⟨15, true, (37509/250000)⟩⟩, ⟨.polynomial 92, [51, 10, 29, 49, 38], ⟨18, true, (60037/250000)⟩⟩, ⟨.polynomial 95, [8, 46, 16, 47, 7], ⟨356, true, (198167/1000000)⟩⟩, ⟨.polynomial 17, [11, 45, 49, 4, 36], ⟨148, true, (11739/40000)⟩⟩]
def state61 : List Endpoint := [⟨148, true, (11739/40000)⟩, ⟨356, true, (198167/1000000)⟩, ⟨18, true, (60037/250000)⟩, ⟨15, true, (37509/250000)⟩, ⟨156, true, (421723/1000000)⟩, ⟨145, true, (88657/250000)⟩, ⟨138, true, (440763/1000000)⟩, ⟨167, false, (3639/15625)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 159, [3, 44, 53, 4, 24], ⟨157, true, (59581/500000)⟩⟩, ⟨.polynomial 160, [11, 45, 2, 0, 12], ⟨357, true, (6191/31250)⟩⟩, ⟨.polynomial 100, [10, 2, 8, 47, 30], ⟨178, true, (240869/1000000)⟩⟩, ⟨.polynomial 161, [56, 11, 19, 1, 17], ⟨157, true, (124401/1000000)⟩⟩, ⟨.polynomial 162, [12, 48, 52, 0, 11], ⟨357, true, (41647/200000)⟩⟩, ⟨.polynomial 28, [13, 47, 52, 2, 43], ⟨179, true, (181301/1000000)⟩⟩, ⟨.polynomial 163, [2, 40, 50, 3, 13], ⟨578, true, (10609/50000)⟩⟩, ⟨.polynomial 164, [3, 50, 51, 1, 14], ⟨579, true, (15259/125000)⟩⟩]
def state62 : List Endpoint := [⟨579, true, (15259/125000)⟩, ⟨578, true, (10609/50000)⟩, ⟨179, true, (181301/1000000)⟩, ⟨357, true, (41647/200000)⟩, ⟨157, true, (124401/1000000)⟩, ⟨178, true, (240869/1000000)⟩, ⟨357, true, (6191/31250)⟩, ⟨157, true, (59581/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨579, true, (15259/125000)⟩, ⟨578, true, (10609/50000)⟩, ⟨357, true, (41647/200000)⟩, ⟨18, true, (60037/250000)⟩, ⟨137, true, (15883/40000)⟩, ⟨135, false, (365179/500000)⟩, ⟨189, true, (25001/50000)⟩, ⟨89, false, (145916827787/200000000000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 3, 10, 16, 35, 39, 47, 60, 61] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 154, [3, 0, 6, 9, 8, 1, 7], ⟨157, true, (32741/250000)⟩⟩, ⟨.polynomial 165, [3, 5, 0], ⟨135, true, (368137/500000)⟩⟩]
def state63 : List Endpoint := [⟨135, true, (368137/500000)⟩, ⟨157, true, (32741/250000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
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
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  exact false_of_endpoints (index := areaIndex (3,5,1))
    (l := 0) (u := 7) (low := (368137/500000)) (high := (365179/500000))
    hstate63 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hcut0 : CoordinateCut.Holds (physical a h b c e f X) ⟨8,(198269/400000),false⟩)
    (hcut1 : CoordinateCut.Holds (physical a h b c e f X) ⟨5,(325103/500000),false⟩)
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
  have hbox := Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS
  exact Stage2.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAPR hBEP hBFP hCPS hEQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmmppmmmphh
