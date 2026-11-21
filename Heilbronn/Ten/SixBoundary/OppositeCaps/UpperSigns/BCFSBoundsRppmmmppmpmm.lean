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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmppmpm

/-! The scalar contradiction of the BC/FS route BoundsRppmmmppmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmppmpmm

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,4) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-5548574421/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-19049267599/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((860559817/10000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((457578637/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-2482353583/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((25176152303/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-51356352267/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((8118189251/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((671985218329/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((4201126679/6250000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (9,3,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨158, false, (412301510397/500000000000)⟩, ⟨149, false, (57813/125000)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨138, false, (671985218329/1000000000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨349, false, (410638991619/500000000000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨128, false, (827262505383/1000000000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨248, false, (327706887651/500000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨237, false, (585807209429/1000000000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨45, false, (80313993039/125000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨34, false, (416962704807/500000000000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨25, false, (343903297327/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (146024256953/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (37141880743/125000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨245, true, (174417430867/1000000000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (357415274727/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (412301510397/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((412301510397/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (57813/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((57813/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (4201126679/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((4201126679/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (671985218329/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((671985218329/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (438123/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((438123/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (410638991619/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((410638991619/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (875743/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((875743/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (827262505383/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((827262505383/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (825582569133/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((825582569133/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (327706887651/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((327706887651/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (875743/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((875743/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (585807209429/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((585807209429/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (655408688429/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((655408688429/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (801950120871/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((801950120871/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (80313993039/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((80313993039/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (51563776521/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((51563776521/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (438123/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((438123/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (416962704807/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((416962704807/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (53255280567/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((53255280567/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (343903297327/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((343903297327/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (124257/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-124257/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (146024256953/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-146024256953/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (61877/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-61877/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (37141880743/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-37141880743/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (67187/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-67187/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (174417430867/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-174417430867/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (357415274727/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmppmpm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-357415274727/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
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
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 39, 29], ⟨347, false, (503743/1000000)⟩⟩, ⟨.polynomial 1, [79, 66, 77, 73, 20], ⟨13, true, (26603/250000)⟩⟩, ⟨.polynomial 2, [78, 68, 76, 70, 22], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 3, [79, 54, 77, 56, 10], ⟨24, true, (212639/1000000)⟩⟩, ⟨.polynomial 4, [82, 49, 2, 64, 21], ⟨123, true, (28249/250000)⟩⟩, ⟨.polynomial 5, [50, 40, 48, 45, 7], ⟨346, true, (5457/40000)⟩⟩, ⟨.polynomial 6, [48, 41, 47, 46, 8], ⟨356, true, (6731/50000)⟩⟩, ⟨.polynomial 7, [3, 35, 75, 58, 17], ⟨48, true, (156629/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (156629/1000000)⟩, ⟨356, true, (6731/50000)⟩, ⟨346, true, (5457/40000)⟩, ⟨123, true, (28249/250000)⟩, ⟨24, true, (212639/1000000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨13, true, (26603/250000)⟩, ⟨347, false, (503743/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [80, 57, 71, 67, 27], ⟨357, true, (131561/1000000)⟩⟩, ⟨.polynomial 9, [4, 38, 62, 48, 15], ⟨127, true, (91619/500000)⟩⟩, ⟨.polynomial 10, [52, 39, 49, 43, 16], ⟨157, true, (56643/500000)⟩⟩, ⟨.polynomial 11, [56, 36, 49, 44, 15], ⟨149, true, (113221/1000000)⟩⟩, ⟨.polynomial 12, [82, 41, 79, 51, 11], ⟨17, true, (12877/125000)⟩⟩, ⟨.polynomial 13, [2, 91, 52, 90, 4, 89, 17], ⟨27, true, (114821/1000000)⟩⟩, ⟨.polynomial 14, [68, 84, 46, 92, 63, 87, 30], ⟨247, true, (103339/1000000)⟩⟩, ⟨.polynomial 15, [55, 0, 52, 68, 54, 67, 27], ⟨167, true, (130521/1000000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (130521/1000000)⟩, ⟨247, true, (103339/1000000)⟩, ⟨27, true, (114821/1000000)⟩, ⟨17, true, (12877/125000)⟩, ⟨149, true, (113221/1000000)⟩, ⟨157, true, (56643/500000)⟩, ⟨127, true, (91619/500000)⟩, ⟨357, true, (131561/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [56, 66, 51, 69, 54, 68, 28], ⟨169, true, (7901/50000)⟩⟩, ⟨.polynomial 17, [63, 92, 86, 75, 89, 69, 34], ⟨256, true, (12231/100000)⟩⟩, ⟨.polynomial 18, [91, 67, 64, 4, 87, 75, 34], ⟨247, true, (28597/200000)⟩⟩, ⟨.polynomial 19, [65, 93, 88, 75, 91, 70, 36], ⟨258, true, (304703/1000000)⟩⟩, ⟨.polynomial 20, [79, 49, 69, 65, 77, 53, 30], ⟨357, true, (71457/500000)⟩⟩, ⟨.polynomial 21, [78, 9, 55, 74, 76, 50, 27], ⟨279, true, (61389/500000)⟩⟩, ⟨.polynomial 22, [71, 50, 69, 55, 2, 51, 32], ⟨578, true, (101573/1000000)⟩⟩, ⟨.polynomial 23, [76, 84, 91, 71, 99, 50, 43], ⟨168, true, (15323/125000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (15323/125000)⟩, ⟨578, true, (101573/1000000)⟩, ⟨279, true, (61389/500000)⟩, ⟨357, true, (71457/500000)⟩, ⟨258, true, (304703/1000000)⟩, ⟨247, true, (28597/200000)⟩, ⟨256, true, (12231/100000)⟩, ⟨169, true, (7901/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [10, 87, 73], ⟨25, true, (300821/1000000)⟩⟩, ⟨.polynomial 25, [92, 12, 54], ⟨14, true, (36127/125000)⟩⟩, ⟨.polynomial 26, [84, 78, 20], ⟨234, true, (12897/40000)⟩⟩, ⟨.polynomial 27, [8, 5, 53], ⟨249, true, (358763/1000000)⟩⟩, ⟨.polynomial 28, [7, 62, 51], ⟨359, true, (164457/500000)⟩⟩, ⟨.polynomial 29, [69, 66, 13], ⟨137, true, (316521/1000000)⟩⟩, ⟨.polynomial 30, [70, 65, 13], ⟨139, true, (17201/50000)⟩⟩, ⟨.polynomial 31, [4], ⟨123, true, (12897/40000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (12897/40000)⟩, ⟨139, true, (17201/50000)⟩, ⟨137, true, (316521/1000000)⟩, ⟨359, true, (164457/500000)⟩, ⟨249, true, (358763/1000000)⟩, ⟨234, true, (12897/40000)⟩, ⟨14, true, (36127/125000)⟩, ⟨25, true, (300821/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [51, 81, 95, 18, 24, 83, 63], ⟨478, true, (3961/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [51, 81, 94, 108, 102, 87, 64], ⟨456, true, (139699/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [50, 27, 98, 105, 96, 3, 59], ⟨169, true, (6917/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [51, 14, 98, 105, 97, 4, 60], ⟨179, true, (119641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [51, 72, 97, 107, 10, 81, 64], ⟨146, true, (71131/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [52, 73, 98, 108, 24, 7, 59], ⟨167, true, (1689/12500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [52, 70, 101, 105, 113, 90, 20], ⟨267, true, (48621/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [51, 33, 91, 97, 14, 111, 108], ⟨56, true, (342429/1000000)⟩⟩]
def state4 : List Endpoint := [⟨56, true, (342429/1000000)⟩, ⟨267, true, (48621/500000)⟩, ⟨167, true, (1689/12500)⟩, ⟨146, true, (71131/200000)⟩, ⟨179, true, (119641/1000000)⟩, ⟨169, true, (6917/40000)⟩, ⟨456, true, (139699/1000000)⟩, ⟨478, true, (3961/31250)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨56, true, (342429/1000000)⟩, ⟨267, true, (48621/500000)⟩, ⟨167, true, (1689/12500)⟩, ⟨146, true, (71131/200000)⟩, ⟨179, true, (119641/1000000)⟩, ⟨169, true, (6917/40000)⟩, ⟨456, true, (139699/1000000)⟩, ⟨478, true, (3961/31250)⟩, ⟨123, true, (12897/40000)⟩, ⟨137, true, (316521/1000000)⟩, ⟨359, true, (164457/500000)⟩, ⟨249, true, (358763/1000000)⟩, ⟨234, true, (12897/40000)⟩, ⟨14, true, (36127/125000)⟩, ⟨25, true, (300821/1000000)⟩, ⟨168, true, (15323/125000)⟩, ⟨578, true, (101573/1000000)⟩, ⟨279, true, (61389/500000)⟩, ⟨357, true, (71457/500000)⟩, ⟨247, true, (28597/200000)⟩, ⟨256, true, (12231/100000)⟩, ⟨149, true, (113221/1000000)⟩, ⟨157, true, (56643/500000)⟩, ⟨127, true, (91619/500000)⟩, ⟨346, true, (5457/40000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨158, false, (412301510397/500000000000)⟩, ⟨149, false, (57813/125000)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨138, false, (671985218329/1000000000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨349, false, (410638991619/500000000000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨248, false, (327706887651/500000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨237, false, (585807209429/1000000000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨245, true, (174417430867/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 28, 29, 30, 34, 37, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 55, 56, 58, 61, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 82, 84, 85, 86, 88, 89, 91, 92, 93, 94, 96, 97, 98, 101, 102, 103, 107, 109, 111, 112, 114, 116, 118] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [37, 24, 65, 70, 63, 18, 51], ⟨567, true, (50041/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [37, 57, 2, 71, 65, 60, 8], ⟨468, true, (63943/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [36, 0, 64, 67, 81, 15, 27], ⟨16, true, (125403/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [36, 25, 26, 66, 15, 64, 63], ⟨347, true, (53813/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [37, 26, 27, 67, 69, 10, 7], ⟨467, true, (16619/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [38, 27, 28, 68, 69, 55, 52], ⟨478, true, (5579/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [38, 54, 15, 2, 14, 72], ⟨127, true, (57127/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [39, 55, 16, 3, 39], ⟨137, false, (567491/1000000)⟩⟩]
def state5 : List Endpoint := [⟨137, false, (567491/1000000)⟩, ⟨127, true, (57127/250000)⟩, ⟨478, true, (5579/40000)⟩, ⟨467, true, (16619/125000)⟩, ⟨347, true, (53813/250000)⟩, ⟨16, true, (125403/1000000)⟩, ⟨468, true, (63943/500000)⟩, ⟨567, true, (50041/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [40, 56, 17, 4, 66, 60], ⟨157, true, (11861/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [39, 0, 18, 27, 89, 23, 88], ⟨27, true, (168069/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [2, 12, 66, 67, 18, 79], ⟨236, true, (98561/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 13, 67, 68, 71, 7], ⟨346, true, (149007/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 14, 68, 69, 71, 59, 6], ⟨468, true, (131097/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [42, 28, 68, 70, 93, 92, 91], ⟨26, true, (118741/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [42, 19, 68, 71, 72, 24], ⟨356, true, (70763/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [43, 20, 69, 72, 47, 36], ⟨146, false, (617751/1000000)⟩⟩]
def state6 : List Endpoint := [⟨146, false, (617751/1000000)⟩, ⟨356, true, (70763/500000)⟩, ⟨26, true, (118741/1000000)⟩, ⟨468, true, (131097/1000000)⟩, ⟨346, true, (149007/1000000)⟩, ⟨236, true, (98561/1000000)⟩, ⟨27, true, (168069/1000000)⟩, ⟨157, true, (11861/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,9, true⟩, [44, 21, 70, 73, 47, 43], ⟨469, false, (164503/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [45, 22, 71, 74, 47, 62], ⟨156, false, (38807/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 20, 13, 66, 67, 63, 62], ⟨579, true, (121001/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 61, 65, 14, 32, 16, 91], ⟨17, true, (125283/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 22, 19, 11, 81, 80, 8], ⟨347, true, (220493/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [47, 64, 37, 12, 21, 18, 92], ⟨67, true, (62561/500000)⟩⟩, ⟨.polynomial 32, [12, 95, 85], ⟨25, true, (354069/1000000)⟩⟩, ⟨.polynomial 33, [99, 1, 79], ⟨37, true, (155561/500000)⟩⟩]
def state7 : List Endpoint := [⟨37, true, (155561/500000)⟩, ⟨25, true, (354069/1000000)⟩, ⟨67, true, (62561/500000)⟩, ⟨347, true, (220493/1000000)⟩, ⟨17, true, (125283/1000000)⟩, ⟨579, true, (121001/1000000)⟩, ⟨156, false, (38807/62500)⟩, ⟨469, false, (164503/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨37, true, (155561/500000)⟩, ⟨25, true, (354069/1000000)⟩, ⟨347, true, (220493/1000000)⟩, ⟨17, true, (125283/1000000)⟩, ⟨579, true, (121001/1000000)⟩, ⟨156, false, (38807/62500)⟩, ⟨356, true, (70763/500000)⟩, ⟨26, true, (118741/1000000)⟩, ⟨468, true, (131097/1000000)⟩, ⟨346, true, (149007/1000000)⟩, ⟨236, true, (98561/1000000)⟩, ⟨157, true, (11861/100000)⟩, ⟨127, true, (57127/250000)⟩, ⟨478, true, (5579/40000)⟩, ⟨467, true, (16619/125000)⟩, ⟨567, true, (50041/500000)⟩, ⟨56, true, (342429/1000000)⟩, ⟨267, true, (48621/500000)⟩, ⟨167, true, (1689/12500)⟩, ⟨179, true, (119641/1000000)⟩, ⟨169, true, (6917/40000)⟩, ⟨456, true, (139699/1000000)⟩, ⟨123, true, (12897/40000)⟩, ⟨249, true, (358763/1000000)⟩, ⟨279, true, (61389/500000)⟩, ⟨357, true, (71457/500000)⟩, ⟨247, true, (28597/200000)⟩, ⟨256, true, (12231/100000)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨245, true, (174417430867/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 3, 4, 5, 6, 9, 10, 11, 12, 13, 15, 17, 18, 19, 23, 24, 25, 26, 28, 29, 30, 32, 35, 41, 42, 43, 44, 52, 54, 56, 57, 59, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 95, 96, 97, 98, 99, 100, 101, 103, 104] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 34, [65, 3, 42], ⟨14, true, (311283/1000000)⟩⟩, ⟨.polynomial 35, [11, 59, 10], ⟨234, true, (42571/125000)⟩⟩, ⟨.polynomial 36, [12, 29, 8], ⟨235, true, (362397/1000000)⟩⟩, ⟨.polynomial 37, [13, 20, 53], ⟨237, true, (288803/1000000)⟩⟩, ⟨.polynomial 38, [62, 60, 12], ⟨248, true, (317097/1000000)⟩⟩, ⟨.polynomial 39, [62, 17, 16], ⟨125, true, (220059/500000)⟩⟩, ⟨.polynomial 40, [63, 30, 10], ⟨259, true, (336779/1000000)⟩⟩, ⟨.polynomial 0, [37, 9, 49], ⟨137, false, (2249/4000)⟩⟩]
def state8 : List Endpoint := [⟨137, false, (2249/4000)⟩, ⟨259, true, (336779/1000000)⟩, ⟨125, true, (220059/500000)⟩, ⟨248, true, (317097/1000000)⟩, ⟨237, true, (288803/1000000)⟩, ⟨235, true, (362397/1000000)⟩, ⟨234, true, (42571/125000)⟩, ⟨14, true, (311283/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [10, 55, 49], ⟨349, true, (406493/1000000)⟩⟩, ⟨.polynomial 42, [34, 56, 13], ⟨359, true, (71383/200000)⟩⟩, ⟨.polynomial 43, [61, 60, 28], ⟨137, true, (2007/6250)⟩⟩, ⟨.polynomial 44, [62, 59, 31], ⟨139, true, (14357/40000)⟩⟩, ⟨.polynomial 45, [54, 25, 51], ⟨148, true, (13019/40000)⟩⟩, ⟨.polynomial 46, [28, 17, 51], ⟨569, true, (314083/1000000)⟩⟩, ⟨.polynomial 47, [36, 64, 10, 65, 6], ⟨236, true, (101101/1000000)⟩⟩, ⟨.polynomial 5, [69, 63, 6, 66, 43], ⟨346, true, (152259/1000000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (152259/1000000)⟩, ⟨236, true, (101101/1000000)⟩, ⟨569, true, (314083/1000000)⟩, ⟨148, true, (13019/40000)⟩, ⟨139, true, (14357/40000)⟩, ⟨137, true, (2007/6250)⟩, ⟨359, true, (71383/200000)⟩, ⟨349, true, (406493/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 6, [68, 64, 6, 67, 44], ⟨356, true, (727/5000)⟩⟩, ⟨.polynomial 48, [86, 71, 16, 39, 49], ⟨13, true, (37661/200000)⟩⟩, ⟨.polynomial 49, [0, 60, 17, 7, 48], ⟨17, true, (134139/1000000)⟩⟩, ⟨.polynomial 50, [1, 59, 82, 71, 47], ⟨15, true, (122071/1000000)⟩⟩, ⟨.polynomial 9, [42, 62, 79, 9, 50], ⟨127, true, (23133/100000)⟩⟩, ⟨.polynomial 10, [73, 63, 10, 67, 51], ⟨157, true, (59631/500000)⟩⟩, ⟨.polynomial 11, [76, 62, 10, 68, 51], ⟨149, true, (24911/200000)⟩⟩, ⟨.polynomial 15, [74, 49, 73, 82, 12, 81, 56], ⟨167, true, (142123/1000000)⟩⟩]
def state10 : List Endpoint := [⟨167, true, (142123/1000000)⟩, ⟨149, true, (24911/200000)⟩, ⟨157, true, (59631/500000)⟩, ⟨127, true, (23133/100000)⟩, ⟨15, true, (122071/1000000)⟩, ⟨17, true, (134139/1000000)⟩, ⟨13, true, (37661/200000)⟩, ⟨356, true, (727/5000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [75, 47, 72, 83, 12, 82, 57], ⟨169, true, (35621/200000)⟩⟩, ⟨.polynomial 51, [26, 14, 82, 7, 89, 47, 54], ⟨27, true, (91981/500000)⟩⟩, ⟨.polynomial 52, [86, 77, 47, 48, 84, 78, 56], ⟨256, true, (28731/200000)⟩⟩, ⟨.polynomial 53, [87, 16, 72, 49, 84, 81, 56], ⟨247, true, (171797/1000000)⟩⟩, ⟨.polynomial 54, [86, 17, 42, 50, 0, 79, 58], ⟨267, true, (50647/500000)⟩⟩, ⟨.polynomial 55, [2, 17, 15, 51, 22, 80, 58], ⟨269, true, (210157/1000000)⟩⟩, ⟨.polynomial 56, [70, 32, 18, 75, 20, 72, 59], ⟨479, true, (99377/1000000)⟩⟩, ⟨.polynomial 57, [29, 9, 85, 88, 53, 76, 63], ⟨357, true, (154319/1000000)⟩⟩]
def state11 : List Endpoint := [⟨357, true, (154319/1000000)⟩, ⟨479, true, (99377/1000000)⟩, ⟨269, true, (210157/1000000)⟩, ⟨267, true, (50647/500000)⟩, ⟨247, true, (171797/1000000)⟩, ⟨256, true, (28731/200000)⟩, ⟨27, true, (91981/500000)⟩, ⟨169, true, (35621/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [100, 51, 12, 79, 14, 36, 61], ⟨79, true, (33429/250000)⟩⟩, ⟨.polynomial 59, [30, 52, 27, 80, 55, 37, 62], ⟨279, true, (35179/250000)⟩⟩, ⟨.polynomial 24, [8, 98, 91], ⟨25, true, (184981/500000)⟩⟩, ⟨.polynomial 25, [100, 16, 77], ⟨14, true, (320139/1000000)⟩⟩, ⟨.polynomial 26, [21, 94, 20], ⟨234, true, (8659/25000)⟩⟩, ⟨.polynomial 60, [22, 8, 87], ⟨237, true, (59079/200000)⟩⟩, ⟨.polynomial 61, [40, 85, 7], ⟨349, true, (41287/100000)⟩⟩, ⟨.polynomial 28, [7, 86, 43], ⟨359, true, (1151/3125)⟩⟩]
def state12 : List Endpoint := [⟨359, true, (1151/3125)⟩, ⟨349, true, (41287/100000)⟩, ⟨237, true, (59079/200000)⟩, ⟨234, true, (8659/25000)⟩, ⟨14, true, (320139/1000000)⟩, ⟨25, true, (184981/500000)⟩, ⟨279, true, (35179/250000)⟩, ⟨79, true, (33429/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨359, true, (1151/3125)⟩, ⟨349, true, (41287/100000)⟩, ⟨237, true, (59079/200000)⟩, ⟨234, true, (8659/25000)⟩, ⟨14, true, (320139/1000000)⟩, ⟨25, true, (184981/500000)⟩, ⟨279, true, (35179/250000)⟩, ⟨79, true, (33429/250000)⟩, ⟨357, true, (154319/1000000)⟩, ⟨479, true, (99377/1000000)⟩, ⟨269, true, (210157/1000000)⟩, ⟨247, true, (171797/1000000)⟩, ⟨256, true, (28731/200000)⟩, ⟨27, true, (91981/500000)⟩, ⟨169, true, (35621/200000)⟩, ⟨167, true, (142123/1000000)⟩, ⟨149, true, (24911/200000)⟩, ⟨157, true, (59631/500000)⟩, ⟨127, true, (23133/100000)⟩, ⟨17, true, (134139/1000000)⟩, ⟨13, true, (37661/200000)⟩, ⟨356, true, (727/5000)⟩, ⟨346, true, (152259/1000000)⟩, ⟨236, true, (101101/1000000)⟩, ⟨569, true, (314083/1000000)⟩, ⟨148, true, (13019/40000)⟩, ⟨137, false, (2249/4000)⟩, ⟨248, true, (317097/1000000)⟩, ⟨37, true, (155561/500000)⟩, ⟨347, true, (220493/1000000)⟩, ⟨156, false, (38807/62500)⟩, ⟨26, true, (118741/1000000)⟩, ⟨567, true, (50041/500000)⟩, ⟨56, true, (342429/1000000)⟩, ⟨456, true, (139699/1000000)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 32, 35, 40, 42, 45, 47, 55, 56, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [57, 56, 15], ⟨137, true, (328123/1000000)⟩⟩, ⟨.polynomial 30, [58, 55, 15], ⟨139, true, (72821/200000)⟩⟩, ⟨.polynomial 62, [19, 34, 17], ⟨156, true, (361467/1000000)⟩⟩, ⟨.polynomial 31, [6], ⟨123, true, (8659/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 25, 37, 76, 72, 2, 51], ⟨169, true, (39789/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 13, 74, 33, 73, 3, 52], ⟨179, true, (121773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [48, 61, 73, 78, 10, 66, 31], ⟨146, true, (38853/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 1,7, true⟩, [49, 62, 74, 79, 26, 6, 53], ⟨167, true, (71413/500000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (71413/500000)⟩, ⟨146, true, (38853/100000)⟩, ⟨179, true, (121773/1000000)⟩, ⟨169, true, (39789/200000)⟩, ⟨123, true, (8659/25000)⟩, ⟨156, true, (361467/1000000)⟩, ⟨139, true, (72821/200000)⟩, ⟨137, true, (328123/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [49, 17, 15, 78, 39, 72, 18], ⟨267, true, (6861/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 31, 73, 32, 14, 82, 80], ⟨56, true, (179509/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 32, 74, 33, 23, 38, 80], ⟨67, true, (72541/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 33, 75, 34, 74, 19, 62], ⟨567, true, (1017/10000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [50, 29, 30, 75, 76, 46, 5], ⟨467, true, (223/1600)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [51, 30, 31, 76, 40, 63, 38], ⟨478, true, (3789/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [51, 62, 13, 43, 34, 18], ⟨17, true, (69973/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [52, 63, 14, 44, 11, 80], ⟨127, true, (23817/100000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (23817/100000)⟩, ⟨17, true, (69973/500000)⟩, ⟨478, true, (3789/25000)⟩, ⟨467, true, (223/1600)⟩, ⟨567, true, (1017/10000)⟩, ⟨67, true, (72541/500000)⟩, ⟨56, true, (179509/500000)⟩, ⟨267, true, (6861/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [53, 64, 15, 45, 74, 68], ⟨157, true, (1879/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [53, 14, 74, 38, 92, 22, 91], ⟨26, true, (24479/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [54, 1, 17, 26, 93, 23, 92], ⟨27, true, (24589/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [45, 11, 75, 76, 15, 21], ⟨236, true, (2123/20000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [46, 12, 76, 77, 79, 45, 6], ⟨468, true, (141139/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [56, 16, 75, 78, 81, 22], ⟨346, true, (153141/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [57, 17, 76, 79, 80, 22], ⟨356, true, (73489/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [58, 18, 77, 80, 60, 39], ⟨146, false, (308091/500000)⟩⟩]
def state15 : List Endpoint := [⟨146, false, (308091/500000)⟩, ⟨356, true, (73489/500000)⟩, ⟨346, true, (153141/1000000)⟩, ⟨468, true, (141139/1000000)⟩, ⟨236, true, (2123/20000)⟩, ⟨27, true, (24589/125000)⟩, ⟨26, true, (24479/200000)⟩, ⟨157, true, (1879/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 16, 11, 72, 73, 71, 48], ⟨579, true, (126367/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [55, 17, 13, 8, 86, 85, 3], ⟨347, true, (111423/500000)⟩⟩, ⟨.polynomial 32, [7, 95, 89], ⟨25, true, (47839/125000)⟩⟩, ⟨.polynomial 34, [97, 12, 75], ⟨14, true, (162973/500000)⟩⟩, ⟨.polynomial 36, [8, 40, 5], ⟨235, true, (396783/1000000)⟩⟩, ⟨.polynomial 37, [9, 20, 85], ⟨237, true, (154463/500000)⟩⟩, ⟨.polynomial 38, [94, 92, 9], ⟨248, true, (327139/1000000)⟩⟩, ⟨.polynomial 39, [94, 15, 14], ⟨125, true, (225713/500000)⟩⟩]
def state16 : List Endpoint := [⟨125, true, (225713/500000)⟩, ⟨248, true, (327139/1000000)⟩, ⟨237, true, (154463/500000)⟩, ⟨235, true, (396783/1000000)⟩, ⟨14, true, (162973/500000)⟩, ⟨25, true, (47839/125000)⟩, ⟨347, true, (111423/500000)⟩, ⟨579, true, (126367/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨125, true, (225713/500000)⟩, ⟨248, true, (327139/1000000)⟩, ⟨237, true, (154463/500000)⟩, ⟨235, true, (396783/1000000)⟩, ⟨14, true, (162973/500000)⟩, ⟨25, true, (47839/125000)⟩, ⟨347, true, (111423/500000)⟩, ⟨579, true, (126367/1000000)⟩, ⟨356, true, (73489/500000)⟩, ⟨26, true, (24479/200000)⟩, ⟨478, true, (3789/25000)⟩, ⟨567, true, (1017/10000)⟩, ⟨67, true, (72541/500000)⟩, ⟨56, true, (179509/500000)⟩, ⟨267, true, (6861/62500)⟩, ⟨167, true, (71413/500000)⟩, ⟨179, true, (121773/1000000)⟩, ⟨169, true, (39789/200000)⟩, ⟨123, true, (8659/25000)⟩, ⟨279, true, (35179/250000)⟩, ⟨357, true, (154319/1000000)⟩, ⟨479, true, (99377/1000000)⟩, ⟨247, true, (171797/1000000)⟩, ⟨13, true, (37661/200000)⟩, ⟨156, false, (38807/62500)⟩, ⟨456, true, (139699/1000000)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 18, 20, 21, 22, 23, 24, 26, 27, 28, 38, 40, 41, 43, 52, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 40, [54, 19, 7], ⟨259, true, (360083/1000000)⟩⟩, ⟨.polynomial 0, [29, 7, 40], ⟨137, false, (559897/1000000)⟩⟩, ⟨.polynomial 41, [8, 46, 23], ⟨349, true, (415223/1000000)⟩⟩, ⟨.polynomial 42, [23, 47, 10], ⟨359, true, (186843/500000)⟩⟩, ⟨.polynomial 43, [52, 51, 19], ⟨137, true, (164413/500000)⟩⟩, ⟨.polynomial 44, [53, 50, 22], ⟨139, true, (76989/200000)⟩⟩, ⟨.polynomial 45, [45, 16, 43], ⟨148, true, (8439/25000)⟩⟩, ⟨.polynomial 46, [18, 14, 43], ⟨569, true, (321067/1000000)⟩⟩]
def state17 : List Endpoint := [⟨569, true, (321067/1000000)⟩, ⟨148, true, (8439/25000)⟩, ⟨139, true, (76989/200000)⟩, ⟨137, true, (164413/500000)⟩, ⟨359, true, (186843/500000)⟩, ⟨349, true, (415223/1000000)⟩, ⟨137, false, (559897/1000000)⟩, ⟨259, true, (360083/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 63, [71, 56, 31, 16, 35], ⟨36, true, (52621/500000)⟩⟩, ⟨.polynomial 47, [27, 56, 11, 57, 7], ⟨236, true, (27211/250000)⟩⟩, ⟨.polynomial 5, [61, 55, 7, 58, 36], ⟨346, true, (153467/1000000)⟩⟩, ⟨.polynomial 6, [60, 56, 7, 59, 37], ⟨356, true, (3693/25000)⟩⟩, ⟨.polynomial 64, [17, 64, 74, 15, 46], ⟨245, true, (45097/250000)⟩⟩, ⟨.polynomial 48, [77, 64, 17, 31, 43], ⟨13, true, (50653/250000)⟩⟩, ⟨.polynomial 49, [0, 53, 18, 9, 42], ⟨17, true, (143903/1000000)⟩⟩, ⟨.polynomial 50, [1, 53, 74, 64, 41], ⟨15, true, (124051/1000000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (124051/1000000)⟩, ⟨17, true, (143903/1000000)⟩, ⟨13, true, (50653/250000)⟩, ⟨245, true, (45097/250000)⟩, ⟨356, true, (3693/25000)⟩, ⟨346, true, (153467/1000000)⟩, ⟨236, true, (27211/250000)⟩, ⟨36, true, (52621/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 9, [34, 55, 72, 11, 44], ⟨127, true, (119301/500000)⟩⟩, ⟨.polynomial 10, [66, 56, 12, 60, 45], ⟨157, true, (30089/250000)⟩⟩, ⟨.polynomial 11, [69, 56, 12, 61, 45], ⟨149, true, (32061/250000)⟩⟩, ⟨.polynomial 15, [67, 41, 66, 75, 14, 74, 50], ⟨167, true, (29461/200000)⟩⟩, ⟨.polynomial 51, [25, 15, 74, 6, 80, 38, 47], ⟨27, true, (50471/250000)⟩⟩, ⟨.polynomial 52, [8, 69, 46, 39, 76, 70, 49], ⟨256, true, (148107/1000000)⟩⟩, ⟨.polynomial 53, [9, 17, 64, 40, 76, 73, 49], ⟨247, true, (178111/1000000)⟩⟩, ⟨.polynomial 55, [1, 17, 15, 41, 22, 71, 50], ⟨269, true, (14387/62500)⟩⟩]
def state19 : List Endpoint := [⟨269, true, (14387/62500)⟩, ⟨247, true, (178111/1000000)⟩, ⟨256, true, (148107/1000000)⟩, ⟨27, true, (50471/250000)⟩, ⟨167, true, (29461/200000)⟩, ⟨149, true, (32061/250000)⟩, ⟨157, true, (30089/250000)⟩, ⟨127, true, (119301/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 20, [27, 63, 78, 75, 26, 67, 54], ⟨357, true, (159669/1000000)⟩⟩, ⟨.polynomial 56, [63, 31, 19, 67, 21, 64, 52], ⟨479, true, (13021/125000)⟩⟩, ⟨.polynomial 58, [89, 42, 10, 70, 12, 33, 53], ⟨79, true, (138831/1000000)⟩⟩, ⟨.polynomial 59, [30, 43, 27, 71, 45, 34, 54], ⟨279, true, (153003/1000000)⟩⟩, ⟨.polynomial 24, [7, 88, 82], ⟨25, true, (96971/250000)⟩⟩, ⟨.polynomial 65, [20, 41, 76], ⟨37, true, (85831/250000)⟩⟩, ⟨.polynomial 25, [91, 15, 69], ⟨14, true, (329903/1000000)⟩⟩, ⟨.polynomial 26, [21, 86, 20], ⟨234, true, (355311/1000000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (355311/1000000)⟩, ⟨14, true, (329903/1000000)⟩, ⟨37, true, (85831/250000)⟩, ⟨25, true, (96971/250000)⟩, ⟨279, true, (153003/1000000)⟩, ⟨79, true, (138831/1000000)⟩, ⟨479, true, (13021/125000)⟩, ⟨357, true, (159669/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 60, [22, 46, 79], ⟨237, true, (15581/50000)⟩⟩, ⟨.polynomial 61, [39, 77, 7], ⟨349, true, (210007/500000)⟩⟩, ⟨.polynomial 28, [9, 78, 41], ⟨359, true, (94759/250000)⟩⟩, ⟨.polynomial 29, [83, 82, 15], ⟨137, true, (66661/200000)⟩⟩, ⟨.polynomial 62, [18, 47, 16], ⟨156, true, (369361/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨123, true, (355311/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 91, 96, 47, 100, 25, 79], ⟨456, true, (140741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 27, 52, 30, 98, 33, 77], ⟨169, true, (26577/125000)⟩⟩]
def state21 : List Endpoint := [⟨169, true, (26577/125000)⟩, ⟨456, true, (140741/1000000)⟩, ⟨123, true, (355311/1000000)⟩, ⟨156, true, (369361/1000000)⟩, ⟨137, true, (66661/200000)⟩, ⟨359, true, (94759/250000)⟩, ⟨349, true, (210007/500000)⟩, ⟨237, true, (15581/50000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 15, 100, 10, 99, 34, 78], ⟨179, true, (24797/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [74, 87, 99, 32, 10, 92, 34], ⟨146, true, (198567/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [74, 16, 15, 103, 51, 97, 18], ⟨267, true, (14091/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [74, 32, 98, 33, 14, 106, 105], ⟨56, true, (181691/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [75, 33, 99, 34, 23, 14, 105], ⟨67, true, (30803/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [76, 34, 100, 35, 99, 20, 87], ⟨567, true, (5123/50000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [75, 28, 29, 100, 101, 7, 4], ⟨467, true, (141057/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [76, 29, 30, 101, 48, 88, 40], ⟨478, true, (77341/500000)⟩⟩]
def state22 : List Endpoint := [⟨478, true, (77341/500000)⟩, ⟨467, true, (141057/1000000)⟩, ⟨567, true, (5123/50000)⟩, ⟨67, true, (30803/200000)⟩, ⟨56, true, (181691/500000)⟩, ⟨267, true, (14091/125000)⟩, ⟨146, true, (198567/500000)⟩, ⟨179, true, (24797/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨478, true, (77341/500000)⟩, ⟨467, true, (141057/1000000)⟩, ⟨567, true, (5123/50000)⟩, ⟨67, true, (30803/200000)⟩, ⟨56, true, (181691/500000)⟩, ⟨267, true, (14091/125000)⟩, ⟨179, true, (24797/200000)⟩, ⟨169, true, (26577/125000)⟩, ⟨456, true, (140741/1000000)⟩, ⟨123, true, (355311/1000000)⟩, ⟨156, true, (369361/1000000)⟩, ⟨137, true, (66661/200000)⟩, ⟨359, true, (94759/250000)⟩, ⟨349, true, (210007/500000)⟩, ⟨237, true, (15581/50000)⟩, ⟨14, true, (329903/1000000)⟩, ⟨25, true, (96971/250000)⟩, ⟨279, true, (153003/1000000)⟩, ⟨479, true, (13021/125000)⟩, ⟨357, true, (159669/1000000)⟩, ⟨247, true, (178111/1000000)⟩, ⟨256, true, (148107/1000000)⟩, ⟨167, true, (29461/200000)⟩, ⟨149, true, (32061/250000)⟩, ⟨13, true, (50653/250000)⟩, ⟨356, true, (3693/25000)⟩, ⟨569, true, (321067/1000000)⟩, ⟨148, true, (8439/25000)⟩, ⟨137, false, (559897/1000000)⟩, ⟨347, true, (111423/500000)⟩, ⟨156, false, (38807/62500)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 22, 23, 25, 26, 28, 29, 34, 36, 40, 41, 46, 54, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [33, 44, 11, 29, 24, 15], ⟨17, true, (36769/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [34, 45, 12, 30, 10, 62], ⟨127, true, (242301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [35, 46, 13, 31, 56, 50], ⟨157, true, (120991/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [35, 13, 56, 28, 73, 19, 72], ⟨26, true, (124297/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [36, 14, 57, 29, 72, 28], ⟨36, true, (53907/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [37, 2, 16, 24, 75, 21, 74], ⟨27, true, (205167/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [34, 28, 58, 59, 15, 20], ⟨236, true, (55389/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [35, 29, 59, 60, 62, 34, 7], ⟨468, true, (143867/1000000)⟩⟩]
def state23 : List Endpoint := [⟨468, true, (143867/1000000)⟩, ⟨236, true, (55389/500000)⟩, ⟨27, true, (205167/1000000)⟩, ⟨36, true, (53907/500000)⟩, ⟨26, true, (124297/1000000)⟩, ⟨157, true, (120991/1000000)⟩, ⟨127, true, (242301/1000000)⟩, ⟨17, true, (36769/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [39, 15, 58, 61, 64, 21], ⟨346, true, (15413/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [40, 16, 59, 62, 63, 21], ⟨356, true, (7423/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [41, 17, 60, 63, 43, 33], ⟨146, false, (76959/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 33, 12, 55, 56, 54, 37], ⟨579, true, (2549/20000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [42, 34, 14, 9, 69, 68, 3], ⟨347, true, (55943/250000)⟩⟩, ⟨.polynomial 32, [7, 78, 72], ⟨25, true, (391167/1000000)⟩⟩, ⟨.polynomial 33, [9, 17, 66], ⟨37, true, (354829/1000000)⟩⟩, ⟨.polynomial 34, [81, 14, 59], ⟨14, true, (83269/250000)⟩⟩]
def state24 : List Endpoint := [⟨14, true, (83269/250000)⟩, ⟨37, true, (354829/1000000)⟩, ⟨25, true, (391167/1000000)⟩, ⟨347, true, (55943/250000)⟩, ⟨579, true, (2549/20000)⟩, ⟨146, false, (76959/125000)⟩, ⟨356, true, (7423/50000)⟩, ⟨346, true, (15413/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 36, [9, 37, 6], ⟨235, true, (81469/200000)⟩⟩, ⟨.polynomial 37, [10, 22, 69], ⟨237, true, (158253/500000)⟩⟩, ⟨.polynomial 38, [78, 76, 10], ⟨248, true, (329867/1000000)⟩⟩, ⟨.polynomial 39, [78, 17, 16], ⟨125, true, (114073/250000)⟩⟩, ⟨.polynomial 40, [79, 37, 8], ⟨259, true, (373453/1000000)⟩⟩, ⟨.polynomial 0, [54, 8, 65], ⟨137, false, (558971/1000000)⟩⟩, ⟨.polynomial 41, [9, 71, 40], ⟨349, true, (21047/50000)⟩⟩, ⟨.polynomial 42, [42, 72, 11], ⟨359, true, (380119/1000000)⟩⟩]
def state25 : List Endpoint := [⟨359, true, (380119/1000000)⟩, ⟨349, true, (21047/50000)⟩, ⟨137, false, (558971/1000000)⟩, ⟨259, true, (373453/1000000)⟩, ⟨125, true, (114073/250000)⟩, ⟨248, true, (329867/1000000)⟩, ⟨237, true, (158253/500000)⟩, ⟨235, true, (81469/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 44, [77, 74, 31], ⟨139, true, (49827/125000)⟩⟩, ⟨.polynomial 45, [69, 25, 67], ⟨148, true, (170341/500000)⟩⟩, ⟨.polynomial 46, [28, 14, 67], ⟨569, true, (32291/100000)⟩⟩, ⟨.polynomial 63, [95, 80, 51, 17, 59], ⟨36, true, (21597/200000)⟩⟩, ⟨.polynomial 47, [37, 80, 10, 81, 6], ⟨236, true, (55887/500000)⟩⟩, ⟨.polynomial 5, [85, 79, 6, 82, 60], ⟨346, true, (77129/500000)⟩⟩, ⟨.polynomial 6, [84, 80, 6, 83, 61], ⟨356, true, (14861/100000)⟩⟩, ⟨.polynomial 64, [17, 88, 98, 14, 70], ⟨245, true, (36989/200000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (36989/200000)⟩, ⟨356, true, (14861/100000)⟩, ⟨346, true, (77129/500000)⟩, ⟨236, true, (55887/500000)⟩, ⟨36, true, (21597/200000)⟩, ⟨569, true, (32291/100000)⟩, ⟨148, true, (170341/500000)⟩, ⟨139, true, (49827/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 48, [101, 88, 16, 41, 67], ⟨13, true, (208837/1000000)⟩⟩, ⟨.polynomial 49, [0, 77, 17, 44, 66], ⟨17, true, (29789/200000)⟩⟩, ⟨.polynomial 11, [90, 77, 9, 82, 66], ⟨149, true, (130183/1000000)⟩⟩, ⟨.polynomial 66, [78, 20, 10, 100, 11, 1, 67], ⟨79, true, (144579/1000000)⟩⟩, ⟨.polynomial 15, [89, 56, 88, 97, 47, 96, 72], ⟨167, true, (37209/250000)⟩⟩, ⟨.polynomial 51, [23, 48, 96, 4, 102, 46, 69], ⟨27, true, (208667/1000000)⟩⟩, ⟨.polynomial 52, [6, 91, 46, 47, 98, 92, 71], ⟨256, true, (75221/500000)⟩⟩, ⟨.polynomial 53, [7, 50, 86, 48, 98, 95, 71], ⟨247, true, (181717/1000000)⟩⟩]
def state27 : List Endpoint := [⟨247, true, (181717/1000000)⟩, ⟨256, true, (75221/500000)⟩, ⟨27, true, (208667/1000000)⟩, ⟨167, true, (37209/250000)⟩, ⟨79, true, (144579/1000000)⟩, ⟨149, true, (130183/1000000)⟩, ⟨17, true, (29789/200000)⟩, ⟨13, true, (208837/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨247, true, (181717/1000000)⟩, ⟨256, true, (75221/500000)⟩, ⟨27, true, (208667/1000000)⟩, ⟨167, true, (37209/250000)⟩, ⟨79, true, (144579/1000000)⟩, ⟨149, true, (130183/1000000)⟩, ⟨17, true, (29789/200000)⟩, ⟨13, true, (208837/1000000)⟩, ⟨245, true, (36989/200000)⟩, ⟨356, true, (14861/100000)⟩, ⟨346, true, (77129/500000)⟩, ⟨236, true, (55887/500000)⟩, ⟨36, true, (21597/200000)⟩, ⟨569, true, (32291/100000)⟩, ⟨148, true, (170341/500000)⟩, ⟨139, true, (49827/125000)⟩, ⟨359, true, (380119/1000000)⟩, ⟨137, false, (558971/1000000)⟩, ⟨259, true, (373453/1000000)⟩, ⟨125, true, (114073/250000)⟩, ⟨248, true, (329867/1000000)⟩, ⟨237, true, (158253/500000)⟩, ⟨235, true, (81469/200000)⟩, ⟨347, true, (55943/250000)⟩, ⟨579, true, (2549/20000)⟩, ⟨26, true, (124297/1000000)⟩, ⟨157, true, (120991/1000000)⟩, ⟨127, true, (242301/1000000)⟩, ⟨567, true, (5123/50000)⟩, ⟨67, true, (30803/200000)⟩, ⟨56, true, (181691/500000)⟩, ⟨267, true, (14091/125000)⟩, ⟨179, true, (24797/200000)⟩, ⟨123, true, (355311/1000000)⟩, ⟨156, false, (38807/62500)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 27, 28, 36, 37, 38, 42, 43, 44, 45, 46, 49, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 55, [1, 15, 13, 33, 18, 57, 36], ⟨269, true, (239011/1000000)⟩⟩, ⟨.polynomial 20, [23, 49, 64, 61, 22, 53, 40], ⟨357, true, (80933/500000)⟩⟩, ⟨.polynomial 56, [49, 25, 17, 53, 18, 50, 38], ⟨479, true, (133/1250)⟩⟩, ⟨.polynomial 59, [25, 35, 22, 56, 36, 27, 39], ⟨279, true, (31549/200000)⟩⟩, ⟨.polynomial 24, [6, 73, 67], ⟨25, true, (394667/1000000)⟩⟩, ⟨.polynomial 65, [17, 34, 61], ⟨37, true, (71/200)⟩⟩, ⟨.polynomial 25, [76, 12, 54], ⟨14, true, (66989/200000)⟩⟩, ⟨.polynomial 26, [18, 71, 17], ⟨234, true, (44879/125000)⟩⟩]
def state28 : List Endpoint := [⟨234, true, (44879/125000)⟩, ⟨14, true, (66989/200000)⟩, ⟨37, true, (71/200)⟩, ⟨25, true, (394667/1000000)⟩, ⟨279, true, (31549/200000)⟩, ⟨479, true, (133/1250)⟩, ⟨357, true, (80933/500000)⟩, ⟨269, true, (239011/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [19, 39, 64], ⟨237, true, (158751/500000)⟩⟩, ⟨.polynomial 61, [32, 62, 6], ⟨349, true, (105793/250000)⟩⟩, ⟨.polynomial 28, [8, 63, 34], ⟨359, true, (95579/250000)⟩⟩, ⟨.polynomial 29, [68, 67, 14], ⟨137, true, (83709/250000)⟩⟩, ⟨.polynomial 62, [38, 40, 15], ⟨156, true, (372287/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨123, true, (44879/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [58, 76, 81, 39, 85, 22, 64], ⟨456, true, (141537/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [58, 24, 45, 27, 83, 30, 62], ⟨169, true, (219739/1000000)⟩⟩]
def state29 : List Endpoint := [⟨169, true, (219739/1000000)⟩, ⟨456, true, (141537/1000000)⟩, ⟨123, true, (44879/125000)⟩, ⟨156, true, (372287/1000000)⟩, ⟨137, true, (83709/250000)⟩, ⟨359, true, (95579/250000)⟩, ⟨349, true, (105793/250000)⟩, ⟨237, true, (158751/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 14, 85, 10, 84, 31, 63], ⟨179, true, (31359/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [59, 72, 84, 29, 10, 77, 31], ⟨146, true, (80181/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [59, 15, 22, 88, 43, 82, 17], ⟨267, true, (28521/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 29, 83, 30, 14, 91, 90], ⟨56, true, (36511/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [60, 30, 84, 31, 22, 14, 90], ⟨67, true, (787/5000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [61, 31, 85, 32, 84, 19, 72], ⟨567, true, (102771/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [60, 48, 49, 85, 86, 7, 4], ⟨467, true, (141929/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [61, 49, 50, 86, 43, 73, 37], ⟨478, true, (77807/500000)⟩⟩]
def state30 : List Endpoint := [⟨478, true, (77807/500000)⟩, ⟨467, true, (141929/1000000)⟩, ⟨567, true, (102771/1000000)⟩, ⟨67, true, (787/5000)⟩, ⟨56, true, (36511/100000)⟩, ⟨267, true, (28521/250000)⟩, ⟨146, true, (80181/200000)⟩, ⟨179, true, (31359/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [61, 72, 12, 47, 31, 17], ⟨17, true, (75121/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [62, 73, 13, 48, 11, 90], ⟨127, true, (60909/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [63, 74, 14, 49, 84, 78], ⟨157, true, (15151/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [63, 14, 84, 36, 101, 22, 100], ⟨26, true, (125017/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [64, 15, 85, 37, 100, 35], ⟨36, true, (4363/40000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [46, 32, 85, 86, 15, 20], ⟨236, true, (112559/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [47, 33, 86, 87, 89, 44, 6], ⟨468, true, (72313/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [66, 15, 85, 88, 91, 21], ⟨346, true, (154567/1000000)⟩⟩]
def state31 : List Endpoint := [⟨346, true, (154567/1000000)⟩, ⟨468, true, (72313/500000)⟩, ⟨236, true, (112559/1000000)⟩, ⟨36, true, (4363/40000)⟩, ⟨26, true, (125017/1000000)⟩, ⟨157, true, (15151/125000)⟩, ⟨127, true, (60909/250000)⟩, ⟨17, true, (75121/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨346, true, (154567/1000000)⟩, ⟨468, true, (72313/500000)⟩, ⟨236, true, (112559/1000000)⟩, ⟨36, true, (4363/40000)⟩, ⟨26, true, (125017/1000000)⟩, ⟨157, true, (15151/125000)⟩, ⟨127, true, (60909/250000)⟩, ⟨17, true, (75121/500000)⟩, ⟨478, true, (77807/500000)⟩, ⟨467, true, (141929/1000000)⟩, ⟨567, true, (102771/1000000)⟩, ⟨67, true, (787/5000)⟩, ⟨56, true, (36511/100000)⟩, ⟨267, true, (28521/250000)⟩, ⟨179, true, (31359/250000)⟩, ⟨169, true, (219739/1000000)⟩, ⟨456, true, (141537/1000000)⟩, ⟨123, true, (44879/125000)⟩, ⟨137, true, (83709/250000)⟩, ⟨359, true, (95579/250000)⟩, ⟨25, true, (394667/1000000)⟩, ⟨279, true, (31549/200000)⟩, ⟨479, true, (133/1250)⟩, ⟨357, true, (80933/500000)⟩, ⟨247, true, (181717/1000000)⟩, ⟨256, true, (75221/500000)⟩, ⟨167, true, (37209/250000)⟩, ⟨149, true, (130183/1000000)⟩, ⟨13, true, (208837/1000000)⟩, ⟨569, true, (32291/100000)⟩, ⟨156, false, (38807/62500)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 27, 28, 29, 30, 32, 33, 35, 37, 39, 45, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [31, 15, 50, 53, 54, 19], ⟨356, true, (74457/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [32, 16, 51, 54, 34, 28], ⟨146, false, (153851/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 28, 11, 46, 47, 45, 31], ⟨579, true, (1996/15625)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [33, 29, 13, 8, 60, 59, 3], ⟨347, true, (224153/1000000)⟩⟩, ⟨.polynomial 33, [7, 15, 56], ⟨37, true, (14379/40000)⟩⟩, ⟨.polynomial 34, [71, 12, 49], ⟨14, true, (168121/500000)⟩⟩, ⟨.polynomial 36, [8, 31, 5], ⟨235, true, (82383/200000)⟩⟩, ⟨.polynomial 37, [9, 20, 59], ⟨237, true, (319643/1000000)⟩⟩]
def state32 : List Endpoint := [⟨237, true, (319643/1000000)⟩, ⟨235, true, (82383/200000)⟩, ⟨14, true, (168121/500000)⟩, ⟨37, true, (14379/40000)⟩, ⟨347, true, (224153/1000000)⟩, ⟨579, true, (1996/15625)⟩, ⟨146, false, (153851/250000)⟩, ⟨356, true, (74457/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [68, 66, 9], ⟨248, true, (165313/500000)⟩⟩, ⟨.polynomial 39, [68, 15, 14], ⟨125, true, (114461/250000)⟩⟩, ⟨.polynomial 40, [69, 31, 7], ⟨259, true, (378489/1000000)⟩⟩, ⟨.polynomial 0, [44, 7, 55], ⟨137, false, (55859/100000)⟩⟩, ⟨.polynomial 41, [8, 61, 34], ⟨349, true, (423553/1000000)⟩⟩, ⟨.polynomial 42, [36, 62, 10], ⟨359, true, (38261/100000)⟩⟩, ⟨.polynomial 44, [67, 64, 29], ⟨139, true, (405739/1000000)⟩⟩, ⟨.polynomial 45, [59, 23, 57], ⟨148, true, (170807/500000)⟩⟩]
def state33 : List Endpoint := [⟨148, true, (170807/500000)⟩, ⟨139, true, (405739/1000000)⟩, ⟨359, true, (38261/100000)⟩, ⟨349, true, (423553/1000000)⟩, ⟨137, false, (55859/100000)⟩, ⟨259, true, (378489/1000000)⟩, ⟨125, true, (114461/250000)⟩, ⟨248, true, (165313/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 46, [26, 13, 57], ⟨569, true, (64703/200000)⟩⟩, ⟨.polynomial 63, [85, 70, 45, 16, 49], ⟨36, true, (27287/250000)⟩⟩, ⟨.polynomial 47, [35, 70, 10, 71, 6], ⟨236, true, (112993/1000000)⟩⟩, ⟨.polynomial 5, [75, 69, 6, 72, 50], ⟨346, true, (154619/1000000)⟩⟩, ⟨.polynomial 6, [74, 70, 6, 73, 51], ⟨356, true, (29791/200000)⟩⟩, ⟨.polynomial 64, [41, 78, 88, 14, 60], ⟨245, true, (93447/500000)⟩⟩, ⟨.polynomial 48, [91, 78, 16, 39, 57], ⟨13, true, (4231/20000)⟩⟩, ⟨.polynomial 49, [0, 67, 17, 41, 56], ⟨17, true, (75513/500000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (75513/500000)⟩, ⟨13, true, (4231/20000)⟩, ⟨245, true, (93447/500000)⟩, ⟨356, true, (29791/200000)⟩, ⟨346, true, (154619/1000000)⟩, ⟨236, true, (112993/1000000)⟩, ⟨36, true, (27287/250000)⟩, ⟨569, true, (64703/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 11, [80, 67, 9, 72, 56], ⟨149, true, (131193/1000000)⟩⟩, ⟨.polynomial 66, [68, 20, 10, 90, 11, 1, 57], ⟨79, true, (3679/25000)⟩⟩, ⟨.polynomial 15, [79, 50, 78, 87, 44, 86, 62], ⟨167, true, (29913/200000)⟩⟩, ⟨.polynomial 51, [47, 45, 86, 4, 92, 44, 59], ⟨27, true, (21137/100000)⟩⟩, ⟨.polynomial 52, [6, 81, 44, 45, 88, 82, 61], ⟨256, true, (151573/1000000)⟩⟩, ⟨.polynomial 53, [7, 47, 76, 46, 88, 85, 61], ⟨247, true, (9159/50000)⟩⟩, ⟨.polynomial 55, [1, 15, 13, 47, 19, 83, 62], ⟨269, true, (7591/31250)⟩⟩, ⟨.polynomial 20, [24, 75, 90, 87, 23, 79, 66], ⟨357, true, (40699/250000)⟩⟩]
def state35 : List Endpoint := [⟨357, true, (40699/250000)⟩, ⟨269, true, (7591/31250)⟩, ⟨247, true, (9159/50000)⟩, ⟨256, true, (151573/1000000)⟩, ⟨27, true, (21137/100000)⟩, ⟨167, true, (29913/200000)⟩, ⟨79, true, (3679/25000)⟩, ⟨149, true, (131193/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 56, [75, 28, 17, 79, 18, 76, 64], ⟨479, true, (107461/1000000)⟩⟩, ⟨.polynomial 59, [26, 47, 23, 82, 50, 30, 65], ⟨279, true, (159901/1000000)⟩⟩, ⟨.polynomial 24, [6, 99, 93], ⟨25, true, (39737/100000)⟩⟩, ⟨.polynomial 65, [17, 46, 87], ⟨37, true, (89887/250000)⟩⟩, ⟨.polynomial 25, [102, 12, 80], ⟨14, true, (168513/500000)⟩⟩, ⟨.polynomial 26, [18, 97, 17], ⟨234, true, (90153/250000)⟩⟩, ⟨.polynomial 60, [19, 51, 90], ⟨237, true, (320077/1000000)⟩⟩, ⟨.polynomial 61, [35, 88, 6], ⟨349, true, (212307/500000)⟩⟩]
def state36 : List Endpoint := [⟨349, true, (212307/500000)⟩, ⟨237, true, (320077/1000000)⟩, ⟨234, true, (90153/250000)⟩, ⟨14, true, (168513/500000)⟩, ⟨37, true, (89887/250000)⟩, ⟨25, true, (39737/100000)⟩, ⟨279, true, (159901/1000000)⟩, ⟨479, true, (107461/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨349, true, (212307/500000)⟩, ⟨237, true, (320077/1000000)⟩, ⟨234, true, (90153/250000)⟩, ⟨14, true, (168513/500000)⟩, ⟨37, true, (89887/250000)⟩, ⟨25, true, (39737/100000)⟩, ⟨279, true, (159901/1000000)⟩, ⟨479, true, (107461/1000000)⟩, ⟨357, true, (40699/250000)⟩, ⟨269, true, (7591/31250)⟩, ⟨247, true, (9159/50000)⟩, ⟨256, true, (151573/1000000)⟩, ⟨27, true, (21137/100000)⟩, ⟨167, true, (29913/200000)⟩, ⟨79, true, (3679/25000)⟩, ⟨149, true, (131193/1000000)⟩, ⟨13, true, (4231/20000)⟩, ⟨245, true, (93447/500000)⟩, ⟨356, true, (29791/200000)⟩, ⟨346, true, (154619/1000000)⟩, ⟨236, true, (112993/1000000)⟩, ⟨36, true, (27287/250000)⟩, ⟨569, true, (64703/200000)⟩, ⟨148, true, (170807/500000)⟩, ⟨139, true, (405739/1000000)⟩, ⟨137, false, (55859/100000)⟩, ⟨248, true, (165313/500000)⟩, ⟨347, true, (224153/1000000)⟩, ⟨579, true, (1996/15625)⟩, ⟨26, true, (125017/1000000)⟩, ⟨157, true, (15151/125000)⟩, ⟨127, true, (60909/250000)⟩, ⟨567, true, (102771/1000000)⟩, ⟨56, true, (36511/100000)⟩, ⟨156, false, (38807/62500)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 31, 36, 37, 44, 45, 46, 50, 52, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 28, [8, 53, 28], ⟨359, true, (19177/50000)⟩⟩, ⟨.polynomial 29, [58, 57, 14], ⟨137, true, (67113/200000)⟩⟩, ⟨.polynomial 62, [32, 34, 15], ⟨156, true, (46693/125000)⟩⟩, ⟨.polynomial 31, [5], ⟨123, true, (90153/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [48, 66, 71, 33, 75, 21, 54], ⟨456, true, (70939/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [48, 23, 38, 26, 73, 29, 52], ⟨169, true, (22331/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [49, 14, 75, 10, 74, 30, 53], ⟨179, true, (7887/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [49, 62, 74, 28, 10, 67, 30], ⟨146, true, (20119/50000)⟩⟩]
def state37 : List Endpoint := [⟨146, true, (20119/50000)⟩, ⟨179, true, (7887/62500)⟩, ⟨169, true, (22331/100000)⟩, ⟨456, true, (70939/500000)⟩, ⟨123, true, (90153/250000)⟩, ⟨156, true, (46693/125000)⟩, ⟨137, true, (67113/200000)⟩, ⟨359, true, (19177/50000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [49, 15, 22, 78, 37, 72, 17], ⟨267, true, (4587/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [49, 28, 73, 29, 14, 81, 80], ⟨56, true, (365811/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [50, 29, 74, 30, 22, 14, 80], ⟨67, true, (158747/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [51, 30, 75, 31, 74, 19, 62], ⟨567, true, (102903/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [50, 42, 43, 75, 76, 7, 4], ⟨467, true, (5691/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [51, 43, 44, 76, 39, 63, 36], ⟨478, true, (38973/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [51, 62, 12, 41, 30, 17], ⟨17, true, (75803/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [52, 63, 13, 42, 11, 80], ⟨127, true, (244251/1000000)⟩⟩]
def state38 : List Endpoint := [⟨127, true, (244251/1000000)⟩, ⟨17, true, (75803/500000)⟩, ⟨478, true, (38973/250000)⟩, ⟨467, true, (5691/40000)⟩, ⟨567, true, (102903/1000000)⟩, ⟨67, true, (158747/1000000)⟩, ⟨56, true, (365811/1000000)⟩, ⟨267, true, (4587/40000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [53, 64, 14, 43, 74, 68], ⟨157, true, (3791/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [53, 14, 74, 35, 91, 22, 90], ⟨26, true, (15663/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [54, 15, 75, 36, 90, 34], ⟨36, true, (109619/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [44, 32, 75, 76, 15, 20], ⟨236, true, (7083/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [45, 33, 76, 77, 79, 43, 6], ⟨468, true, (72431/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [56, 15, 75, 78, 81, 21], ⟨346, true, (77383/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [57, 16, 76, 79, 80, 21], ⟨356, true, (149083/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [58, 17, 77, 80, 60, 38], ⟨146, false, (19227/31250)⟩⟩]
def state39 : List Endpoint := [⟨146, false, (19227/31250)⟩, ⟨356, true, (149083/1000000)⟩, ⟨346, true, (77383/500000)⟩, ⟨468, true, (72431/500000)⟩, ⟨236, true, (7083/62500)⟩, ⟨36, true, (109619/1000000)⟩, ⟨26, true, (15663/125000)⟩, ⟨157, true, (3791/31250)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 37, 11, 72, 73, 71, 46], ⟨579, true, (127843/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [59, 38, 13, 8, 86, 85, 3], ⟨347, true, (224319/1000000)⟩⟩, ⟨.polynomial 33, [7, 15, 82], ⟨37, true, (180683/500000)⟩⟩, ⟨.polynomial 34, [97, 12, 75], ⟨14, true, (168803/500000)⟩⟩, ⟨.polynomial 36, [8, 39, 5], ⟨235, true, (12937/31250)⟩⟩, ⟨.polynomial 37, [9, 20, 85], ⟨237, true, (321003/1000000)⟩⟩, ⟨.polynomial 38, [94, 92, 9], ⟨248, true, (165431/500000)⟩⟩, ⟨.polynomial 39, [94, 15, 14], ⟨125, true, (458563/1000000)⟩⟩]
def state40 : List Endpoint := [⟨125, true, (458563/1000000)⟩, ⟨248, true, (165431/500000)⟩, ⟨237, true, (321003/1000000)⟩, ⟨235, true, (12937/31250)⟩, ⟨14, true, (168803/500000)⟩, ⟨37, true, (180683/500000)⟩, ⟨347, true, (224319/1000000)⟩, ⟨579, true, (127843/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨125, true, (458563/1000000)⟩, ⟨248, true, (165431/500000)⟩, ⟨237, true, (321003/1000000)⟩, ⟨235, true, (12937/31250)⟩, ⟨14, true, (168803/500000)⟩, ⟨37, true, (180683/500000)⟩, ⟨347, true, (224319/1000000)⟩, ⟨579, true, (127843/1000000)⟩, ⟨356, true, (149083/1000000)⟩, ⟨26, true, (15663/125000)⟩, ⟨157, true, (3791/31250)⟩, ⟨127, true, (244251/1000000)⟩, ⟨478, true, (38973/250000)⟩, ⟨567, true, (102903/1000000)⟩, ⟨67, true, (158747/1000000)⟩, ⟨56, true, (365811/1000000)⟩, ⟨267, true, (4587/40000)⟩, ⟨179, true, (7887/62500)⟩, ⟨169, true, (22331/100000)⟩, ⟨456, true, (70939/500000)⟩, ⟨123, true, (90153/250000)⟩, ⟨137, true, (67113/200000)⟩, ⟨25, true, (39737/100000)⟩, ⟨279, true, (159901/1000000)⟩, ⟨479, true, (107461/1000000)⟩, ⟨357, true, (40699/250000)⟩, ⟨247, true, (9159/50000)⟩, ⟨13, true, (4231/20000)⟩, ⟨156, false, (38807/62500)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 15, 16, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 37, 38, 39, 40, 42, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 40, [57, 23, 7], ⟨259, true, (47593/125000)⟩⟩, ⟨.polynomial 0, [32, 7, 43], ⟨137, false, (69803/125000)⟩⟩, ⟨.polynomial 41, [8, 49, 26], ⟨349, true, (21239/50000)⟩⟩, ⟨.polynomial 42, [28, 50, 10], ⟨359, true, (383639/1000000)⟩⟩, ⟨.polynomial 44, [55, 52, 22], ⟨139, true, (40931/100000)⟩⟩, ⟨.polynomial 45, [47, 17, 45], ⟨148, true, (85473/250000)⟩⟩, ⟨.polynomial 46, [19, 13, 45], ⟨569, true, (161873/500000)⟩⟩, ⟨.polynomial 63, [73, 58, 34, 15, 37], ⟨36, true, (2193/20000)⟩⟩]
def state41 : List Endpoint := [⟨36, true, (2193/20000)⟩, ⟨569, true, (161873/500000)⟩, ⟨148, true, (85473/250000)⟩, ⟨139, true, (40931/100000)⟩, ⟨359, true, (383639/1000000)⟩, ⟨349, true, (21239/50000)⟩, ⟨137, false, (69803/125000)⟩, ⟨259, true, (47593/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 47, [28, 58, 10, 59, 6], ⟨236, true, (28379/250000)⟩⟩, ⟨.polynomial 5, [63, 57, 6, 60, 38], ⟨346, true, (154789/1000000)⟩⟩, ⟨.polynomial 6, [62, 58, 6, 61, 39], ⟨356, true, (149097/1000000)⟩⟩, ⟨.polynomial 64, [33, 66, 76, 14, 48], ⟨245, true, (37587/200000)⟩⟩, ⟨.polynomial 48, [79, 66, 16, 32, 45], ⟨13, true, (106359/500000)⟩⟩, ⟨.polynomial 49, [0, 55, 17, 34, 44], ⟨17, true, (9497/62500)⟩⟩, ⟨.polynomial 11, [68, 55, 9, 60, 44], ⟨149, true, (1317/10000)⟩⟩, ⟨.polynomial 66, [56, 20, 10, 78, 11, 1, 45], ⟨79, true, (148323/1000000)⟩⟩]
def state42 : List Endpoint := [⟨79, true, (148323/1000000)⟩, ⟨149, true, (1317/10000)⟩, ⟨17, true, (9497/62500)⟩, ⟨13, true, (106359/500000)⟩, ⟨245, true, (37587/200000)⟩, ⟨356, true, (149097/1000000)⟩, ⟨346, true, (154789/1000000)⟩, ⟨236, true, (28379/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 15, [67, 42, 66, 75, 37, 74, 50], ⟨167, true, (37469/250000)⟩⟩, ⟨.polynomial 51, [39, 38, 74, 4, 80, 37, 47], ⟨27, true, (8521/40000)⟩⟩, ⟨.polynomial 52, [6, 69, 37, 38, 76, 70, 49], ⟨256, true, (152079/1000000)⟩⟩, ⟨.polynomial 53, [7, 40, 64, 39, 76, 73, 49], ⟨247, true, (183901/1000000)⟩⟩, ⟨.polynomial 55, [1, 15, 13, 40, 19, 71, 50], ⟨269, true, (244683/1000000)⟩⟩, ⟨.polynomial 20, [24, 63, 78, 75, 23, 67, 54], ⟨357, true, (163209/1000000)⟩⟩, ⟨.polynomial 56, [63, 28, 17, 67, 18, 64, 52], ⟨479, true, (107967/1000000)⟩⟩, ⟨.polynomial 59, [26, 40, 23, 70, 43, 30, 53], ⟨279, true, (160901/1000000)⟩⟩]
def state43 : List Endpoint := [⟨279, true, (160901/1000000)⟩, ⟨479, true, (107967/1000000)⟩, ⟨357, true, (163209/1000000)⟩, ⟨269, true, (244683/1000000)⟩, ⟨247, true, (183901/1000000)⟩, ⟨256, true, (152079/1000000)⟩, ⟨27, true, (8521/40000)⟩, ⟨167, true, (37469/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 24, [6, 87, 81], ⟨25, true, (15961/40000)⟩⟩, ⟨.polynomial 65, [17, 39, 75], ⟨37, true, (361397/1000000)⟩⟩, ⟨.polynomial 25, [90, 12, 68], ⟨14, true, (10561/31250)⟩⟩, ⟨.polynomial 26, [18, 85, 17], ⟨234, true, (72261/200000)⟩⟩, ⟨.polynomial 60, [19, 44, 78], ⟨237, true, (321191/1000000)⟩⟩, ⟨.polynomial 61, [35, 76, 6], ⟨349, true, (212643/500000)⟩⟩, ⟨.polynomial 28, [8, 77, 37], ⟨359, true, (96013/250000)⟩⟩, ⟨.polynomial 29, [82, 81, 14], ⟨137, true, (83969/250000)⟩⟩]
def state44 : List Endpoint := [⟨137, true, (83969/250000)⟩, ⟨359, true, (96013/250000)⟩, ⟨349, true, (212643/500000)⟩, ⟨237, true, (321191/1000000)⟩, ⟨234, true, (72261/200000)⟩, ⟨14, true, (10561/31250)⟩, ⟨37, true, (361397/1000000)⟩, ⟨25, true, (15961/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 62, [42, 45, 15], ⟨156, true, (374091/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨123, true, (72261/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [72, 90, 95, 43, 99, 22, 78], ⟨456, true, (142059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [72, 24, 50, 27, 97, 30, 76], ⟨169, true, (225051/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [73, 14, 99, 10, 98, 31, 77], ⟨179, true, (126571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [73, 86, 98, 29, 10, 91, 31], ⟨146, true, (201503/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [73, 15, 22, 102, 47, 96, 17], ⟨267, true, (114939/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [73, 29, 97, 30, 14, 105, 104], ⟨56, true, (366233/1000000)⟩⟩]
def state45 : List Endpoint := [⟨56, true, (366233/1000000)⟩, ⟨267, true, (114939/1000000)⟩, ⟨146, true, (201503/500000)⟩, ⟨179, true, (126571/1000000)⟩, ⟨169, true, (225051/1000000)⟩, ⟨456, true, (142059/1000000)⟩, ⟨123, true, (72261/200000)⟩, ⟨156, true, (374091/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨56, true, (366233/1000000)⟩, ⟨267, true, (114939/1000000)⟩, ⟨146, true, (201503/500000)⟩, ⟨179, true, (126571/1000000)⟩, ⟨169, true, (225051/1000000)⟩, ⟨456, true, (142059/1000000)⟩, ⟨123, true, (72261/200000)⟩, ⟨156, true, (374091/1000000)⟩, ⟨137, true, (83969/250000)⟩, ⟨359, true, (96013/250000)⟩, ⟨349, true, (212643/500000)⟩, ⟨237, true, (321191/1000000)⟩, ⟨14, true, (10561/31250)⟩, ⟨37, true, (361397/1000000)⟩, ⟨25, true, (15961/40000)⟩, ⟨279, true, (160901/1000000)⟩, ⟨479, true, (107967/1000000)⟩, ⟨357, true, (163209/1000000)⟩, ⟨247, true, (183901/1000000)⟩, ⟨256, true, (152079/1000000)⟩, ⟨27, true, (8521/40000)⟩, ⟨167, true, (37469/250000)⟩, ⟨149, true, (1317/10000)⟩, ⟨13, true, (106359/500000)⟩, ⟨356, true, (149097/1000000)⟩, ⟨346, true, (154789/1000000)⟩, ⟨236, true, (28379/250000)⟩, ⟨569, true, (161873/500000)⟩, ⟨148, true, (85473/250000)⟩, ⟨137, false, (69803/125000)⟩, ⟨248, true, (165431/500000)⟩, ⟨347, true, (224319/1000000)⟩, ⟨157, true, (3791/31250)⟩, ⟨127, true, (244251/1000000)⟩, ⟨156, false, (38807/62500)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 27, 29, 30, 31, 33, 34, 38, 41, 46, 50, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [40, 25, 64, 26, 20, 13, 70], ⟨67, true, (159431/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [41, 26, 65, 27, 64, 18, 52], ⟨567, true, (51481/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [40, 34, 35, 65, 66, 7, 4], ⟨467, true, (28487/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [41, 35, 36, 66, 33, 53, 31], ⟨478, true, (38997/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [41, 52, 12, 35, 27, 16], ⟨17, true, (30441/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [42, 53, 13, 36, 11, 70], ⟨127, true, (61129/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [43, 54, 14, 37, 64, 58], ⟨157, true, (30339/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [43, 14, 64, 31, 81, 21, 80], ⟨26, true, (125479/1000000)⟩⟩]
def state46 : List Endpoint := [⟨26, true, (125479/1000000)⟩, ⟨157, true, (30339/250000)⟩, ⟨127, true, (61129/250000)⟩, ⟨17, true, (30441/200000)⟩, ⟨478, true, (38997/250000)⟩, ⟨467, true, (28487/200000)⟩, ⟨567, true, (51481/500000)⟩, ⟨67, true, (159431/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [44, 15, 65, 32, 80, 31], ⟨36, true, (27463/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [38, 30, 65, 66, 15, 20], ⟨236, true, (56831/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [39, 31, 66, 67, 69, 38, 6], ⟨468, true, (7247/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [46, 15, 65, 68, 71, 21], ⟨346, true, (154859/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [47, 16, 66, 69, 70, 21], ⟨356, true, (74577/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [48, 17, 67, 70, 50, 35], ⟨146, false, (307597/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 35, 11, 62, 63, 61, 41], ⟨579, true, (63941/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [49, 36, 13, 8, 76, 75, 3], ⟨347, true, (224393/1000000)⟩⟩]
def state47 : List Endpoint := [⟨347, true, (224393/1000000)⟩, ⟨579, true, (63941/500000)⟩, ⟨146, false, (307597/500000)⟩, ⟨356, true, (74577/500000)⟩, ⟨346, true, (154859/1000000)⟩, ⟨468, true, (7247/50000)⟩, ⟨236, true, (56831/500000)⟩, ⟨36, true, (27463/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 33, [7, 15, 72], ⟨37, true, (362283/1000000)⟩⟩, ⟨.polynomial 34, [87, 12, 65], ⟨14, true, (67641/200000)⟩⟩, ⟨.polynomial 36, [8, 37, 5], ⟨235, true, (82979/200000)⟩⟩, ⟨.polynomial 37, [9, 20, 75], ⟨237, true, (321601/1000000)⟩⟩, ⟨.polynomial 38, [84, 82, 9], ⟨248, true, (16547/50000)⟩⟩, ⟨.polynomial 39, [84, 15, 14], ⟨125, true, (57359/125000)⟩⟩, ⟨.polynomial 40, [85, 37, 7], ⟨259, true, (381783/1000000)⟩⟩, ⟨.polynomial 0, [60, 7, 71], ⟨137, false, (11167/20000)⟩⟩]
def state48 : List Endpoint := [⟨137, false, (11167/20000)⟩, ⟨259, true, (381783/1000000)⟩, ⟨125, true, (57359/125000)⟩, ⟨248, true, (16547/50000)⟩, ⟨237, true, (321601/1000000)⟩, ⟨235, true, (82979/200000)⟩, ⟨14, true, (67641/200000)⟩, ⟨37, true, (362283/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 41, [8, 77, 40], ⟨349, true, (5317/12500)⟩⟩, ⟨.polynomial 42, [42, 78, 10], ⟨359, true, (384091/1000000)⟩⟩, ⟨.polynomial 44, [83, 80, 30], ⟨139, true, (411051/1000000)⟩⟩, ⟨.polynomial 45, [75, 23, 73], ⟨148, true, (85497/250000)⟩⟩, ⟨.polynomial 46, [26, 13, 73], ⟨569, true, (80961/250000)⟩⟩, ⟨.polynomial 63, [101, 86, 52, 16, 65], ⟨36, true, (54933/500000)⟩⟩, ⟨.polynomial 47, [36, 86, 10, 87, 6], ⟨236, true, (56873/500000)⟩⟩, ⟨.polynomial 5, [91, 85, 6, 88, 66], ⟨346, true, (154869/1000000)⟩⟩]
def state49 : List Endpoint := [⟨346, true, (154869/1000000)⟩, ⟨236, true, (56873/500000)⟩, ⟨36, true, (54933/500000)⟩, ⟨569, true, (80961/250000)⟩, ⟨148, true, (85497/250000)⟩, ⟨139, true, (411051/1000000)⟩, ⟨359, true, (384091/1000000)⟩, ⟨349, true, (5317/12500)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨346, true, (154869/1000000)⟩, ⟨236, true, (56873/500000)⟩, ⟨36, true, (54933/500000)⟩, ⟨569, true, (80961/250000)⟩, ⟨148, true, (85497/250000)⟩, ⟨139, true, (411051/1000000)⟩, ⟨359, true, (384091/1000000)⟩, ⟨137, false, (11167/20000)⟩, ⟨259, true, (381783/1000000)⟩, ⟨125, true, (57359/125000)⟩, ⟨248, true, (16547/50000)⟩, ⟨237, true, (321601/1000000)⟩, ⟨235, true, (82979/200000)⟩, ⟨14, true, (67641/200000)⟩, ⟨37, true, (362283/1000000)⟩, ⟨347, true, (224393/1000000)⟩, ⟨579, true, (63941/500000)⟩, ⟨26, true, (125479/1000000)⟩, ⟨157, true, (30339/250000)⟩, ⟨127, true, (61129/250000)⟩, ⟨567, true, (51481/500000)⟩, ⟨67, true, (159431/1000000)⟩, ⟨56, true, (366233/1000000)⟩, ⟨267, true, (114939/1000000)⟩, ⟨179, true, (126571/1000000)⟩, ⟨456, true, (142059/1000000)⟩, ⟨123, true, (72261/200000)⟩, ⟨137, true, (83969/250000)⟩, ⟨25, true, (15961/40000)⟩, ⟨247, true, (183901/1000000)⟩, ⟨156, false, (38807/62500)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 26, 30, 31, 32, 33, 35, 37, 38, 40, 46, 50, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 6, [54, 50, 6, 53, 31], ⟨356, true, (3729/25000)⟩⟩, ⟨.polynomial 64, [29, 58, 68, 13, 40], ⟨245, true, (188459/1000000)⟩⟩, ⟨.polynomial 48, [71, 58, 15, 28, 37], ⟨13, true, (13327/62500)⟩⟩, ⟨.polynomial 49, [0, 47, 16, 30, 36], ⟨17, true, (38089/250000)⟩⟩, ⟨.polynomial 11, [60, 47, 9, 52, 36], ⟨149, true, (65973/500000)⟩⟩, ⟨.polynomial 66, [48, 19, 10, 70, 11, 1, 37], ⟨79, true, (7443/50000)⟩⟩, ⟨.polynomial 15, [59, 35, 58, 67, 33, 66, 42], ⟨167, true, (150023/1000000)⟩⟩, ⟨.polynomial 51, [35, 34, 66, 4, 72, 33, 39], ⟨27, true, (213929/1000000)⟩⟩]
def state50 : List Endpoint := [⟨27, true, (213929/1000000)⟩, ⟨167, true, (150023/1000000)⟩, ⟨79, true, (7443/50000)⟩, ⟨149, true, (65973/500000)⟩, ⟨17, true, (38089/250000)⟩, ⟨13, true, (13327/62500)⟩, ⟨245, true, (188459/1000000)⟩, ⟨356, true, (3729/25000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 52, [6, 61, 33, 34, 68, 62, 41], ⟨256, true, (76161/500000)⟩⟩, ⟨.polynomial 53, [7, 36, 56, 35, 68, 65, 41], ⟨247, true, (184243/1000000)⟩⟩, ⟨.polynomial 55, [1, 15, 13, 36, 18, 63, 42], ⟨269, true, (122753/500000)⟩⟩, ⟨.polynomial 20, [23, 55, 70, 67, 22, 59, 46], ⟨357, true, (16339/100000)⟩⟩, ⟨.polynomial 56, [55, 27, 17, 59, 18, 56, 44], ⟨479, true, (108207/1000000)⟩⟩, ⟨.polynomial 59, [25, 37, 22, 62, 39, 29, 45], ⟨279, true, (80681/500000)⟩⟩, ⟨.polynomial 24, [6, 79, 73], ⟨25, true, (399929/1000000)⟩⟩, ⟨.polynomial 65, [17, 36, 67], ⟨37, true, (362297/1000000)⟩⟩]
def state51 : List Endpoint := [⟨37, true, (362297/1000000)⟩, ⟨25, true, (399929/1000000)⟩, ⟨279, true, (80681/500000)⟩, ⟨479, true, (108207/1000000)⟩, ⟨357, true, (16339/100000)⟩, ⟨269, true, (122753/500000)⟩, ⟨247, true, (184243/1000000)⟩, ⟨256, true, (76161/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 25, [82, 12, 60], ⟨14, true, (84589/250000)⟩⟩, ⟨.polynomial 26, [18, 77, 17], ⟨234, true, (72323/200000)⟩⟩, ⟨.polynomial 60, [19, 41, 70], ⟨237, true, (64337/200000)⟩⟩, ⟨.polynomial 61, [34, 68, 6], ⟨349, true, (266/625)⟩⟩, ⟨.polynomial 28, [8, 69, 36], ⟨359, true, (24017/62500)⟩⟩, ⟨.polynomial 29, [74, 73, 14], ⟨137, true, (336023/1000000)⟩⟩, ⟨.polynomial 62, [40, 42, 15], ⟨156, true, (374341/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨123, true, (72323/200000)⟩⟩]
def state52 : List Endpoint := [⟨123, true, (72323/200000)⟩, ⟨156, true, (374341/1000000)⟩, ⟨137, true, (336023/1000000)⟩, ⟨359, true, (24017/62500)⟩, ⟨349, true, (266/625)⟩, ⟨237, true, (64337/200000)⟩, ⟨234, true, (72323/200000)⟩, ⟨14, true, (84589/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [64, 82, 87, 41, 91, 22, 70], ⟨456, true, (142151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 24, 47, 27, 89, 30, 68], ⟨169, true, (225931/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 14, 91, 10, 90, 31, 69], ⟨179, true, (31689/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 78, 90, 29, 10, 83, 31], ⟨146, true, (403273/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [65, 15, 22, 94, 45, 88, 17], ⟨267, true, (28767/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [65, 29, 89, 30, 14, 97, 96], ⟨56, true, (366461/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [66, 30, 90, 31, 22, 14, 96], ⟨67, true, (79893/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [67, 31, 91, 32, 90, 19, 78], ⟨567, true, (25747/250000)⟩⟩]
def state53 : List Endpoint := [⟨567, true, (25747/250000)⟩, ⟨67, true, (79893/500000)⟩, ⟨56, true, (366461/1000000)⟩, ⟨267, true, (28767/250000)⟩, ⟨146, true, (403273/1000000)⟩, ⟨179, true, (31689/250000)⟩, ⟨169, true, (225931/1000000)⟩, ⟨456, true, (142151/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [66, 50, 51, 91, 92, 7, 4], ⟨467, true, (35627/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [67, 51, 52, 92, 43, 79, 37], ⟨478, true, (156023/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [67, 78, 12, 49, 31, 17], ⟨17, true, (152471/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [68, 79, 13, 50, 11, 96], ⟨127, true, (244639/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [69, 80, 14, 51, 90, 84], ⟨157, true, (121377/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [69, 14, 90, 36, 107, 22, 106], ⟨26, true, (5023/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [70, 15, 91, 37, 106, 35], ⟨36, true, (21991/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [46, 32, 91, 92, 15, 20], ⟨236, true, (113811/1000000)⟩⟩]
def state54 : List Endpoint := [⟨236, true, (113811/1000000)⟩, ⟨36, true, (21991/200000)⟩, ⟨26, true, (5023/40000)⟩, ⟨157, true, (121377/1000000)⟩, ⟨127, true, (244639/1000000)⟩, ⟨17, true, (152471/1000000)⟩, ⟨478, true, (156023/1000000)⟩, ⟨467, true, (35627/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨236, true, (113811/1000000)⟩, ⟨36, true, (21991/200000)⟩, ⟨26, true, (5023/40000)⟩, ⟨157, true, (121377/1000000)⟩, ⟨127, true, (244639/1000000)⟩, ⟨17, true, (152471/1000000)⟩, ⟨478, true, (156023/1000000)⟩, ⟨467, true, (35627/250000)⟩, ⟨567, true, (25747/250000)⟩, ⟨67, true, (79893/500000)⟩, ⟨56, true, (366461/1000000)⟩, ⟨267, true, (28767/250000)⟩, ⟨179, true, (31689/250000)⟩, ⟨169, true, (225931/1000000)⟩, ⟨456, true, (142151/1000000)⟩, ⟨123, true, (72323/200000)⟩, ⟨137, true, (336023/1000000)⟩, ⟨359, true, (24017/62500)⟩, ⟨349, true, (266/625)⟩, ⟨25, true, (399929/1000000)⟩, ⟨279, true, (80681/500000)⟩, ⟨479, true, (108207/1000000)⟩, ⟨357, true, (16339/100000)⟩, ⟨247, true, (184243/1000000)⟩, ⟨256, true, (76161/500000)⟩, ⟨167, true, (150023/1000000)⟩, ⟨149, true, (65973/500000)⟩, ⟨13, true, (13327/62500)⟩, ⟨569, true, (80961/250000)⟩, ⟨148, true, (85497/250000)⟩, ⟨137, false, (11167/20000)⟩, ⟨156, false, (38807/62500)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 25, 26, 27, 28, 30, 31, 33, 35, 37, 43, 44, 47, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [30, 25, 53, 54, 56, 29, 6], ⟨468, true, (144969/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [33, 14, 52, 55, 58, 19], ⟨346, true, (154903/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [34, 15, 53, 56, 57, 19], ⟨356, true, (29837/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [35, 16, 54, 57, 37, 29], ⟨146, false, (15379/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 29, 11, 49, 50, 48, 32], ⟨579, true, (127899/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [36, 30, 13, 8, 63, 62, 3], ⟨347, true, (224427/1000000)⟩⟩, ⟨.polynomial 33, [7, 15, 59], ⟨37, true, (362741/1000000)⟩⟩, ⟨.polynomial 34, [74, 12, 52], ⟨14, true, (338471/1000000)⟩⟩]
def state55 : List Endpoint := [⟨14, true, (338471/1000000)⟩, ⟨37, true, (362741/1000000)⟩, ⟨347, true, (224427/1000000)⟩, ⟨579, true, (127899/1000000)⟩, ⟨146, false, (15379/25000)⟩, ⟨356, true, (29837/200000)⟩, ⟨346, true, (154903/1000000)⟩, ⟨468, true, (144969/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 36, [8, 32, 5], ⟨235, true, (207659/500000)⟩⟩, ⟨.polynomial 37, [9, 20, 62], ⟨237, true, (321879/1000000)⟩⟩, ⟨.polynomial 38, [71, 69, 9], ⟨248, true, (330969/1000000)⟩⟩, ⟨.polynomial 39, [71, 15, 14], ⟨125, true, (57377/125000)⟩⟩, ⟨.polynomial 40, [72, 32, 7], ⟨259, true, (382261/1000000)⟩⟩, ⟨.polynomial 0, [47, 7, 58], ⟨137, false, (139579/250000)⟩⟩, ⟨.polynomial 41, [8, 64, 35], ⟨349, true, (212817/500000)⟩⟩, ⟨.polynomial 42, [37, 65, 10], ⟨359, true, (384289/1000000)⟩⟩]
def state56 : List Endpoint := [⟨359, true, (384289/1000000)⟩, ⟨349, true, (212817/500000)⟩, ⟨137, false, (139579/250000)⟩, ⟨259, true, (382261/1000000)⟩, ⟨125, true, (57377/125000)⟩, ⟨248, true, (330969/1000000)⟩, ⟨237, true, (321879/1000000)⟩, ⟨235, true, (207659/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 44, [70, 67, 29], ⟨139, true, (411931/1000000)⟩⟩, ⟨.polynomial 45, [62, 23, 60], ⟨148, true, (342023/1000000)⟩⟩, ⟨.polynomial 46, [26, 13, 60], ⟨569, true, (323887/1000000)⟩⟩, ⟨.polynomial 63, [88, 73, 46, 16, 52], ⟨36, true, (109961/1000000)⟩⟩, ⟨.polynomial 47, [35, 73, 10, 74, 6], ⟨236, true, (113851/1000000)⟩⟩, ⟨.polynomial 5, [78, 72, 6, 75, 53], ⟨346, true, (154907/1000000)⟩⟩, ⟨.polynomial 6, [77, 73, 6, 76, 54], ⟨356, true, (149187/1000000)⟩⟩, ⟨.polynomial 64, [42, 81, 91, 14, 63], ⟨245, true, (188721/1000000)⟩⟩]
def state57 : List Endpoint := [⟨245, true, (188721/1000000)⟩, ⟨356, true, (149187/1000000)⟩, ⟨346, true, (154907/1000000)⟩, ⟨236, true, (113851/1000000)⟩, ⟨36, true, (109961/1000000)⟩, ⟨569, true, (323887/1000000)⟩, ⟨148, true, (342023/1000000)⟩, ⟨139, true, (411931/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 48, [94, 81, 16, 39, 60], ⟨13, true, (106731/500000)⟩⟩, ⟨.polynomial 49, [0, 70, 17, 41, 59], ⟨17, true, (7627/50000)⟩⟩, ⟨.polynomial 11, [83, 70, 9, 75, 59], ⟨149, true, (132071/1000000)⟩⟩, ⟨.polynomial 66, [71, 20, 10, 93, 11, 1, 60], ⟨79, true, (149117/1000000)⟩⟩, ⟨.polynomial 15, [82, 51, 81, 90, 44, 89, 65], ⟨167, true, (37523/250000)⟩⟩, ⟨.polynomial 51, [48, 45, 89, 4, 95, 44, 62], ⟨27, true, (134/625)⟩⟩, ⟨.polynomial 52, [6, 84, 44, 45, 91, 85, 64], ⟨256, true, (76219/500000)⟩⟩, ⟨.polynomial 53, [7, 47, 79, 46, 91, 88, 64], ⟨247, true, (23051/125000)⟩⟩]
def state58 : List Endpoint := [⟨247, true, (23051/125000)⟩, ⟨256, true, (76219/500000)⟩, ⟨27, true, (134/625)⟩, ⟨167, true, (37523/250000)⟩, ⟨79, true, (149117/1000000)⟩, ⟨149, true, (132071/1000000)⟩, ⟨17, true, (7627/50000)⟩, ⟨13, true, (106731/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 55, [1, 15, 13, 47, 19, 86, 65], ⟨269, true, (245897/1000000)⟩⟩, ⟨.polynomial 20, [24, 78, 93, 90, 23, 82, 69], ⟨357, true, (6539/40000)⟩⟩, ⟨.polynomial 56, [78, 28, 17, 82, 18, 79, 67], ⟨479, true, (4333/40000)⟩⟩, ⟨.polynomial 59, [26, 47, 23, 85, 50, 30, 68], ⟨279, true, (80789/500000)⟩⟩, ⟨.polynomial 24, [6, 102, 96], ⟨25, true, (1001/2500)⟩⟩, ⟨.polynomial 65, [17, 46, 90], ⟨37, true, (362747/1000000)⟩⟩, ⟨.polynomial 25, [105, 12, 83], ⟨14, true, (16927/50000)⟩⟩, ⟨.polynomial 26, [18, 100, 17], ⟨234, true, (180879/500000)⟩⟩]
def state59 : List Endpoint := [⟨234, true, (180879/500000)⟩, ⟨14, true, (16927/50000)⟩, ⟨37, true, (362747/1000000)⟩, ⟨25, true, (1001/2500)⟩, ⟨279, true, (80789/500000)⟩, ⟨479, true, (4333/40000)⟩, ⟨357, true, (6539/40000)⟩, ⟨269, true, (245897/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨234, true, (180879/500000)⟩, ⟨14, true, (16927/50000)⟩, ⟨37, true, (362747/1000000)⟩, ⟨25, true, (1001/2500)⟩, ⟨279, true, (80789/500000)⟩, ⟨479, true, (4333/40000)⟩, ⟨357, true, (6539/40000)⟩, ⟨269, true, (245897/1000000)⟩, ⟨247, true, (23051/125000)⟩, ⟨256, true, (76219/500000)⟩, ⟨27, true, (134/625)⟩, ⟨167, true, (37523/250000)⟩, ⟨79, true, (149117/1000000)⟩, ⟨149, true, (132071/1000000)⟩, ⟨13, true, (106731/500000)⟩, ⟨245, true, (188721/1000000)⟩, ⟨356, true, (149187/1000000)⟩, ⟨346, true, (154907/1000000)⟩, ⟨236, true, (113851/1000000)⟩, ⟨36, true, (109961/1000000)⟩, ⟨569, true, (323887/1000000)⟩, ⟨148, true, (342023/1000000)⟩, ⟨139, true, (411931/1000000)⟩, ⟨137, false, (139579/250000)⟩, ⟨248, true, (330969/1000000)⟩, ⟨347, true, (224427/1000000)⟩, ⟨579, true, (127899/1000000)⟩, ⟨26, true, (5023/40000)⟩, ⟨157, true, (121377/1000000)⟩, ⟨127, true, (244639/1000000)⟩, ⟨567, true, (25747/250000)⟩, ⟨56, true, (366461/1000000)⟩, ⟨267, true, (28767/250000)⟩, ⟨156, false, (38807/62500)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 29, 34, 35, 42, 43, 44, 48, 50, 51, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 60, [18, 32, 55], ⟨237, true, (321919/1000000)⟩⟩, ⟨.polynomial 61, [26, 53, 6], ⟨349, true, (53219/125000)⟩⟩, ⟨.polynomial 28, [8, 54, 28], ⟨359, true, (192187/500000)⟩⟩, ⟨.polynomial 29, [59, 58, 14], ⟨137, true, (84023/250000)⟩⟩, ⟨.polynomial 62, [32, 34, 15], ⟨156, true, (374457/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨123, true, (180879/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [49, 67, 72, 33, 76, 21, 55], ⟨456, true, (142197/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 23, 38, 26, 74, 29, 53], ⟨169, true, (113191/500000)⟩⟩]
def state60 : List Endpoint := [⟨169, true, (113191/500000)⟩, ⟨456, true, (142197/1000000)⟩, ⟨123, true, (180879/500000)⟩, ⟨156, true, (374457/1000000)⟩, ⟨137, true, (84023/250000)⟩, ⟨359, true, (192187/500000)⟩, ⟨349, true, (53219/125000)⟩, ⟨237, true, (321919/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [50, 14, 76, 10, 75, 30, 54], ⟨179, true, (126849/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [50, 63, 75, 28, 10, 68, 30], ⟨146, true, (403393/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [50, 15, 22, 79, 37, 73, 17], ⟨267, true, (115131/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [50, 28, 74, 29, 14, 82, 81], ⟨56, true, (18329/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [51, 29, 75, 30, 22, 14, 81], ⟨67, true, (159969/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [52, 30, 76, 31, 75, 19, 63], ⟨567, true, (103/1000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [51, 42, 43, 76, 77, 7, 4], ⟨467, true, (142543/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [52, 43, 44, 77, 39, 64, 36], ⟨478, true, (78019/500000)⟩⟩]
def state61 : List Endpoint := [⟨478, true, (78019/500000)⟩, ⟨467, true, (142543/1000000)⟩, ⟨567, true, (103/1000)⟩, ⟨67, true, (159969/1000000)⟩, ⟨56, true, (18329/50000)⟩, ⟨267, true, (115131/1000000)⟩, ⟨146, true, (403393/1000000)⟩, ⟨179, true, (126849/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [52, 63, 12, 41, 30, 17], ⟨17, true, (152593/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [53, 64, 13, 42, 11, 81], ⟨127, true, (30587/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [54, 65, 14, 43, 75, 69], ⟨157, true, (60693/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [54, 14, 75, 35, 92, 22, 91], ⟨26, true, (201/1600)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [55, 15, 76, 36, 91, 34], ⟨36, true, (11/100)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [44, 32, 76, 77, 15, 20], ⟨236, true, (113881/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [45, 33, 77, 78, 80, 43, 6], ⟨468, true, (7249/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [57, 15, 76, 79, 82, 21], ⟨346, true, (38731/250000)⟩⟩]
def state62 : List Endpoint := [⟨346, true, (38731/250000)⟩, ⟨468, true, (7249/50000)⟩, ⟨236, true, (113881/1000000)⟩, ⟨36, true, (11/100)⟩, ⟨26, true, (201/1600)⟩, ⟨157, true, (60693/500000)⟩, ⟨127, true, (30587/125000)⟩, ⟨17, true, (152593/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [58, 16, 77, 80, 81, 21], ⟨356, true, (149199/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [59, 17, 78, 81, 61, 38], ⟨146, false, (615143/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 37, 11, 73, 74, 72, 46], ⟨579, true, (63953/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [60, 38, 13, 8, 87, 86, 3], ⟨347, true, (112221/500000)⟩⟩, ⟨.polynomial 33, [7, 15, 83], ⟨37, true, (362969/1000000)⟩⟩, ⟨.polynomial 34, [98, 12, 76], ⟨14, true, (338593/1000000)⟩⟩, ⟨.polynomial 36, [8, 39, 5], ⟨235, true, (207759/500000)⟩⟩, ⟨.polynomial 37, [9, 20, 86], ⟨237, true, (80503/250000)⟩⟩]
def state63 : List Endpoint := [⟨237, true, (80503/250000)⟩, ⟨235, true, (207759/500000)⟩, ⟨14, true, (338593/1000000)⟩, ⟨37, true, (362969/1000000)⟩, ⟨347, true, (112221/500000)⟩, ⟨579, true, (63953/500000)⟩, ⟨146, false, (615143/1000000)⟩, ⟨356, true, (149199/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨237, true, (80503/250000)⟩, ⟨235, true, (207759/500000)⟩, ⟨14, true, (338593/1000000)⟩, ⟨37, true, (362969/1000000)⟩, ⟨347, true, (112221/500000)⟩, ⟨579, true, (63953/500000)⟩, ⟨356, true, (149199/1000000)⟩, ⟨468, true, (7249/50000)⟩, ⟨26, true, (201/1600)⟩, ⟨157, true, (60693/500000)⟩, ⟨127, true, (30587/125000)⟩, ⟨478, true, (78019/500000)⟩, ⟨567, true, (103/1000)⟩, ⟨67, true, (159969/1000000)⟩, ⟨56, true, (18329/50000)⟩, ⟨267, true, (115131/1000000)⟩, ⟨179, true, (126849/1000000)⟩, ⟨169, true, (113191/500000)⟩, ⟨456, true, (142197/1000000)⟩, ⟨123, true, (180879/500000)⟩, ⟨137, true, (84023/250000)⟩, ⟨25, true, (1001/2500)⟩, ⟨279, true, (80789/500000)⟩, ⟨479, true, (4333/40000)⟩, ⟨357, true, (6539/40000)⟩, ⟨247, true, (23051/125000)⟩, ⟨13, true, (106731/500000)⟩, ⟨156, false, (38807/62500)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨38, false, (51563776521/100000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨28, false, (53255280567/100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 7, 9, 12, 13, 14, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 35, 36, 37, 38, 40, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 38, [57, 55, 7], ⟨248, true, (16549/50000)⟩⟩, ⟨.polynomial 39, [57, 11, 10], ⟨125, true, (229541/500000)⟩⟩, ⟨.polynomial 40, [58, 24, 7], ⟨259, true, (95621/250000)⟩⟩, ⟨.polynomial 0, [33, 7, 44], ⟨137, false, (558301/1000000)⟩⟩, ⟨.polynomial 41, [8, 50, 27], ⟨349, true, (425767/1000000)⟩⟩, ⟨.polynomial 42, [29, 51, 10], ⟨359, true, (384381/1000000)⟩⟩, ⟨.polynomial 44, [56, 53, 23], ⟨139, true, (206191/500000)⟩⟩, ⟨.polynomial 45, [48, 18, 46], ⟨148, true, (171019/500000)⟩⟩]
def state64 : List Endpoint := [⟨148, true, (171019/500000)⟩, ⟨139, true, (206191/500000)⟩, ⟨359, true, (384381/1000000)⟩, ⟨349, true, (425767/1000000)⟩, ⟨137, false, (558301/1000000)⟩, ⟨259, true, (95621/250000)⟩, ⟨125, true, (229541/500000)⟩, ⟨248, true, (16549/50000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 46, [20, 13, 46], ⟨569, true, (161953/500000)⟩⟩, ⟨.polynomial 63, [74, 59, 35, 15, 38], ⟨36, true, (110003/1000000)⟩⟩, ⟨.polynomial 47, [29, 59, 10, 60, 6], ⟨236, true, (1139/10000)⟩⟩, ⟨.polynomial 5, [64, 58, 6, 61, 39], ⟨346, true, (77463/500000)⟩⟩, ⟨.polynomial 6, [63, 59, 6, 62, 40], ⟨356, true, (373/2500)⟩⟩, ⟨.polynomial 64, [34, 67, 77, 14, 49], ⟨245, true, (188851/1000000)⟩⟩, ⟨.polynomial 48, [80, 67, 16, 33, 46], ⟨13, true, (3337/15625)⟩⟩, ⟨.polynomial 49, [0, 56, 17, 35, 45], ⟨17, true, (9539/62500)⟩⟩]
def state65 : List Endpoint := [⟨17, true, (9539/62500)⟩, ⟨13, true, (3337/15625)⟩, ⟨245, true, (188851/1000000)⟩, ⟨356, true, (373/2500)⟩, ⟨346, true, (77463/500000)⟩, ⟨236, true, (1139/10000)⟩, ⟨36, true, (110003/1000000)⟩, ⟨569, true, (161953/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 11, [69, 56, 9, 61, 45], ⟨149, true, (26427/200000)⟩⟩, ⟨.polynomial 66, [57, 20, 10, 79, 11, 1, 46], ⟨79, true, (74621/500000)⟩⟩, ⟨.polynomial 15, [68, 43, 67, 76, 38, 75, 51], ⟨167, true, (1201/8000)⟩⟩, ⟨.polynomial 51, [40, 39, 75, 4, 81, 38, 48], ⟨27, true, (107319/500000)⟩⟩, ⟨.polynomial 52, [6, 70, 38, 39, 77, 71, 50], ⟨256, true, (76247/500000)⟩⟩, ⟨.polynomial 53, [7, 41, 65, 40, 77, 74, 50], ⟨247, true, (184487/1000000)⟩⟩, ⟨.polynomial 55, [1, 15, 13, 41, 19, 72, 51], ⟨269, true, (123043/500000)⟩⟩, ⟨.polynomial 20, [24, 64, 79, 76, 23, 68, 55], ⟨357, true, (32703/200000)⟩⟩]
def state66 : List Endpoint := [⟨357, true, (32703/200000)⟩, ⟨269, true, (123043/500000)⟩, ⟨247, true, (184487/1000000)⟩, ⟨256, true, (76247/500000)⟩, ⟨27, true, (107319/500000)⟩, ⟨167, true, (1201/8000)⟩, ⟨79, true, (74621/500000)⟩, ⟨149, true, (26427/200000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 56, [64, 28, 17, 68, 18, 65, 53], ⟨479, true, (21677/200000)⟩⟩, ⟨.polynomial 59, [26, 41, 23, 71, 44, 30, 54], ⟨279, true, (80841/500000)⟩⟩, ⟨.polynomial 24, [6, 88, 82], ⟨25, true, (200319/500000)⟩⟩, ⟨.polynomial 65, [17, 40, 76], ⟨37, true, (90743/250000)⟩⟩, ⟨.polynomial 25, [91, 12, 69], ⟨14, true, (5291/15625)⟩⟩, ⟨.polynomial 26, [18, 86, 17], ⟨234, true, (180913/500000)⟩⟩, ⟨.polynomial 60, [19, 45, 79], ⟨237, true, (322031/1000000)⟩⟩, ⟨.polynomial 61, [35, 77, 6], ⟨349, true, (425827/1000000)⟩⟩]
def state67 : List Endpoint := [⟨349, true, (425827/1000000)⟩, ⟨237, true, (322031/1000000)⟩, ⟨234, true, (180913/500000)⟩, ⟨14, true, (5291/15625)⟩, ⟨37, true, (90743/250000)⟩, ⟨25, true, (200319/500000)⟩, ⟨279, true, (80841/500000)⟩, ⟨479, true, (21677/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 28, [8, 78, 37], ⟨359, true, (384421/1000000)⟩⟩, ⟨.polynomial 29, [83, 82, 14], ⟨137, true, (2689/8000)⟩⟩, ⟨.polynomial 62, [43, 46, 15], ⟨156, true, (374511/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨123, true, (180913/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [73, 91, 96, 44, 100, 22, 79], ⟨456, true, (142219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 24, 51, 27, 98, 30, 77], ⟨169, true, (113307/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 14, 100, 10, 99, 31, 78], ⟨179, true, (126897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [74, 87, 99, 29, 10, 92, 31], ⟨146, true, (403447/1000000)⟩⟩]
def state68 : List Endpoint := [⟨146, true, (403447/1000000)⟩, ⟨179, true, (126897/1000000)⟩, ⟨169, true, (113307/500000)⟩, ⟨456, true, (142219/1000000)⟩, ⟨123, true, (180913/500000)⟩, ⟨156, true, (374511/1000000)⟩, ⟨137, true, (2689/8000)⟩, ⟨359, true, (384421/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨146, true, (403447/1000000)⟩, ⟨179, true, (126897/1000000)⟩, ⟨169, true, (113307/500000)⟩, ⟨456, true, (142219/1000000)⟩, ⟨123, true, (180913/500000)⟩, ⟨156, true, (374511/1000000)⟩, ⟨137, true, (2689/8000)⟩, ⟨359, true, (384421/1000000)⟩, ⟨349, true, (425827/1000000)⟩, ⟨237, true, (322031/1000000)⟩, ⟨14, true, (5291/15625)⟩, ⟨37, true, (90743/250000)⟩, ⟨25, true, (200319/500000)⟩, ⟨279, true, (80841/500000)⟩, ⟨479, true, (21677/200000)⟩, ⟨357, true, (32703/200000)⟩, ⟨269, true, (123043/500000)⟩, ⟨247, true, (184487/1000000)⟩, ⟨256, true, (76247/500000)⟩, ⟨27, true, (107319/500000)⟩, ⟨167, true, (1201/8000)⟩, ⟨79, true, (74621/500000)⟩, ⟨149, true, (26427/200000)⟩, ⟨13, true, (3337/15625)⟩, ⟨356, true, (373/2500)⟩, ⟨346, true, (77463/500000)⟩, ⟨236, true, (1139/10000)⟩, ⟨569, true, (161953/500000)⟩, ⟨148, true, (171019/500000)⟩, ⟨137, false, (558301/1000000)⟩, ⟨248, true, (16549/50000)⟩, ⟨347, true, (112221/500000)⟩, ⟨26, true, (201/1600)⟩, ⟨157, true, (60693/500000)⟩, ⟨127, true, (30587/125000)⟩, ⟨156, false, (38807/62500)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨125, false, (825582569133/1000000000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨49, false, (801950120871/1000000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 32, 36, 39, 44, 48, 49, 50, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [42, 14, 21, 67, 32, 62, 16], ⟨267, true, (57581/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [42, 26, 63, 27, 20, 12, 68], ⟨67, true, (8003/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [43, 27, 64, 28, 63, 17, 51], ⟨567, true, (20601/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [42, 36, 37, 64, 65, 6, 3], ⟨467, true, (142559/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [43, 37, 38, 65, 34, 52, 32], ⟨478, true, (156043/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [43, 51, 11, 36, 28, 15], ⟨17, true, (152649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [44, 52, 12, 37, 10, 69], ⟨127, true, (61181/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [45, 53, 13, 38, 63, 57], ⟨157, true, (121391/1000000)⟩⟩]
def state69 : List Endpoint := [⟨157, true, (121391/1000000)⟩, ⟨127, true, (61181/250000)⟩, ⟨17, true, (152649/1000000)⟩, ⟨478, true, (156043/1000000)⟩, ⟨467, true, (142559/1000000)⟩, ⟨567, true, (20601/200000)⟩, ⟨67, true, (8003/50000)⟩, ⟨267, true, (57581/500000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [45, 13, 63, 32, 79, 20, 78], ⟨26, true, (125651/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [38, 29, 63, 64, 13, 18], ⟨236, true, (56957/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [39, 30, 64, 65, 67, 38, 5], ⟨468, true, (28997/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [47, 13, 63, 66, 69, 19], ⟨346, true, (77467/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [48, 14, 64, 67, 68, 19], ⟨356, true, (29841/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [49, 15, 65, 68, 51, 35], ⟨146, false, (307567/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 34, 10, 60, 61, 59, 41], ⟨579, true, (127909/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [50, 35, 12, 7, 74, 73, 3], ⟨347, true, (224449/1000000)⟩⟩]
def state70 : List Endpoint := [⟨347, true, (224449/1000000)⟩, ⟨579, true, (127909/1000000)⟩, ⟨146, false, (307567/500000)⟩, ⟨356, true, (29841/200000)⟩, ⟨346, true, (77467/500000)⟩, ⟨468, true, (28997/200000)⟩, ⟨236, true, (56957/500000)⟩, ⟨26, true, (125651/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨347, true, (224449/1000000)⟩, ⟨579, true, (127909/1000000)⟩, ⟨356, true, (29841/200000)⟩, ⟨468, true, (28997/200000)⟩, ⟨236, true, (56957/500000)⟩, ⟨26, true, (125651/1000000)⟩, ⟨157, true, (121391/1000000)⟩, ⟨127, true, (61181/250000)⟩, ⟨17, true, (152649/1000000)⟩, ⟨567, true, (20601/200000)⟩, ⟨67, true, (8003/50000)⟩, ⟨267, true, (57581/500000)⟩, ⟨179, true, (126897/1000000)⟩, ⟨169, true, (113307/500000)⟩, ⟨456, true, (142219/1000000)⟩, ⟨123, true, (180913/500000)⟩, ⟨137, true, (2689/8000)⟩, ⟨25, true, (200319/500000)⟩, ⟨279, true, (80841/500000)⟩, ⟨479, true, (21677/200000)⟩, ⟨357, true, (32703/200000)⟩, ⟨247, true, (184487/1000000)⟩, ⟨256, true, (76247/500000)⟩, ⟨13, true, (3337/15625)⟩, ⟨139, false, (4201126679/6250000000)⟩, ⟨135, false, (438123/500000)⟩, ⟨134, false, (875743/1000000)⟩, ⟨124, false, (875743/1000000)⟩, ⟨234, false, (655408688429/1000000000000)⟩, ⟨35, false, (438123/500000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (124257/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (61877/500000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (67187/125000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 3, 5, 6, 7, 8, 9, 10, 13, 14, 15, 17, 18, 19, 20, 22, 28, 29, 30, 31, 33, 34, 39, 52, 53, 54, 56, 57, 59, 60, 61, 62, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 67, [5, 48, 43], ⟨28, true, (311651/1000000)⟩⟩, ⟨.polynomial 34, [51, 9, 33], ⟨14, true, (338649/1000000)⟩⟩, ⟨.polynomial 36, [6, 24, 4], ⟨235, true, (415613/1000000)⟩⟩, ⟨.polynomial 37, [7, 14, 40], ⟨237, true, (80519/250000)⟩⟩, ⟨.polynomial 38, [49, 47, 7], ⟨248, true, (66197/200000)⟩⟩, ⟨.polynomial 39, [49, 12, 11], ⟨125, true, (91823/200000)⟩⟩, ⟨.polynomial 40, [50, 24, 7], ⟨259, true, (382591/1000000)⟩⟩, ⟨.polynomial 0, [33, 7, 39], ⟨137, false, (279147/500000)⟩⟩]
def state71 : List Endpoint := [⟨137, false, (279147/500000)⟩, ⟨259, true, (382591/1000000)⟩, ⟨125, true, (91823/200000)⟩, ⟨248, true, (66197/200000)⟩, ⟨237, true, (80519/250000)⟩, ⟨235, true, (415613/1000000)⟩, ⟨14, true, (338649/1000000)⟩, ⟨28, true, (311651/1000000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 41, [8, 42, 27], ⟨349, true, (212917/500000)⟩⟩, ⟨.polynomial 42, [29, 43, 10], ⟨359, true, (48053/125000)⟩⟩, ⟨.polynomial 44, [48, 45, 23], ⟨139, true, (206307/500000)⟩⟩, ⟨.polynomial 46, [20, 12, 41], ⟨569, true, (161957/500000)⟩⟩, ⟨.polynomial 63, [64, 50, 35, 14, 37], ⟨36, true, (110023/1000000)⟩⟩, ⟨.polynomial 47, [28, 50, 9, 51, 5], ⟨236, true, (113923/1000000)⟩⟩, ⟨.polynomial 5, [55, 49, 5, 52, 38], ⟨346, true, (30987/200000)⟩⟩, ⟨.polynomial 6, [54, 50, 5, 53, 39], ⟨356, true, (74603/500000)⟩⟩]
def state72 : List Endpoint := [⟨356, true, (74603/500000)⟩, ⟨346, true, (30987/200000)⟩, ⟨236, true, (113923/1000000)⟩, ⟨36, true, (110023/1000000)⟩, ⟨569, true, (161957/500000)⟩, ⟨139, true, (206307/500000)⟩, ⟨359, true, (48053/125000)⟩, ⟨349, true, (212917/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 64, [33, 58, 67, 13, 45], ⟨245, true, (37783/200000)⟩⟩, ⟨.polynomial 48, [70, 58, 15, 32, 44], ⟨13, true, (213617/1000000)⟩⟩, ⟨.polynomial 49, [0, 50, 16, 34, 44], ⟨17, true, (19083/125000)⟩⟩, ⟨.polynomial 15, [57, 40, 56, 65, 35, 64, 47], ⟨167, true, (150141/1000000)⟩⟩, ⟨.polynomial 52, [3, 58, 34, 35, 65, 59, 46], ⟨256, true, (152521/1000000)⟩⟩, ⟨.polynomial 55, [0, 10, 9, 36, 14, 59, 46], ⟨269, true, (246179/1000000)⟩⟩, ⟨.polynomial 20, [19, 54, 66, 63, 18, 55, 49], ⟨357, true, (81767/500000)⟩⟩, ⟨.polynomial 59, [20, 35, 17, 57, 38, 24, 48], ⟨279, true, (161733/1000000)⟩⟩]
def state73 : List Endpoint := [⟨279, true, (161733/1000000)⟩, ⟨357, true, (81767/500000)⟩, ⟨269, true, (246179/1000000)⟩, ⟨256, true, (152521/1000000)⟩, ⟨167, true, (150141/1000000)⟩, ⟨17, true, (19083/125000)⟩, ⟨13, true, (213617/1000000)⟩, ⟨245, true, (37783/200000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨279, true, (161733/1000000)⟩, ⟨357, true, (81767/500000)⟩, ⟨269, true, (246179/1000000)⟩, ⟨256, true, (152521/1000000)⟩, ⟨167, true, (150141/1000000)⟩, ⟨17, true, (19083/125000)⟩, ⟨356, true, (74603/500000)⟩, ⟨346, true, (30987/200000)⟩, ⟨236, true, (113923/1000000)⟩, ⟨36, true, (110023/1000000)⟩, ⟨139, true, (206307/500000)⟩, ⟨137, false, (279147/500000)⟩, ⟨248, true, (66197/200000)⟩, ⟨28, true, (311651/1000000)⟩, ⟨579, true, (127909/1000000)⟩, ⟨67, true, (8003/50000)⟩, ⟨267, true, (57581/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 13, 16, 19, 23, 25, 34, 35, 55, 56, 58, 59, 60, 61, 62, 64, 65, 68, 69, 71, 72, 73, 74, 77] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 65, [9, 15, 22], ⟨37, true, (363083/1000000)⟩⟩, ⟨.polynomial 68, [10, 30, 22], ⟨38, true, (296023/1000000)⟩⟩, ⟨.polynomial 25, [33, 7, 20], ⟨14, true, (42333/125000)⟩⟩, ⟨.polynomial 26, [11, 30, 10], ⟨234, true, (180929/500000)⟩⟩, ⟨.polynomial 69, [12, 7, 10], ⟨235, true, (8313/20000)⟩⟩, ⟨.polynomial 60, [13, 21, 27], ⟨237, true, (64417/200000)⟩⟩, ⟨.polynomial 70, [14, 8, 26], ⟨239, true, (226551/500000)⟩⟩, ⟨.polynomial 71, [33, 7, 21], ⟨259, true, (191321/500000)⟩⟩]
def state74 : List Endpoint := [⟨259, true, (191321/500000)⟩, ⟨239, true, (226551/500000)⟩, ⟨237, true, (64417/200000)⟩, ⟨235, true, (8313/20000)⟩, ⟨234, true, (180929/500000)⟩, ⟨14, true, (42333/125000)⟩, ⟨38, true, (296023/1000000)⟩, ⟨37, true, (363083/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 28, [9, 27, 22], ⟨359, true, (384443/1000000)⟩⟩, ⟨.polynomial 31, [5], ⟨123, true, (180929/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [21, 14, 32, 33, 0, 4], ⟨236, true, (11393/100000)⟩⟩]
def state75 : List Endpoint := [⟨236, true, (11393/100000)⟩, ⟨123, true, (180929/500000)⟩, ⟨359, true, (384443/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-311651/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-42333/125000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-180929/500000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-8313/20000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-226551/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-66197/200000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-191321/500000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-384443/1000000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-11393/100000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-161733/1000000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-363083/1000000),[])]
def factor21 : Polynomial := [(1,[5]),(-1,[3])]
def factor22 : Polynomial := [(1,[4]),(-1,[3])]
def factor23 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-206307/500000),[])]
def factor24 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-296023/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (311651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((311651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨14, true, (42333/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((42333/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨234, true, (180929/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((180929/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (8313/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((8313/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (226551/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((226551/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (66197/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((66197/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (191321/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((191321/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (384443/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((384443/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (11393/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((11393/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (161733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((161733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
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
  · have he := hb (⟨37, true, (363083/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((363083/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨139, true, (206307/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((206307/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨38, true, (296023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((296023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((11119/62500),(67021/125000)), ((66731/500000),(84571/200000)), ((36659/62500),(875831/1000000)), ((566531/1000000),(874729/1000000)), ((566531/1000000),(875831/1000000)), ((566531/1000000),(874729/1000000)), ((391757/1000000),(89937/125000)), ((153461/1000000),(85249/200000)), ((11807/40000),(342047/500000)), ((907/2000),(781807/1000000)), ((752293/1000000),1), ((125777/1000000),(492879/1000000)), ((66731/500000),(245757/500000)), ((147597/200000),1)]

def box0 : Box := [((148681/1000000),(537079/1000000)), ((15989/125000),(115149/250000)), ((541113/1000000),(438123/500000)), ((67187/125000),(875743/1000000)), ((67187/125000),(438123/500000)), ((67187/125000),(875743/1000000)), ((15327/40000),(45169/62500)), ((599/4000),(429007/1000000)), ((26093/100000),(86833/125000)), ((440999/1000000),(782743/1000000)), ((354471/500000),1), ((31069/250000),(124131/250000)), ((15989/125000),(248293/500000)), ((710949/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(148681/1000000)⟩, ⟨1,1,true,(15989/125000)⟩, ⟨2,0,false,(537079/1000000)⟩, ⟨3,12,true,(15989/125000)⟩, ⟨4,11,true,(31069/250000)⟩, ⟨5,1,false,(92609/200000)⟩, ⟨5,2,true,(541113/1000000)⟩, ⟨6,1,false,(115149/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmppmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((148681/1000000),(537079/1000000)), ((15989/125000),(52893/125000)), ((290507/500000),(438123/500000)), ((562939/1000000),(875743/1000000)), ((67187/125000),(438123/500000)), ((67187/125000),(875743/1000000)), ((15327/40000),(45169/62500)), ((599/4000),(429007/1000000)), ((26093/100000),(86833/125000)), ((440999/1000000),(782743/1000000)), ((746667/1000000),1), ((31069/250000),(124053/250000)), ((15989/125000),(491803/1000000)), ((710949/1000000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(271781/500000)⟩, ⟨7,1,false,(52893/125000)⟩, ⟨7,2,true,(290507/500000)⟩, ⟨8,11,false,(124053/250000)⟩, ⟨9,12,false,(123401/250000)⟩, ⟨10,10,true,(746667/1000000)⟩, ⟨11,3,true,(562939/1000000)⟩, ⟨12,12,false,(491803/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((148681/1000000),(537079/1000000)), ((15989/125000),(52893/125000)), ((290507/500000),(438123/500000)), ((562939/1000000),(875743/1000000)), ((67187/125000),(438123/500000)), ((67187/125000),(218931/250000)), ((96429/250000),(180529/250000)), ((38061/250000),(21421/50000)), ((57929/200000),(684807/1000000)), ((440999/1000000),(782743/1000000)), ((746667/1000000),1), ((31069/250000),(124053/250000)), ((15989/125000),(491803/1000000)), ((142229/200000),1)]
def cutGroup2 : List Cut := [⟨13,5,false,(218931/250000)⟩, ⟨13,13,true,(142229/200000)⟩, ⟨14,7,true,(38061/250000)⟩, ⟨15,6,false,(180529/250000)⟩, ⟨16,8,true,(57929/200000)⟩, ⟨17,7,false,(21421/50000)⟩, ⟨18,6,true,(96429/250000)⟩, ⟨19,8,false,(684807/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((176269/1000000),(26853/50000)), ((831/6250),(52893/125000)), ((290507/500000),(438123/500000)), ((562939/1000000),(218931/250000)), ((562939/1000000),(438123/500000)), ((562939/1000000),(218931/250000)), ((96429/250000),(180529/250000)), ((38061/250000),(21421/50000)), ((57929/200000),(684807/1000000)), ((89369/200000),(782743/1000000)), ((746667/1000000),1), ((31069/250000),(124053/250000)), ((831/6250),(491803/1000000)), ((142229/200000),1)]
def cutGroup3 : List Cut := [⟨20,9,true,(89369/200000)⟩, ⟨21,3,false,(218931/250000)⟩, ⟨21,5,true,(562939/1000000)⟩, ⟨22,4,true,(562939/1000000)⟩, ⟨0,0,true,(176269/1000000)⟩, ⟨1,1,true,(831/6250)⟩, ⟨2,0,false,(26853/50000)⟩, ⟨3,12,true,(831/6250)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((176269/1000000),(26853/50000)), ((831/6250),(52893/125000)), ((293031/500000),(8761/10000)), ((565647/1000000),(218931/250000)), ((562939/1000000),(438123/500000)), ((562939/1000000),(2734/3125)), ((96429/250000),(180529/250000)), ((38061/250000),(21421/50000)), ((57929/200000),(684807/1000000)), ((89369/200000),(782743/1000000)), ((751401/1000000),1), ((391/3125),(493983/1000000)), ((831/6250),(491803/1000000)), ((717897/1000000),1)]
def cutGroup4 : List Cut := [⟨4,11,true,(391/3125)⟩, ⟨7,2,true,(293031/500000)⟩, ⟨8,11,false,(493983/1000000)⟩, ⟨10,2,false,(8761/10000)⟩, ⟨10,10,true,(751401/1000000)⟩, ⟨11,3,true,(565647/1000000)⟩, ⟨23,13,true,(717897/1000000)⟩, ⟨13,5,false,(2734/3125)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((176269/1000000),(26853/50000)), ((831/6250),(52893/125000)), ((293031/500000),(8761/10000)), ((565647/1000000),(218931/250000)), ((562939/1000000),(438123/500000)), ((562939/1000000),(2734/3125)), ((78189/200000),(719821/1000000)), ((38327/250000),(85489/200000)), ((294693/1000000),(342339/500000)), ((89369/200000),(391229/500000)), ((751401/1000000),1), ((391/3125),(493983/1000000)), ((831/6250),(491803/1000000)), ((22981/31250),1)]
def cutGroup5 : List Cut := [⟨13,13,true,(22981/31250)⟩, ⟨14,7,true,(38327/250000)⟩, ⟨15,6,false,(719821/1000000)⟩, ⟨16,8,true,(294693/1000000)⟩, ⟨24,9,false,(391229/500000)⟩, ⟨17,7,false,(85489/200000)⟩, ⟨18,6,true,(78189/200000)⟩, ⟨19,8,false,(342339/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((176269/1000000),(26853/50000)), ((831/6250),(52893/125000)), ((293031/500000),(875957/1000000)), ((565647/1000000),(54677/62500)), ((562939/1000000),(875957/1000000)), ((565647/1000000),(2734/3125)), ((78189/200000),(719821/1000000)), ((38327/250000),(85489/200000)), ((294693/1000000),(342339/500000)), ((28309/62500),(391229/500000)), ((751401/1000000),1), ((15643/125000),(493983/1000000)), ((831/6250),(491803/1000000)), ((22981/31250),1)]
def cutGroup6 : List Cut := [⟨20,9,true,(28309/62500)⟩, ⟨21,3,false,(2734/3125)⟩, ⟨21,5,true,(565647/1000000)⟩, ⟨25,4,false,(8761/10000)⟩, ⟨26,11,true,(15643/125000)⟩, ⟨27,2,false,(875957/1000000)⟩, ⟨28,4,false,(875957/1000000)⟩, ⟨29,3,false,(54677/62500)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((11119/62500),(67021/125000)), ((66721/500000),(52893/125000)), ((293031/500000),(875957/1000000)), ((565647/1000000),(54677/62500)), ((565647/1000000),(875957/1000000)), ((565647/1000000),(54677/62500)), ((78189/200000),(719821/1000000)), ((38327/250000),(85489/200000)), ((294693/1000000),(342339/500000)), ((28309/62500),(391229/500000)), ((751401/1000000),1), ((125777/1000000),(493983/1000000)), ((13313/100000),(491803/1000000)), ((22981/31250),1)]
def cutGroup7 : List Cut := [⟨30,5,false,(54677/62500)⟩, ⟨31,12,true,(13313/100000)⟩, ⟨32,1,true,(13313/100000)⟩, ⟨22,4,true,(565647/1000000)⟩, ⟨0,0,true,(11119/62500)⟩, ⟨1,1,true,(66721/500000)⟩, ⟨33,11,true,(125777/1000000)⟩, ⟨2,0,false,(67021/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((11119/62500),(67021/125000)), ((66721/500000),(84571/200000)), ((36659/62500),(218961/250000)), ((566531/1000000),(54677/62500)), ((565647/1000000),(875957/1000000)), ((565647/1000000),(54677/62500)), ((78189/200000),(719821/1000000)), ((38327/250000),(85489/200000)), ((294693/1000000),(342339/500000)), ((28309/62500),(391229/500000)), ((752293/1000000),1), ((125777/1000000),(492879/1000000)), ((66721/500000),(245757/500000)), ((22981/31250),1)]
def cutGroup8 : List Cut := [⟨3,12,true,(66721/500000)⟩, ⟨7,1,false,(84571/200000)⟩, ⟨7,2,true,(36659/62500)⟩, ⟨8,11,false,(492879/1000000)⟩, ⟨10,2,false,(218961/250000)⟩, ⟨10,10,true,(752293/1000000)⟩, ⟨11,3,true,(566531/1000000)⟩, ⟨12,12,false,(245757/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((11119/62500),(67021/125000)), ((66721/500000),(84571/200000)), ((36659/62500),(218961/250000)), ((566531/1000000),(54677/62500)), ((565647/1000000),(875957/1000000)), ((565647/1000000),(874751/1000000)), ((391757/1000000),(89937/125000)), ((153461/1000000),(85249/200000)), ((11807/40000),(342339/500000)), ((28309/62500),(781807/1000000)), ((752293/1000000),1), ((125777/1000000),(492879/1000000)), ((66721/500000),(245757/500000)), ((147597/200000),1)]
def cutGroup9 : List Cut := [⟨13,5,false,(874751/1000000)⟩, ⟨13,13,true,(147597/200000)⟩, ⟨14,7,true,(153461/1000000)⟩, ⟨15,6,false,(89937/125000)⟩, ⟨16,8,true,(11807/40000)⟩, ⟨24,9,false,(781807/1000000)⟩, ⟨17,7,false,(85249/200000)⟩, ⟨18,6,true,(391757/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((11119/62500),(67021/125000)), ((66721/500000),(84571/200000)), ((36659/62500),(875831/1000000)), ((566531/1000000),(874729/1000000)), ((565647/1000000),(875831/1000000)), ((566531/1000000),(874751/1000000)), ((391757/1000000),(89937/125000)), ((153461/1000000),(85249/200000)), ((11807/40000),(342047/500000)), ((907/2000),(781807/1000000)), ((752293/1000000),1), ((125777/1000000),(492879/1000000)), ((66721/500000),(245757/500000)), ((147597/200000),1)]
def cutGroup10 : List Cut := [⟨19,8,false,(342047/500000)⟩, ⟨20,9,true,(907/2000)⟩, ⟨21,3,false,(874751/1000000)⟩, ⟨21,5,true,(566531/1000000)⟩, ⟨25,4,false,(218961/250000)⟩, ⟨27,2,false,(875831/1000000)⟩, ⟨28,4,false,(875831/1000000)⟩, ⟨29,3,false,(874729/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨30,5,false,(874729/1000000)⟩, ⟨31,12,true,(66731/500000)⟩, ⟨32,1,true,(66731/500000)⟩, ⟨22,4,true,(566531/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state75, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmppmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  exact coordinate_bounds p hbox hs hstate75


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,6,8) false, Bracket.fact (3,6,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: Bracket.fact (2,6,8) false :: Bracket.fact (3,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,8) false hBPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-21465048073/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-18746753179/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2795606777/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((5542424733/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-37689428713/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-4003967189/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2311227243/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-29856749953/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((5428728977/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((62244310483/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb10
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb16
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht16⟩
    have hl := p.domain.triangle_checked (t := (3,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((813446467/1250000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb17 := (Bracket.fact (1,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (9,3,7) true) := by
    apply Bracket.fact_intro (9,3,7) true
    change 0 < sarea (W 9) (W 3) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,3,7) false) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) false hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (3,1,9)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((658103505673/1000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (9,3,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨158, false, (409747508287/500000000000)⟩, ⟨149, false, (433469/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨349, false, (404889982389/500000000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨248, false, (40562210511/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨237, false, (580389280783/1000000000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨49, false, (385114531663/500000000000)⟩, ⟨45, false, (601926757063/1000000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨34, false, (832690219191/1000000000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨24, false, (135866042331/200000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (2416893389/7812500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (163146789011/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨245, true, (11307109781/62500000000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (25365677193/62500000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (114885468337/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (409747508287/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((409747508287/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (433469/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((433469/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (658103505673/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((658103505673/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (813446467/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((813446467/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (875831/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((875831/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (404889982389/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((404889982389/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (874729/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((874729/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (51192890219/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((51192890219/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (40562210511/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((40562210511/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (874729/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((874729/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (580389280783/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((580389280783/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (649371693001/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((649371693001/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (385114531663/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((385114531663/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (601926757063/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((601926757063/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (31923568549/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31923568549/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875831/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875831/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (832690219191/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((832690219191/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (265195281741/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((265195281741/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (10401972437/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((10401972437/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (135866042331/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((135866042331/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (125271/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-125271/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (2416893389/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-2416893389/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (124169/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-124169/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (163146789011/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-163146789011/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (566531/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-566531/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (11307109781/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-11307109781/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (25365677193/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-25365677193/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (114885468337/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-114885468337/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (1,[346, 139]), (-1,[349, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,2,1,8⟩
def clause : Clause := [[(-1,[24, 148]), (-1,[14, 248]), (1,[48, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 2 3 5 1 7
def clause : Clause := [[(1,[135, 27]), (-1,[157, 23]), (-1,[137, 25]), (-1,[357, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 6 7
def clause : Clause := [[(-1,[136, 247]), (1,[167, 234]), (-1,[367, 124]), (-1,[137, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 6 0 3 4 5
def clause : Clause := [[(1,[34, 256]), (-1,[345, 26]), (-1,[45, 236]), (-1,[35, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 8 0 3 4 5
def clause : Clause := [[(1,[34, 258]), (-1,[345, 28]), (-1,[45, 238]), (-1,[35, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 2 5 7 8
def clause : Clause := [[(-1,[257, 148]), (1,[578, 124]), (-1,[278, 145]), (-1,[258, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,4,8) 6
def clause : Clause := [[(1,[248]), (-1,[246]), (-1,[468]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨3,2,1,6,7⟩
def clause : Clause := [[(-1,[123, 367]), (1,[236, 137]), (-1,[237, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (-1,[14, 137]), (1,[17, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 2 5 7
def clause : Clause := [[(-1,[25, 137]), (-1,[257, 13]), (-1,[57, 123]), (1,[27, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(1,[34, 168]), (-1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 7 9 2 3 4 1
def clause : Clause := [[(-1,[234, 179]), (1,[134, 279]), (-1,[124, 379]), (-1,[123, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,2,3,4⟩
def clause : Clause := [[(-1,[25, 345]), (1,[35, 245]), (-1,[45, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 0 7 3 5 1 9
def clause : Clause := [[(1,[135, 79]), (-1,[159, 37]), (-1,[139, 57]), (-1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 3 1 0 2 6 8
def clause : Clause := [[(1,[26, 138]), (-1,[268, 13]), (-1,[68, 123]), (-1,[28, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 7 9 2 3 5 1
def clause : Clause := [[(-1,[235, 179]), (1,[135, 279]), (-1,[125, 379]), (-1,[123, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [6, 38, 28], ⟨347, false, (502729/1000000)⟩⟩, ⟨.polynomial 1, [75, 65, 73, 67, 20], ⟨18, true, (31829/250000)⟩⟩, ⟨.polynomial 2, [79, 54, 76, 61, 21], ⟨123, true, (14469/125000)⟩⟩, ⟨.polynomial 3, [47, 37, 45, 42, 5], ⟨346, true, (14179/100000)⟩⟩, ⟨.polynomial 4, [45, 38, 44, 43, 6], ⟨356, true, (137499/1000000)⟩⟩, ⟨.polynomial 5, [81, 32, 71, 55, 14], ⟨48, true, (6491/40000)⟩⟩, ⟨.polynomial 6, [76, 54, 68, 64, 24], ⟨357, true, (5437/40000)⟩⟩, ⟨.polynomial 7, [4, 35, 59, 45, 13], ⟨127, true, (38601/200000)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (38601/200000)⟩, ⟨357, true, (5437/40000)⟩, ⟨48, true, (6491/40000)⟩, ⟨356, true, (137499/1000000)⟩, ⟨346, true, (14179/100000)⟩, ⟨123, true, (14469/125000)⟩, ⟨18, true, (31829/250000)⟩, ⟨347, false, (502729/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 36, 46, 40, 14], ⟨157, true, (113741/1000000)⟩⟩, ⟨.polynomial 9, [53, 33, 46, 41, 13], ⟨149, true, (113597/1000000)⟩⟩, ⟨.polynomial 10, [78, 38, 75, 48, 9], ⟨17, true, (12903/125000)⟩⟩, ⟨.polynomial 11, [2, 88, 49, 86, 4, 85, 15], ⟨27, true, (115387/1000000)⟩⟩, ⟨.polynomial 12, [65, 80, 43, 89, 60, 83, 27], ⟨247, true, (110601/1000000)⟩⟩, ⟨.polynomial 13, [52, 0, 49, 65, 51, 64, 24], ⟨167, true, (34233/250000)⟩⟩, ⟨.polynomial 14, [53, 63, 48, 66, 51, 65, 25], ⟨169, true, (167823/1000000)⟩⟩, ⟨.polynomial 15, [60, 88, 82, 72, 85, 66, 31], ⟨256, true, (61269/500000)⟩⟩]
def state1 : List Endpoint := [⟨256, true, (61269/500000)⟩, ⟨169, true, (167823/1000000)⟩, ⟨167, true, (34233/250000)⟩, ⟨247, true, (110601/1000000)⟩, ⟨27, true, (115387/1000000)⟩, ⟨17, true, (12903/125000)⟩, ⟨149, true, (113597/1000000)⟩, ⟨157, true, (113741/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [87, 64, 61, 4, 83, 72, 31], ⟨247, true, (14833/100000)⟩⟩, ⟨.polynomial 17, [62, 89, 84, 72, 87, 67, 33], ⟨258, true, (152647/500000)⟩⟩, ⟨.polynomial 18, [76, 46, 66, 62, 74, 50, 27], ⟨357, true, (143403/1000000)⟩⟩, ⟨.polynomial 19, [75, 9, 52, 71, 73, 47, 25], ⟨279, true, (7883/62500)⟩⟩, ⟨.polynomial 20, [68, 47, 66, 52, 2, 48, 29], ⟨578, true, (102077/1000000)⟩⟩, ⟨.polynomial 21, [73, 81, 87, 68, 95, 47, 40], ⟨168, true, (32121/250000)⟩⟩, ⟨.polynomial 22, [10, 84, 70], ⟨25, true, (301387/1000000)⟩⟩, ⟨.polynomial 23, [88, 12, 51], ⟨14, true, (36153/125000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (36153/125000)⟩, ⟨25, true, (301387/1000000)⟩, ⟨168, true, (32121/250000)⟩, ⟨578, true, (102077/1000000)⟩, ⟨279, true, (7883/62500)⟩, ⟨357, true, (143403/1000000)⟩, ⟨258, true, (152647/500000)⟩, ⟨247, true, (14833/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [81, 75, 20], ⟨234, true, (32779/100000)⟩⟩, ⟨.polynomial 25, [82, 9, 20], ⟨235, true, (353037/1000000)⟩⟩, ⟨.polynomial 26, [9, 6, 51], ⟨249, true, (183729/500000)⟩⟩, ⟨.polynomial 27, [8, 60, 49], ⟨359, true, (329403/1000000)⟩⟩, ⟨.polynomial 28, [67, 64, 14], ⟨137, true, (80733/250000)⟩⟩, ⟨.polynomial 29, [68, 63, 14], ⟨139, true, (353823/1000000)⟩⟩, ⟨.polynomial 30, [6, 43], ⟨15, true, (59523/500000)⟩⟩, ⟨.polynomial 31, [6], ⟨123, true, (32779/100000)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (32779/100000)⟩, ⟨15, true, (59523/500000)⟩, ⟨139, true, (353823/1000000)⟩, ⟨137, true, (80733/250000)⟩, ⟨359, true, (329403/1000000)⟩, ⟨249, true, (183729/500000)⟩, ⟨235, true, (353037/1000000)⟩, ⟨234, true, (32779/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [1], ⟨13, true, (59523/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [51, 81, 95, 21, 103, 7], ⟨357, true, (146267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,8, true⟩, [52, 82, 96, 22, 28, 84, 64], ⟨478, true, (128661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [52, 82, 95, 108, 102, 88, 65], ⟨456, true, (35257/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [51, 31, 99, 105, 97, 6, 60], ⟨169, true, (88043/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [52, 3, 99, 105, 98, 7, 61], ⟨179, true, (24139/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [52, 73, 98, 107, 14, 82, 65], ⟨146, true, (178211/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,6, false⟩, [52, 70, 101, 104, 112, 90, 23], ⟨267, true, (97563/1000000)⟩⟩]
def state4 : List Endpoint := [⟨267, true, (97563/1000000)⟩, ⟨146, true, (178211/500000)⟩, ⟨179, true, (24139/200000)⟩, ⟨169, true, (88043/500000)⟩, ⟨456, true, (35257/250000)⟩, ⟨478, true, (128661/1000000)⟩, ⟨357, true, (146267/1000000)⟩, ⟨13, true, (59523/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨267, true, (97563/1000000)⟩, ⟨146, true, (178211/500000)⟩, ⟨179, true, (24139/200000)⟩, ⟨169, true, (88043/500000)⟩, ⟨456, true, (35257/250000)⟩, ⟨478, true, (128661/1000000)⟩, ⟨357, true, (146267/1000000)⟩, ⟨13, true, (59523/500000)⟩, ⟨123, true, (32779/100000)⟩, ⟨137, true, (80733/250000)⟩, ⟨359, true, (329403/1000000)⟩, ⟨249, true, (183729/500000)⟩, ⟨234, true, (32779/100000)⟩, ⟨14, true, (36153/125000)⟩, ⟨25, true, (301387/1000000)⟩, ⟨168, true, (32121/250000)⟩, ⟨578, true, (102077/1000000)⟩, ⟨279, true, (7883/62500)⟩, ⟨247, true, (14833/100000)⟩, ⟨167, true, (34233/250000)⟩, ⟨149, true, (113597/1000000)⟩, ⟨157, true, (113741/1000000)⟩, ⟨127, true, (38601/200000)⟩, ⟨346, true, (14179/100000)⟩, ⟨18, true, (31829/250000)⟩, ⟨158, false, (409747508287/500000000000)⟩, ⟨149, false, (433469/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨349, false, (404889982389/500000000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨248, false, (40562210511/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨237, false, (580389280783/1000000000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨49, false, (385114531663/500000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨34, false, (832690219191/1000000000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨245, true, (11307109781/62500000000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 26, 30, 31, 32, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 81, 83, 84, 85, 87, 88, 90, 91, 92, 93, 96, 97, 100, 101, 102, 105, 107, 110, 112, 114, 117] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [36, 23, 66, 70, 14, 76, 75], ⟨56, true, (171661/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [37, 24, 67, 71, 65, 7, 53], ⟨567, true, (25157/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,8, true⟩, [37, 59, 2, 72, 67, 62, 7], ⟨468, true, (64259/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [36, 0, 66, 69, 81, 16, 27], ⟨16, true, (31509/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [36, 25, 26, 68, 16, 66, 65], ⟨347, true, (217143/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [37, 26, 27, 69, 71, 9, 6], ⟨467, true, (67113/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [38, 27, 28, 70, 71, 57, 54], ⟨478, true, (139947/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [38, 56, 16, 2, 15, 74], ⟨127, true, (244001/1000000)⟩⟩]
def state5 : List Endpoint := [⟨127, true, (244001/1000000)⟩, ⟨478, true, (139947/1000000)⟩, ⟨467, true, (67113/500000)⟩, ⟨347, true, (217143/1000000)⟩, ⟨16, true, (31509/250000)⟩, ⟨468, true, (64259/500000)⟩, ⟨567, true, (25157/250000)⟩, ⟨56, true, (171661/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 3,1, false⟩, [39, 57, 17, 3, 39], ⟨137, false, (282293/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [40, 58, 18, 4, 68, 62], ⟨157, true, (3751/31250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [39, 0, 19, 16, 89, 24, 88], ⟨27, true, (33967/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [2, 30, 68, 69, 19, 80], ⟨236, true, (99951/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [3, 31, 69, 70, 73, 7], ⟨346, true, (30017/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [4, 32, 70, 71, 73, 61, 6], ⟨468, true, (131371/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [42, 29, 70, 72, 93, 92, 91], ⟨26, true, (119581/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [42, 18, 70, 73, 74, 25], ⟨356, true, (72311/500000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (72311/500000)⟩, ⟨26, true, (119581/1000000)⟩, ⟨468, true, (131371/1000000)⟩, ⟨346, true, (30017/200000)⟩, ⟨236, true, (99951/1000000)⟩, ⟨27, true, (33967/200000)⟩, ⟨157, true, (3751/31250)⟩, ⟨137, false, (282293/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [43, 19, 71, 74, 47, 36], ⟨146, false, (152863/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,9, true⟩, [44, 20, 72, 75, 47, 43], ⟨469, false, (80271/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [45, 21, 73, 76, 47, 64], ⟨156, false, (615153/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 38, 13, 68, 69, 65, 64], ⟨579, true, (12129/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [2, 63, 67, 14, 33, 16, 92], ⟨17, true, (126201/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [2, 40, 19, 11, 83, 82, 8], ⟨347, true, (5561/25000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 0,6, false⟩, [47, 66, 38, 12, 21, 18, 93], ⟨67, true, (62761/500000)⟩⟩, ⟨.polynomial 33, [12, 96, 87], ⟨25, true, (71167/200000)⟩⟩]
def state7 : List Endpoint := [⟨25, true, (71167/200000)⟩, ⟨67, true, (62761/500000)⟩, ⟨347, true, (5561/25000)⟩, ⟨17, true, (126201/1000000)⟩, ⟨579, true, (12129/100000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨469, false, (80271/125000)⟩, ⟨146, false, (152863/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 34, [9, 95, 87], ⟨28, true, (305581/1000000)⟩⟩, ⟨.polynomial 35, [99, 4, 74], ⟨14, true, (312201/1000000)⟩⟩, ⟨.polynomial 36, [14, 92, 13], ⟨234, true, (85759/250000)⟩⟩, ⟨.polynomial 37, [15, 27, 84], ⟨237, true, (145257/500000)⟩⟩, ⟨.polynomial 38, [94, 91, 14], ⟨248, true, (317371/1000000)⟩⟩, ⟨.polynomial 39, [93, 46, 9], ⟨259, true, (170209/500000)⟩⟩, ⟨.polynomial 0, [61, 8, 79], ⟨137, false, (559289/1000000)⟩⟩, ⟨.polynomial 40, [9, 85, 78], ⟨349, true, (10211/25000)⟩⟩]
def state8 : List Endpoint := [⟨349, true, (10211/25000)⟩, ⟨137, false, (559289/1000000)⟩, ⟨259, true, (170209/500000)⟩, ⟨248, true, (317371/1000000)⟩, ⟨237, true, (145257/500000)⟩, ⟨234, true, (85759/250000)⟩, ⟨14, true, (312201/1000000)⟩, ⟨28, true, (305581/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨349, true, (10211/25000)⟩, ⟨137, false, (559289/1000000)⟩, ⟨259, true, (170209/500000)⟩, ⟨248, true, (317371/1000000)⟩, ⟨237, true, (145257/500000)⟩, ⟨234, true, (85759/250000)⟩, ⟨14, true, (312201/1000000)⟩, ⟨28, true, (305581/1000000)⟩, ⟨25, true, (71167/200000)⟩, ⟨67, true, (62761/500000)⟩, ⟨347, true, (5561/25000)⟩, ⟨579, true, (12129/100000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨146, false, (152863/250000)⟩, ⟨356, true, (72311/500000)⟩, ⟨26, true, (119581/1000000)⟩, ⟨468, true, (131371/1000000)⟩, ⟨157, true, (3751/31250)⟩, ⟨127, true, (244001/1000000)⟩, ⟨478, true, (139947/1000000)⟩, ⟨467, true, (67113/500000)⟩, ⟨567, true, (25157/250000)⟩, ⟨56, true, (171661/500000)⟩, ⟨179, true, (24139/200000)⟩, ⟨169, true, (88043/500000)⟩, ⟨456, true, (35257/250000)⟩, ⟨357, true, (146267/1000000)⟩, ⟨13, true, (59523/500000)⟩, ⟨123, true, (32779/100000)⟩, ⟨137, true, (80733/250000)⟩, ⟨249, true, (183729/500000)⟩, ⟨247, true, (14833/100000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨49, false, (385114531663/500000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨34, false, (832690219191/1000000000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨245, true, (11307109781/62500000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 22, 24, 25, 26, 30, 31, 34, 35, 36, 38, 39, 40, 41, 43, 50, 59, 60, 61, 63, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 103, 104, 105, 106, 107, 108, 110, 111] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [26, 53, 11], ⟨359, true, (360557/1000000)⟩⟩, ⟨.polynomial 42, [58, 55, 25], ⟨139, true, (181043/500000)⟩⟩, ⟨.polynomial 43, [50, 21, 48], ⟨148, true, (325947/1000000)⟩⟩, ⟨.polynomial 44, [24, 14, 48], ⟨569, true, (157459/500000)⟩⟩, ⟨.polynomial 45, [76, 61, 31, 18, 38], ⟨36, true, (93349/1000000)⟩⟩, ⟨.polynomial 46, [33, 61, 9, 62, 6], ⟨236, true, (102813/1000000)⟩⟩, ⟨.polynomial 3, [66, 60, 6, 63, 38], ⟨346, true, (155791/1000000)⟩⟩, ⟨.polynomial 4, [65, 61, 6, 64, 39], ⟨356, true, (4657/31250)⟩⟩]
def state9 : List Endpoint := [⟨356, true, (4657/31250)⟩, ⟨346, true, (155791/1000000)⟩, ⟨236, true, (102813/1000000)⟩, ⟨36, true, (93349/1000000)⟩, ⟨569, true, (157459/500000)⟩, ⟨148, true, (325947/1000000)⟩, ⟨139, true, (181043/500000)⟩, ⟨359, true, (360557/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [81, 68, 14, 36, 45], ⟨13, true, (190777/1000000)⟩⟩, ⟨.polynomial 48, [0, 57, 15, 38, 44], ⟨17, true, (135541/1000000)⟩⟩, ⟨.polynomial 49, [1, 57, 78, 68, 42], ⟨15, true, (15629/125000)⟩⟩, ⟨.polynomial 9, [71, 58, 9, 63, 45], ⟨149, true, (125481/1000000)⟩⟩, ⟨.polynomial 13, [69, 43, 68, 77, 41, 76, 50], ⟨167, true, (148627/1000000)⟩⟩, ⟨.polynomial 14, [70, 43, 67, 78, 11, 77, 51], ⟨169, true, (185617/1000000)⟩⟩, ⟨.polynomial 50, [22, 43, 77, 5, 83, 42, 48], ⟨27, true, (37253/200000)⟩⟩, ⟨.polynomial 51, [81, 72, 40, 43, 79, 73, 50], ⟨256, true, (145867/1000000)⟩⟩]
def state10 : List Endpoint := [⟨256, true, (145867/1000000)⟩, ⟨27, true, (37253/200000)⟩, ⟨169, true, (185617/1000000)⟩, ⟨167, true, (148627/1000000)⟩, ⟨149, true, (125481/1000000)⟩, ⟨15, true, (15629/125000)⟩, ⟨17, true, (135541/1000000)⟩, ⟨13, true, (190777/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [82, 45, 67, 44, 79, 76, 50], ⟨247, true, (43801/250000)⟩⟩, ⟨.polynomial 53, [81, 46, 37, 45, 0, 74, 52], ⟨267, true, (5163/50000)⟩⟩, ⟨.polynomial 54, [2, 16, 14, 46, 20, 75, 52], ⟨269, true, (214313/1000000)⟩⟩, ⟨.polynomial 55, [11, 67, 40, 79, 75, 71, 32], ⟨357, true, (38983/250000)⟩⟩, ⟨.polynomial 56, [67, 30, 18, 71, 19, 68, 54], ⟨479, true, (100353/1000000)⟩⟩, ⟨.polynomial 57, [81, 88, 27, 76, 12, 37, 63], ⟨168, true, (142477/1000000)⟩⟩, ⟨.polynomial 58, [94, 45, 11, 75, 13, 33, 56], ⟨79, true, (135333/1000000)⟩⟩, ⟨.polynomial 59, [28, 46, 88, 76, 51, 2, 58], ⟨279, true, (14517/100000)⟩⟩]
def state11 : List Endpoint := [⟨279, true, (14517/100000)⟩, ⟨79, true, (135333/1000000)⟩, ⟨168, true, (142477/1000000)⟩, ⟨479, true, (100353/1000000)⟩, ⟨357, true, (38983/250000)⟩, ⟨269, true, (214313/1000000)⟩, ⟨267, true, (5163/50000)⟩, ⟨247, true, (43801/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [9, 93, 87], ⟨25, true, (74453/200000)⟩⟩, ⟨.polynomial 60, [20, 34, 81], ⟨37, true, (311871/1000000)⟩⟩, ⟨.polynomial 23, [96, 16, 74], ⟨14, true, (321541/1000000)⟩⟩, ⟨.polynomial 24, [21, 91, 20], ⟨234, true, (87901/250000)⟩⟩, ⟨.polynomial 61, [22, 10, 84], ⟨237, true, (299073/1000000)⟩⟩, ⟨.polynomial 62, [39, 82, 8], ⟨349, true, (415793/1000000)⟩⟩, ⟨.polynomial 27, [10, 83, 41], ⟨359, true, (185111/500000)⟩⟩, ⟨.polynomial 28, [88, 87, 18], ⟨137, true, (334627/1000000)⟩⟩]
def state12 : List Endpoint := [⟨137, true, (334627/1000000)⟩, ⟨359, true, (185111/500000)⟩, ⟨349, true, (415793/1000000)⟩, ⟨237, true, (299073/1000000)⟩, ⟨234, true, (87901/250000)⟩, ⟨14, true, (321541/1000000)⟩, ⟨37, true, (311871/1000000)⟩, ⟨25, true, (74453/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [89, 86, 18], ⟨139, true, (371617/1000000)⟩⟩, ⟨.polynomial 63, [50, 54, 20], ⟨156, true, (369287/1000000)⟩⟩, ⟨.polynomial 31, [6], ⟨123, true, (87901/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [79, 98, 104, 20, 26, 0, 69], ⟨137, false, (3471/6250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [77, 28, 58, 31, 104, 3, 83], ⟨169, true, (25277/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 17, 106, 11, 105, 4, 84], ⟨179, true, (15323/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [78, 93, 105, 33, 11, 98, 35], ⟨146, true, (390161/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [78, 18, 16, 109, 54, 103, 20], ⟨267, true, (11111/100000)⟩⟩]
def state13 : List Endpoint := [⟨267, true, (11111/100000)⟩, ⟨146, true, (390161/1000000)⟩, ⟨179, true, (15323/125000)⟩, ⟨169, true, (25277/125000)⟩, ⟨137, false, (3471/6250)⟩, ⟨123, true, (87901/250000)⟩, ⟨156, true, (369287/1000000)⟩, ⟨139, true, (371617/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨267, true, (11111/100000)⟩, ⟨146, true, (390161/1000000)⟩, ⟨179, true, (15323/125000)⟩, ⟨169, true, (25277/125000)⟩, ⟨137, false, (3471/6250)⟩, ⟨123, true, (87901/250000)⟩, ⟨156, true, (369287/1000000)⟩, ⟨137, true, (334627/1000000)⟩, ⟨359, true, (185111/500000)⟩, ⟨349, true, (415793/1000000)⟩, ⟨237, true, (299073/1000000)⟩, ⟨14, true, (321541/1000000)⟩, ⟨37, true, (311871/1000000)⟩, ⟨25, true, (74453/200000)⟩, ⟨279, true, (14517/100000)⟩, ⟨168, true, (142477/1000000)⟩, ⟨479, true, (100353/1000000)⟩, ⟨357, true, (38983/250000)⟩, ⟨247, true, (43801/250000)⟩, ⟨256, true, (145867/1000000)⟩, ⟨27, true, (37253/200000)⟩, ⟨167, true, (148627/1000000)⟩, ⟨149, true, (125481/1000000)⟩, ⟨13, true, (190777/1000000)⟩, ⟨356, true, (4657/31250)⟩, ⟨346, true, (155791/1000000)⟩, ⟨236, true, (102813/1000000)⟩, ⟨569, true, (157459/500000)⟩, ⟨148, true, (325947/1000000)⟩, ⟨248, true, (317371/1000000)⟩, ⟨28, true, (305581/1000000)⟩, ⟨347, true, (5561/25000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨157, true, (3751/31250)⟩, ⟨127, true, (244001/1000000)⟩, ⟨456, true, (35257/250000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨49, false, (385114531663/500000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 23, 24, 25, 27, 28, 31, 32, 33, 34, 36, 37, 43, 47, 50, 52, 57, 58, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [42, 25, 67, 26, 13, 74, 73], ⟨56, true, (360809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [43, 26, 68, 27, 21, 13, 73], ⟨67, true, (917/6250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [44, 27, 69, 28, 68, 19, 56], ⟨567, true, (25503/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [43, 36, 37, 69, 70, 38, 4], ⟨467, true, (141047/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [44, 37, 38, 70, 33, 57, 32], ⟨478, true, (152329/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [44, 56, 12, 36, 28, 16], ⟨17, true, (17911/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [45, 57, 13, 37, 11, 74], ⟨127, true, (63527/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [46, 58, 14, 38, 68, 62], ⟨157, true, (121707/1000000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (121707/1000000)⟩, ⟨127, true, (63527/250000)⟩, ⟨17, true, (17911/125000)⟩, ⟨478, true, (152329/1000000)⟩, ⟨467, true, (141047/1000000)⟩, ⟨567, true, (25503/250000)⟩, ⟨67, true, (917/6250)⟩, ⟨56, true, (360809/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [46, 14, 68, 32, 82, 31], ⟨36, true, (106153/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [47, 1, 16, 26, 85, 22, 84], ⟨27, true, (99849/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [14, 31, 69, 70, 15, 20], ⟨236, true, (108961/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [15, 32, 70, 71, 73, 39, 6], ⟨468, true, (17743/125000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 6, 0,2, false⟩, [49, 27, 70, 72, 88, 87, 42], ⟨26, true, (6169/50000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [49, 16, 70, 73, 76, 22], ⟨346, true, (15683/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [50, 17, 71, 74, 75, 22], ⟨356, true, (15039/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [51, 18, 72, 75, 54, 37], ⟨146, false, (152443/250000)⟩⟩]
def state15 : List Endpoint := [⟨146, false, (152443/250000)⟩, ⟨356, true, (15039/100000)⟩, ⟨346, true, (15683/100000)⟩, ⟨26, true, (6169/50000)⟩, ⟨468, true, (17743/125000)⟩, ⟨236, true, (108961/1000000)⟩, ⟨27, true, (99849/500000)⟩, ⟨36, true, (106153/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 37, 12, 67, 68, 66, 43], ⟨579, true, (63423/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [49, 38, 14, 9, 81, 80, 3], ⟨347, true, (225127/1000000)⟩⟩, ⟨.polynomial 33, [8, 89, 84], ⟨25, true, (192849/500000)⟩⟩, ⟨.polynomial 34, [6, 88, 84], ⟨28, true, (15469/50000)⟩⟩, ⟨.polynomial 64, [11, 18, 79], ⟨37, true, (345873/1000000)⟩⟩, ⟨.polynomial 35, [93, 15, 72], ⟨14, true, (41161/125000)⟩⟩, ⟨.polynomial 65, [11, 41, 7], ⟨235, true, (202609/500000)⟩⟩, ⟨.polynomial 37, [12, 23, 82], ⟨237, true, (313071/1000000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (313071/1000000)⟩, ⟨235, true, (202609/500000)⟩, ⟨14, true, (41161/125000)⟩, ⟨37, true, (345873/1000000)⟩, ⟨28, true, (15469/50000)⟩, ⟨25, true, (192849/500000)⟩, ⟨347, true, (225127/1000000)⟩, ⟨579, true, (63423/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 38, [91, 89, 12], ⟨248, true, (40993/125000)⟩⟩, ⟨.polynomial 66, [91, 18, 17], ⟨125, true, (93763/200000)⟩⟩, ⟨.polynomial 39, [92, 40, 9], ⟨259, true, (45627/125000)⟩⟩, ⟨.polynomial 40, [9, 83, 43], ⟨349, true, (5231/12500)⟩⟩, ⟨.polynomial 41, [45, 84, 11], ⟨359, true, (187889/500000)⟩⟩, ⟨.polynomial 42, [89, 86, 32], ⟨139, true, (48527/125000)⟩⟩, ⟨.polynomial 43, [81, 25, 79], ⟨148, true, (338329/1000000)⟩⟩, ⟨.polynomial 44, [28, 14, 79], ⟨569, true, (160929/500000)⟩⟩]
def state17 : List Endpoint := [⟨569, true, (160929/500000)⟩, ⟨148, true, (338329/1000000)⟩, ⟨139, true, (48527/125000)⟩, ⟨359, true, (187889/500000)⟩, ⟨349, true, (5231/12500)⟩, ⟨259, true, (45627/125000)⟩, ⟨125, true, (93763/200000)⟩, ⟨248, true, (40993/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨569, true, (160929/500000)⟩, ⟨148, true, (338329/1000000)⟩, ⟨139, true, (48527/125000)⟩, ⟨359, true, (187889/500000)⟩, ⟨349, true, (5231/12500)⟩, ⟨259, true, (45627/125000)⟩, ⟨125, true, (93763/200000)⟩, ⟨248, true, (40993/125000)⟩, ⟨237, true, (313071/1000000)⟩, ⟨235, true, (202609/500000)⟩, ⟨14, true, (41161/125000)⟩, ⟨37, true, (345873/1000000)⟩, ⟨28, true, (15469/50000)⟩, ⟨25, true, (192849/500000)⟩, ⟨347, true, (225127/1000000)⟩, ⟨579, true, (63423/500000)⟩, ⟨356, true, (15039/100000)⟩, ⟨157, true, (121707/1000000)⟩, ⟨127, true, (63527/250000)⟩, ⟨467, true, (141047/1000000)⟩, ⟨567, true, (25503/250000)⟩, ⟨67, true, (917/6250)⟩, ⟨56, true, (360809/1000000)⟩, ⟨179, true, (15323/125000)⟩, ⟨137, false, (3471/6250)⟩, ⟨123, true, (87901/250000)⟩, ⟨137, true, (334627/1000000)⟩, ⟨247, true, (43801/250000)⟩, ⟨13, true, (190777/1000000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨456, true, (35257/250000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨49, false, (385114531663/500000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 24, 25, 28, 29, 30, 31, 34, 36, 37, 39, 50, 55, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [69, 55, 28, 16, 33], ⟨36, true, (2129/20000)⟩⟩, ⟨.polynomial 46, [26, 55, 9, 56, 25], ⟨236, true, (22261/200000)⟩⟩, ⟨.polynomial 3, [60, 54, 6, 57, 33], ⟨346, true, (15721/100000)⟩⟩, ⟨.polynomial 4, [59, 55, 6, 58, 34], ⟨356, true, (6047/40000)⟩⟩, ⟨.polynomial 67, [17, 63, 72, 13, 44], ⟨245, true, (36753/200000)⟩⟩, ⟨.polynomial 47, [75, 63, 15, 30, 41], ⟨13, true, (3221/15625)⟩⟩, ⟨.polynomial 48, [0, 52, 16, 32, 40], ⟨17, true, (29577/200000)⟩⟩, ⟨.polynomial 9, [65, 52, 9, 57, 40], ⟨149, true, (129219/1000000)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (129219/1000000)⟩, ⟨17, true, (29577/200000)⟩, ⟨13, true, (3221/15625)⟩, ⟨245, true, (36753/200000)⟩, ⟨356, true, (6047/40000)⟩, ⟨346, true, (15721/100000)⟩, ⟨236, true, (22261/200000)⟩, ⟨36, true, (2129/20000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 68, [53, 19, 10, 74, 11, 1, 41], ⟨79, true, (141399/1000000)⟩⟩, ⟨.polynomial 13, [64, 36, 63, 72, 35, 71, 46], ⟨167, true, (154151/1000000)⟩⟩, ⟨.polynomial 50, [23, 36, 71, 4, 76, 35, 43], ⟨27, true, (206587/1000000)⟩⟩, ⟨.polynomial 69, [71, 5, 75, 36, 23, 66, 43], ⟨26, true, (123921/1000000)⟩⟩, ⟨.polynomial 51, [7, 67, 42, 37, 74, 68, 46], ⟨256, true, (15001/100000)⟩⟩, ⟨.polynomial 52, [8, 39, 62, 38, 74, 71, 46], ⟨247, true, (90619/500000)⟩⟩, ⟨.polynomial 53, [76, 40, 33, 39, 0, 69, 48], ⟨267, true, (5577/50000)⟩⟩, ⟨.polynomial 54, [2, 17, 15, 40, 20, 70, 48], ⟨269, true, (117231/500000)⟩⟩]
def state19 : List Endpoint := [⟨269, true, (117231/500000)⟩, ⟨267, true, (5577/50000)⟩, ⟨247, true, (90619/500000)⟩, ⟨256, true, (15001/100000)⟩, ⟨26, true, (123921/1000000)⟩, ⟨27, true, (206587/1000000)⟩, ⟨167, true, (154151/1000000)⟩, ⟨79, true, (141399/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 18, [25, 62, 77, 74, 24, 66, 52], ⟨357, true, (80851/500000)⟩⟩, ⟨.polynomial 56, [62, 31, 19, 66, 20, 63, 50], ⟨479, true, (105029/1000000)⟩⟩, ⟨.polynomial 70, [27, 41, 24, 69, 43, 33, 51], ⟨279, true, (157419/1000000)⟩⟩, ⟨.polynomial 22, [8, 85, 80], ⟨25, true, (392587/1000000)⟩⟩, ⟨.polynomial 60, [19, 41, 74], ⟨37, true, (34617/100000)⟩⟩, ⟨.polynomial 23, [88, 14, 67], ⟨14, true, (66777/200000)⟩⟩, ⟨.polynomial 24, [20, 84, 19], ⟨234, true, (72303/200000)⟩⟩, ⟨.polynomial 61, [21, 8, 77], ⟨237, true, (63169/200000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (63169/200000)⟩, ⟨234, true, (72303/200000)⟩, ⟨14, true, (66777/200000)⟩, ⟨37, true, (34617/100000)⟩, ⟨25, true, (392587/1000000)⟩, ⟨279, true, (157419/1000000)⟩, ⟨479, true, (105029/1000000)⟩, ⟨357, true, (80851/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [38, 75, 6], ⟨349, true, (105789/250000)⟩⟩, ⟨.polynomial 27, [8, 76, 40], ⟨359, true, (95387/250000)⟩⟩, ⟨.polynomial 28, [81, 80, 16], ⟨137, true, (340151/1000000)⟩⟩, ⟨.polynomial 63, [44, 47, 17], ⟨156, true, (37787/100000)⟩⟩, ⟨.polynomial 31, [5], ⟨123, true, (72303/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [71, 90, 95, 18, 23, 0, 62], ⟨137, false, (551829/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [71, 90, 94, 18, 98, 25, 78], ⟨456, true, (17691/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [71, 27, 53, 30, 96, 33, 76], ⟨169, true, (214617/1000000)⟩⟩]
def state21 : List Endpoint := [⟨169, true, (214617/1000000)⟩, ⟨456, true, (17691/125000)⟩, ⟨137, false, (551829/1000000)⟩, ⟨123, true, (72303/200000)⟩, ⟨156, true, (37787/100000)⟩, ⟨137, true, (340151/1000000)⟩, ⟨359, true, (95387/250000)⟩, ⟨349, true, (105789/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [72, 15, 98, 11, 97, 34, 77], ⟨179, true, (124347/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [72, 86, 97, 32, 11, 91, 34], ⟨146, true, (400379/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [72, 16, 25, 101, 22, 96, 18], ⟨267, true, (14287/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [72, 32, 97, 33, 15, 104, 103], ⟨56, true, (365933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [73, 33, 98, 34, 25, 15, 103], ⟨67, true, (39189/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [74, 34, 99, 35, 98, 20, 86], ⟨567, true, (102839/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [73, 55, 56, 99, 100, 7, 4], ⟨467, true, (28591/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [74, 56, 57, 100, 46, 87, 40], ⟨478, true, (38941/250000)⟩⟩]
def state22 : List Endpoint := [⟨478, true, (38941/250000)⟩, ⟨467, true, (28591/200000)⟩, ⟨567, true, (102839/1000000)⟩, ⟨67, true, (39189/250000)⟩, ⟨56, true, (365933/1000000)⟩, ⟨267, true, (14287/125000)⟩, ⟨146, true, (400379/1000000)⟩, ⟨179, true, (124347/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨478, true, (38941/250000)⟩, ⟨467, true, (28591/200000)⟩, ⟨567, true, (102839/1000000)⟩, ⟨67, true, (39189/250000)⟩, ⟨56, true, (365933/1000000)⟩, ⟨267, true, (14287/125000)⟩, ⟨179, true, (124347/1000000)⟩, ⟨169, true, (214617/1000000)⟩, ⟨456, true, (17691/125000)⟩, ⟨137, false, (551829/1000000)⟩, ⟨123, true, (72303/200000)⟩, ⟨156, true, (37787/100000)⟩, ⟨137, true, (340151/1000000)⟩, ⟨359, true, (95387/250000)⟩, ⟨349, true, (105789/250000)⟩, ⟨237, true, (63169/200000)⟩, ⟨14, true, (66777/200000)⟩, ⟨25, true, (392587/1000000)⟩, ⟨279, true, (157419/1000000)⟩, ⟨479, true, (105029/1000000)⟩, ⟨357, true, (80851/500000)⟩, ⟨247, true, (90619/500000)⟩, ⟨256, true, (15001/100000)⟩, ⟨167, true, (154151/1000000)⟩, ⟨149, true, (129219/1000000)⟩, ⟨13, true, (3221/15625)⟩, ⟨356, true, (6047/40000)⟩, ⟨569, true, (160929/500000)⟩, ⟨148, true, (338329/1000000)⟩, ⟨347, true, (225127/1000000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨49, false, (385114531663/500000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 26, 27, 30, 32, 34, 36, 40, 41, 54, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [34, 46, 12, 29, 25, 16], ⟨17, true, (18969/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [35, 47, 13, 30, 11, 64], ⟨127, true, (258739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [36, 48, 14, 31, 58, 52], ⟨157, true, (61249/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,2, false⟩, [36, 14, 58, 29, 74, 20, 73], ⟨26, true, (124811/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [37, 15, 59, 30, 73, 29], ⟨36, true, (54637/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [38, 2, 17, 25, 76, 22, 75], ⟨27, true, (26169/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [15, 29, 60, 61, 16, 21], ⟨236, true, (22831/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [16, 30, 61, 62, 64, 35, 7], ⟨468, true, (144923/1000000)⟩⟩]
def state23 : List Endpoint := [⟨468, true, (144923/1000000)⟩, ⟨236, true, (22831/200000)⟩, ⟨27, true, (26169/125000)⟩, ⟨36, true, (54637/500000)⟩, ⟨26, true, (124811/1000000)⟩, ⟨157, true, (61249/500000)⟩, ⟨127, true, (258739/1000000)⟩, ⟨17, true, (18969/125000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [39, 15, 60, 63, 66, 22], ⟨346, true, (157871/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [40, 16, 61, 64, 65, 22], ⟨356, true, (151991/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [41, 17, 62, 65, 44, 34], ⟨146, false, (152311/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 34, 12, 57, 58, 56, 38], ⟨579, true, (63967/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [42, 35, 14, 9, 71, 70, 3], ⟨347, true, (113071/500000)⟩⟩, ⟨.polynomial 33, [7, 79, 74], ⟨25, true, (49419/125000)⟩⟩, ⟨.polynomial 34, [10, 78, 74], ⟨28, true, (310811/1000000)⟩⟩, ⟨.polynomial 64, [10, 18, 69], ⟨37, true, (35903/100000)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (35903/100000)⟩, ⟨28, true, (310811/1000000)⟩, ⟨25, true, (49419/125000)⟩, ⟨347, true, (113071/500000)⟩, ⟨579, true, (63967/500000)⟩, ⟨146, false, (152311/250000)⟩, ⟨356, true, (151991/1000000)⟩, ⟨346, true, (157871/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 35, [83, 15, 62], ⟨14, true, (42219/125000)⟩⟩, ⟨.polynomial 65, [10, 39, 7], ⟨235, true, (104039/250000)⟩⟩, ⟨.polynomial 37, [11, 23, 72], ⟨237, true, (321451/1000000)⟩⟩, ⟨.polynomial 38, [81, 79, 11], ⟨248, true, (330923/1000000)⟩⟩, ⟨.polynomial 66, [81, 18, 17], ⟨125, true, (474237/1000000)⟩⟩, ⟨.polynomial 39, [82, 39, 9], ⟨259, true, (378353/1000000)⟩⟩, ⟨.polynomial 40, [9, 73, 41], ⟨349, true, (424171/1000000)⟩⟩, ⟨.polynomial 41, [43, 74, 11], ⟨359, true, (95659/250000)⟩⟩]
def state25 : List Endpoint := [⟨359, true, (95659/250000)⟩, ⟨349, true, (424171/1000000)⟩, ⟨259, true, (378353/1000000)⟩, ⟨125, true, (474237/1000000)⟩, ⟨248, true, (330923/1000000)⟩, ⟨237, true, (321451/1000000)⟩, ⟨235, true, (104039/250000)⟩, ⟨14, true, (42219/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 42, [79, 76, 31], ⟨139, true, (400617/1000000)⟩⟩, ⟨.polynomial 43, [71, 25, 69], ⟨148, true, (85441/250000)⟩⟩, ⟨.polynomial 44, [28, 14, 69], ⟨569, true, (323773/1000000)⟩⟩, ⟨.polynomial 45, [96, 82, 52, 17, 60], ⟨36, true, (54733/500000)⟩⟩, ⟨.polynomial 46, [38, 82, 9, 83, 37], ⟨236, true, (1151/10000)⟩⟩, ⟨.polynomial 3, [87, 81, 6, 84, 60], ⟨346, true, (79007/500000)⟩⟩, ⟨.polynomial 4, [86, 82, 6, 85, 61], ⟨356, true, (9509/62500)⟩⟩, ⟨.polynomial 67, [17, 90, 99, 13, 71], ⟨245, true, (94309/500000)⟩⟩]
def state26 : List Endpoint := [⟨245, true, (94309/500000)⟩, ⟨356, true, (9509/62500)⟩, ⟨346, true, (79007/500000)⟩, ⟨236, true, (1151/10000)⟩, ⟨36, true, (54733/500000)⟩, ⟨569, true, (323773/1000000)⟩, ⟨148, true, (85441/250000)⟩, ⟨139, true, (400617/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨245, true, (94309/500000)⟩, ⟨356, true, (9509/62500)⟩, ⟨346, true, (79007/500000)⟩, ⟨236, true, (1151/10000)⟩, ⟨36, true, (54733/500000)⟩, ⟨569, true, (323773/1000000)⟩, ⟨148, true, (85441/250000)⟩, ⟨139, true, (400617/1000000)⟩, ⟨359, true, (95659/250000)⟩, ⟨259, true, (378353/1000000)⟩, ⟨125, true, (474237/1000000)⟩, ⟨248, true, (330923/1000000)⟩, ⟨237, true, (321451/1000000)⟩, ⟨235, true, (104039/250000)⟩, ⟨14, true, (42219/125000)⟩, ⟨37, true, (35903/100000)⟩, ⟨28, true, (310811/1000000)⟩, ⟨25, true, (49419/125000)⟩, ⟨347, true, (113071/500000)⟩, ⟨579, true, (63967/500000)⟩, ⟨157, true, (61249/500000)⟩, ⟨127, true, (258739/1000000)⟩, ⟨467, true, (28591/200000)⟩, ⟨567, true, (102839/1000000)⟩, ⟨67, true, (39189/250000)⟩, ⟨56, true, (365933/1000000)⟩, ⟨179, true, (124347/1000000)⟩, ⟨456, true, (17691/125000)⟩, ⟨123, true, (72303/200000)⟩, ⟨137, true, (340151/1000000)⟩, ⟨247, true, (90619/500000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨49, false, (385114531663/500000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 29, 30, 33, 34, 35, 36, 38, 40, 42, 44, 53, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 47, [71, 59, 14, 28, 37], ⟨13, true, (213373/1000000)⟩⟩, ⟨.polynomial 48, [0, 48, 15, 30, 36], ⟨17, true, (6161/40000)⟩⟩, ⟨.polynomial 9, [61, 48, 9, 53, 36], ⟨149, true, (8187/62500)⟩⟩, ⟨.polynomial 68, [49, 18, 10, 70, 11, 1, 37], ⟨79, true, (147953/1000000)⟩⟩, ⟨.polynomial 13, [60, 34, 59, 68, 33, 67, 42], ⟨167, true, (77903/500000)⟩⟩, ⟨.polynomial 50, [22, 34, 67, 4, 72, 33, 39], ⟨27, true, (214589/1000000)⟩⟩, ⟨.polynomial 69, [67, 5, 71, 34, 22, 62, 39], ⟨26, true, (5063/40000)⟩⟩, ⟨.polynomial 51, [7, 63, 34, 35, 70, 64, 42], ⟨256, true, (15233/100000)⟩⟩]
def state27 : List Endpoint := [⟨256, true, (15233/100000)⟩, ⟨26, true, (5063/40000)⟩, ⟨27, true, (214589/1000000)⟩, ⟨167, true, (77903/500000)⟩, ⟨79, true, (147953/1000000)⟩, ⟨149, true, (8187/62500)⟩, ⟨17, true, (6161/40000)⟩, ⟨13, true, (213373/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 52, [8, 37, 58, 36, 70, 67, 42], ⟨247, true, (92667/500000)⟩⟩, ⟨.polynomial 53, [72, 38, 31, 37, 0, 65, 44], ⟨267, true, (2299/20000)⟩⟩, ⟨.polynomial 54, [2, 17, 15, 38, 19, 66, 44], ⟨269, true, (30437/125000)⟩⟩, ⟨.polynomial 18, [24, 58, 73, 70, 23, 62, 48], ⟨357, true, (32813/200000)⟩⟩, ⟨.polynomial 56, [58, 30, 19, 62, 20, 59, 46], ⟨479, true, (53591/500000)⟩⟩, ⟨.polynomial 70, [26, 39, 23, 65, 41, 32, 47], ⟨279, true, (20281/125000)⟩⟩, ⟨.polynomial 22, [8, 81, 76], ⟨25, true, (400589/1000000)⟩⟩, ⟨.polynomial 71, [8, 80, 76], ⟨28, true, (12503/40000)⟩⟩]
def state28 : List Endpoint := [⟨28, true, (12503/40000)⟩, ⟨25, true, (400589/1000000)⟩, ⟨279, true, (20281/125000)⟩, ⟨479, true, (53591/500000)⟩, ⟨357, true, (32813/200000)⟩, ⟨269, true, (30437/125000)⟩, ⟨267, true, (2299/20000)⟩, ⟨247, true, (92667/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 60, [20, 40, 71], ⟨37, true, (179611/500000)⟩⟩, ⟨.polynomial 23, [85, 15, 64], ⟨14, true, (13601/40000)⟩⟩, ⟨.polynomial 24, [21, 81, 20], ⟨234, true, (183057/500000)⟩⟩, ⟨.polynomial 61, [22, 9, 74], ⟨237, true, (6461/20000)⟩⟩, ⟨.polynomial 62, [38, 72, 7], ⟨349, true, (106581/250000)⟩⟩, ⟨.polynomial 27, [9, 73, 40], ⟨359, true, (384999/1000000)⟩⟩, ⟨.polynomial 28, [78, 77, 17], ⟨137, true, (170903/500000)⟩⟩, ⟨.polynomial 63, [43, 46, 18], ⟨156, true, (381143/1000000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (381143/1000000)⟩, ⟨137, true, (170903/500000)⟩, ⟨359, true, (384999/1000000)⟩, ⟨349, true, (106581/250000)⟩, ⟨237, true, (6461/20000)⟩, ⟨234, true, (183057/500000)⟩, ⟨14, true, (13601/40000)⟩, ⟨37, true, (179611/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 31, [5], ⟨123, true, (183057/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [68, 87, 92, 19, 24, 0, 59], ⟨137, false, (550177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [68, 87, 91, 19, 95, 26, 75], ⟨456, true, (142379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 28, 52, 31, 93, 34, 73], ⟨169, true, (110763/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [68, 82, 93, 32, 10, 87, 34], ⟨146, true, (404847/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [68, 16, 25, 97, 22, 92, 18], ⟨267, true, (115843/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [68, 32, 93, 33, 15, 100, 99], ⟨56, true, (368021/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [69, 33, 94, 34, 25, 14, 99], ⟨67, true, (160713/1000000)⟩⟩]
def state30 : List Endpoint := [⟨67, true, (160713/1000000)⟩, ⟨56, true, (368021/1000000)⟩, ⟨267, true, (115843/1000000)⟩, ⟨146, true, (404847/1000000)⟩, ⟨169, true, (110763/500000)⟩, ⟨456, true, (142379/1000000)⟩, ⟨137, false, (550177/1000000)⟩, ⟨123, true, (183057/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [70, 34, 95, 35, 94, 20, 82], ⟨567, true, (103177/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [69, 53, 54, 95, 96, 6, 4], ⟨467, true, (28801/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [70, 54, 55, 96, 45, 83, 40], ⟨478, true, (156827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [70, 82, 12, 53, 34, 17], ⟨17, true, (4861/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [71, 83, 13, 54, 11, 100], ⟨127, true, (2603/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [72, 84, 14, 55, 94, 88], ⟨157, true, (24547/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 0,3, false⟩, [72, 14, 94, 39, 108, 37], ⟨36, true, (55379/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [13, 34, 94, 95, 14, 19], ⟨236, true, (116493/1000000)⟩⟩]
def state31 : List Endpoint := [⟨236, true, (116493/1000000)⟩, ⟨36, true, (55379/500000)⟩, ⟨157, true, (24547/200000)⟩, ⟨127, true, (2603/10000)⟩, ⟨17, true, (4861/31250)⟩, ⟨478, true, (156827/1000000)⟩, ⟨467, true, (28801/200000)⟩, ⟨567, true, (103177/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨236, true, (116493/1000000)⟩, ⟨36, true, (55379/500000)⟩, ⟨157, true, (24547/200000)⟩, ⟨127, true, (2603/10000)⟩, ⟨17, true, (4861/31250)⟩, ⟨478, true, (156827/1000000)⟩, ⟨467, true, (28801/200000)⟩, ⟨567, true, (103177/1000000)⟩, ⟨67, true, (160713/1000000)⟩, ⟨56, true, (368021/1000000)⟩, ⟨267, true, (115843/1000000)⟩, ⟨169, true, (110763/500000)⟩, ⟨456, true, (142379/1000000)⟩, ⟨137, false, (550177/1000000)⟩, ⟨123, true, (183057/500000)⟩, ⟨137, true, (170903/500000)⟩, ⟨359, true, (384999/1000000)⟩, ⟨349, true, (106581/250000)⟩, ⟨28, true, (12503/40000)⟩, ⟨25, true, (400589/1000000)⟩, ⟨279, true, (20281/125000)⟩, ⟨479, true, (53591/500000)⟩, ⟨357, true, (32813/200000)⟩, ⟨247, true, (92667/500000)⟩, ⟨256, true, (15233/100000)⟩, ⟨167, true, (77903/500000)⟩, ⟨149, true, (8187/62500)⟩, ⟨13, true, (213373/1000000)⟩, ⟨569, true, (323773/1000000)⟩, ⟨148, true, (85441/250000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨49, false, (385114531663/500000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 24, 25, 26, 27, 28, 31, 32, 35, 37, 39, 45, 46, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [13, 25, 54, 55, 57, 29, 5], ⟨468, true, (145839/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [32, 12, 53, 56, 59, 18], ⟨346, true, (79159/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [33, 13, 54, 57, 58, 18], ⟨356, true, (76239/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [34, 14, 55, 58, 37, 29], ⟨146, false, (608993/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 29, 10, 50, 51, 49, 32], ⟨579, true, (128241/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [35, 30, 12, 7, 64, 63, 3], ⟨347, true, (226557/1000000)⟩⟩, ⟨.polynomial 64, [7, 14, 60], ⟨37, true, (364471/1000000)⟩⟩, ⟨.polynomial 35, [74, 11, 53], ⟨14, true, (21347/62500)⟩⟩]
def state32 : List Endpoint := [⟨14, true, (21347/62500)⟩, ⟨37, true, (364471/1000000)⟩, ⟨347, true, (226557/1000000)⟩, ⟨579, true, (128241/1000000)⟩, ⟨146, false, (608993/1000000)⟩, ⟨356, true, (76239/500000)⟩, ⟨346, true, (79159/500000)⟩, ⟨468, true, (145839/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 65, [8, 32, 5], ⟨235, true, (421301/1000000)⟩⟩, ⟨.polynomial 37, [9, 19, 63], ⟨237, true, (40667/125000)⟩⟩, ⟨.polynomial 38, [72, 70, 9], ⟨248, true, (331839/1000000)⟩⟩, ⟨.polynomial 39, [72, 31, 6], ⟨259, true, (383489/1000000)⟩⟩, ⟨.polynomial 40, [6, 63, 33], ⟨349, true, (426739/1000000)⟩⟩, ⟨.polynomial 41, [35, 64, 8], ⟨359, true, (192653/500000)⟩⟩, ⟨.polynomial 42, [69, 66, 25], ⟨139, true, (203763/500000)⟩⟩, ⟨.polynomial 43, [61, 20, 59], ⟨148, true, (342827/1000000)⟩⟩]
def state33 : List Endpoint := [⟨148, true, (342827/1000000)⟩, ⟨139, true, (203763/500000)⟩, ⟨359, true, (192653/500000)⟩, ⟨349, true, (426739/1000000)⟩, ⟨259, true, (383489/1000000)⟩, ⟨248, true, (331839/1000000)⟩, ⟨237, true, (40667/125000)⟩, ⟨235, true, (421301/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 44, [23, 11, 59], ⟨569, true, (162209/500000)⟩⟩, ⟨.polynomial 45, [86, 72, 44, 14, 50], ⟨36, true, (110839/1000000)⟩⟩, ⟨.polynomial 46, [32, 72, 8, 73, 31], ⟨236, true, (1461/12500)⟩⟩, ⟨.polynomial 3, [77, 71, 6, 74, 50], ⟨346, true, (158377/1000000)⟩⟩, ⟨.polynomial 4, [76, 72, 6, 75, 51], ⟨356, true, (76261/500000)⟩⟩, ⟨.polynomial 67, [40, 80, 89, 12, 61], ⟨245, true, (190999/1000000)⟩⟩, ⟨.polynomial 47, [92, 80, 14, 36, 58], ⟨13, true, (10837/50000)⟩⟩, ⟨.polynomial 48, [0, 69, 15, 38, 57], ⟨17, true, (156507/1000000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (156507/1000000)⟩, ⟨13, true, (10837/50000)⟩, ⟨245, true, (190999/1000000)⟩, ⟨356, true, (76261/500000)⟩, ⟨346, true, (158377/1000000)⟩, ⟨236, true, (1461/12500)⟩, ⟨36, true, (110839/1000000)⟩, ⟨569, true, (162209/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 9, [82, 69, 9, 74, 57], ⟨149, true, (131981/1000000)⟩⟩, ⟨.polynomial 68, [70, 18, 10, 91, 11, 1, 58], ⟨79, true, (75413/500000)⟩⟩, ⟨.polynomial 13, [81, 49, 80, 89, 41, 88, 63], ⟨167, true, (15663/100000)⟩⟩, ⟨.polynomial 50, [46, 42, 88, 4, 93, 41, 60], ⟨27, true, (109113/500000)⟩⟩, ⟨.polynomial 69, [88, 5, 92, 42, 46, 83, 60], ⟨26, true, (63983/500000)⟩⟩, ⟨.polynomial 51, [7, 84, 41, 43, 91, 85, 63], ⟨256, true, (38421/250000)⟩⟩, ⟨.polynomial 52, [8, 45, 79, 44, 91, 88, 63], ⟨247, true, (46777/250000)⟩⟩, ⟨.polynomial 53, [93, 46, 37, 45, 0, 86, 65], ⟨267, true, (58253/500000)⟩⟩]
def state35 : List Endpoint := [⟨267, true, (58253/500000)⟩, ⟨247, true, (46777/250000)⟩, ⟨256, true, (38421/250000)⟩, ⟨26, true, (63983/500000)⟩, ⟨27, true, (109113/500000)⟩, ⟨167, true, (15663/100000)⟩, ⟨79, true, (75413/500000)⟩, ⟨149, true, (131981/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨267, true, (58253/500000)⟩, ⟨247, true, (46777/250000)⟩, ⟨256, true, (38421/250000)⟩, ⟨26, true, (63983/500000)⟩, ⟨27, true, (109113/500000)⟩, ⟨167, true, (15663/100000)⟩, ⟨79, true, (75413/500000)⟩, ⟨149, true, (131981/1000000)⟩, ⟨17, true, (156507/1000000)⟩, ⟨13, true, (10837/50000)⟩, ⟨245, true, (190999/1000000)⟩, ⟨356, true, (76261/500000)⟩, ⟨346, true, (158377/1000000)⟩, ⟨236, true, (1461/12500)⟩, ⟨36, true, (110839/1000000)⟩, ⟨569, true, (162209/500000)⟩, ⟨148, true, (342827/1000000)⟩, ⟨139, true, (203763/500000)⟩, ⟨359, true, (192653/500000)⟩, ⟨259, true, (383489/1000000)⟩, ⟨248, true, (331839/1000000)⟩, ⟨237, true, (40667/125000)⟩, ⟨235, true, (421301/1000000)⟩, ⟨347, true, (226557/1000000)⟩, ⟨579, true, (128241/1000000)⟩, ⟨157, true, (24547/200000)⟩, ⟨127, true, (2603/10000)⟩, ⟨67, true, (160713/1000000)⟩, ⟨56, true, (368021/1000000)⟩, ⟨123, true, (183057/500000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨49, false, (385114531663/500000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 34, 35, 40, 41, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 54, [2, 17, 15, 29, 19, 55, 33], ⟨269, true, (247843/1000000)⟩⟩, ⟨.polynomial 18, [23, 47, 62, 59, 22, 51, 37], ⟨357, true, (165169/1000000)⟩⟩, ⟨.polynomial 56, [47, 25, 19, 51, 20, 48, 35], ⟨479, true, (108243/1000000)⟩⟩, ⟨.polynomial 22, [7, 69, 64], ⟨25, true, (202113/500000)⟩⟩, ⟨.polynomial 71, [7, 68, 64], ⟨28, true, (156983/500000)⟩⟩, ⟨.polynomial 60, [19, 32, 59], ⟨37, true, (45569/125000)⟩⟩, ⟨.polynomial 23, [73, 14, 52], ⟨14, true, (342507/1000000)⟩⟩, ⟨.polynomial 24, [20, 69, 19], ⟨234, true, (368257/1000000)⟩⟩]
def state36 : List Endpoint := [⟨234, true, (368257/1000000)⟩, ⟨14, true, (342507/1000000)⟩, ⟨37, true, (45569/125000)⟩, ⟨28, true, (156983/500000)⟩, ⟨25, true, (202113/500000)⟩, ⟨479, true, (108243/1000000)⟩, ⟨357, true, (165169/1000000)⟩, ⟨269, true, (247843/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 61, [21, 8, 62], ⟨237, true, (163193/500000)⟩⟩, ⟨.polynomial 62, [32, 60, 6], ⟨349, true, (2139/5000)⟩⟩, ⟨.polynomial 27, [8, 61, 34], ⟨359, true, (38641/100000)⟩⟩, ⟨.polynomial 28, [66, 65, 16], ⟨137, true, (34263/100000)⟩⟩, ⟨.polynomial 31, [4], ⟨123, true, (368257/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [55, 74, 79, 17, 22, 0, 46], ⟨137, false, (549407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [55, 74, 78, 17, 82, 24, 62], ⟨456, true, (142797/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [55, 26, 43, 29, 80, 32, 60], ⟨169, true, (112581/500000)⟩⟩]
def state37 : List Endpoint := [⟨169, true, (112581/500000)⟩, ⟨456, true, (142797/1000000)⟩, ⟨137, false, (549407/1000000)⟩, ⟨123, true, (368257/1000000)⟩, ⟨137, true, (34263/100000)⟩, ⟨359, true, (38641/100000)⟩, ⟨349, true, (2139/5000)⟩, ⟨237, true, (163193/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [55, 69, 80, 30, 9, 74, 32], ⟨146, true, (203287/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 2,6, false⟩, [55, 14, 23, 84, 20, 79, 16], ⟨267, true, (11661/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [55, 30, 80, 31, 14, 87, 86], ⟨56, true, (23061/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 31, 81, 32, 23, 13, 86], ⟨67, true, (2538/15625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [57, 32, 82, 33, 81, 18, 69], ⟨567, true, (20667/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [56, 46, 47, 82, 83, 6, 4], ⟨467, true, (36107/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [57, 47, 48, 83, 42, 70, 38], ⟨478, true, (78577/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [57, 69, 11, 46, 32, 16], ⟨17, true, (78601/500000)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (78601/500000)⟩, ⟨478, true, (78577/500000)⟩, ⟨467, true, (36107/250000)⟩, ⟨567, true, (20667/200000)⟩, ⟨67, true, (2538/15625)⟩, ⟨56, true, (23061/62500)⟩, ⟨267, true, (11661/100000)⟩, ⟨146, true, (203287/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [58, 70, 12, 47, 11, 87], ⟨127, true, (261061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [59, 71, 13, 48, 81, 75], ⟨157, true, (122853/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [12, 31, 80, 81, 13, 17], ⟨236, true, (7349/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [13, 32, 81, 82, 84, 43, 4], ⟨468, true, (36537/250000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [59, 12, 80, 83, 86, 18], ⟨346, true, (158527/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [60, 13, 81, 84, 85, 18], ⟨356, true, (76339/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [61, 14, 82, 85, 64, 37], ⟨146, false, (304427/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 36, 9, 77, 78, 76, 46], ⟨579, true, (32087/250000)⟩⟩]
def state39 : List Endpoint := [⟨579, true, (32087/250000)⟩, ⟨146, false, (304427/500000)⟩, ⟨356, true, (76339/500000)⟩, ⟨346, true, (158527/1000000)⟩, ⟨468, true, (36537/250000)⟩, ⟨236, true, (7349/62500)⟩, ⟨157, true, (122853/1000000)⟩, ⟨127, true, (261061/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨579, true, (32087/250000)⟩, ⟨356, true, (76339/500000)⟩, ⟨346, true, (158527/1000000)⟩, ⟨468, true, (36537/250000)⟩, ⟨236, true, (7349/62500)⟩, ⟨157, true, (122853/1000000)⟩, ⟨127, true, (261061/1000000)⟩, ⟨17, true, (78601/500000)⟩, ⟨478, true, (78577/500000)⟩, ⟨467, true, (36107/250000)⟩, ⟨567, true, (20667/200000)⟩, ⟨67, true, (2538/15625)⟩, ⟨56, true, (23061/62500)⟩, ⟨267, true, (11661/100000)⟩, ⟨169, true, (112581/500000)⟩, ⟨456, true, (142797/1000000)⟩, ⟨137, false, (549407/1000000)⟩, ⟨123, true, (368257/1000000)⟩, ⟨137, true, (34263/100000)⟩, ⟨28, true, (156983/500000)⟩, ⟨25, true, (202113/500000)⟩, ⟨479, true, (108243/1000000)⟩, ⟨357, true, (165169/1000000)⟩, ⟨247, true, (46777/250000)⟩, ⟨256, true, (38421/250000)⟩, ⟨167, true, (15663/100000)⟩, ⟨13, true, (10837/50000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 27, 28, 29, 30, 33, 34, 37, 41, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [27, 25, 10, 5, 55, 54, 2], ⟨347, true, (3543/15625)⟩⟩, ⟨.polynomial 35, [64, 8, 43], ⟨14, true, (171601/500000)⟩⟩, ⟨.polynomial 65, [6, 26, 3], ⟨235, true, (211973/500000)⟩⟩, ⟨.polynomial 37, [7, 16, 53], ⟨237, true, (163597/500000)⟩⟩, ⟨.polynomial 38, [62, 60, 7], ⟨248, true, (83037/250000)⟩⟩, ⟨.polynomial 40, [4, 52, 26], ⟨349, true, (85599/200000)⟩⟩, ⟨.polynomial 41, [28, 53, 6], ⟨359, true, (386517/1000000)⟩⟩, ⟨.polynomial 42, [58, 55, 21], ⟨139, true, (205581/500000)⟩⟩]
def state40 : List Endpoint := [⟨139, true, (205581/500000)⟩, ⟨359, true, (386517/1000000)⟩, ⟨349, true, (85599/200000)⟩, ⟨248, true, (83037/250000)⟩, ⟨237, true, (163597/500000)⟩, ⟨235, true, (211973/500000)⟩, ⟨14, true, (171601/500000)⟩, ⟨347, true, (3543/15625)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 43, [50, 16, 48], ⟨148, true, (171577/500000)⟩⟩, ⟨.polynomial 44, [19, 9, 48], ⟨569, true, (324683/1000000)⟩⟩, ⟨.polynomial 45, [75, 61, 36, 11, 40], ⟨36, true, (4459/40000)⟩⟩, ⟨.polynomial 46, [28, 61, 7, 62, 27], ⟨236, true, (117721/1000000)⟩⟩, ⟨.polynomial 3, [66, 60, 6, 63, 40], ⟨346, true, (79277/500000)⟩⟩, ⟨.polynomial 4, [65, 61, 6, 64, 41], ⟨356, true, (152693/1000000)⟩⟩, ⟨.polynomial 67, [34, 69, 78, 11, 50], ⟨245, true, (96179/500000)⟩⟩, ⟨.polynomial 47, [81, 69, 13, 32, 48], ⟨13, true, (218271/1000000)⟩⟩]
def state41 : List Endpoint := [⟨13, true, (218271/1000000)⟩, ⟨245, true, (96179/500000)⟩, ⟨356, true, (152693/1000000)⟩, ⟨346, true, (79277/500000)⟩, ⟨236, true, (117721/1000000)⟩, ⟨36, true, (4459/40000)⟩, ⟨569, true, (324683/1000000)⟩, ⟨148, true, (171577/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 48, [0, 58, 14, 34, 47], ⟨17, true, (157637/1000000)⟩⟩, ⟨.polynomial 9, [71, 58, 9, 63, 47], ⟨149, true, (132501/1000000)⟩⟩, ⟨.polynomial 13, [69, 41, 68, 77, 36, 76, 52], ⟨167, true, (78501/500000)⟩⟩, ⟨.polynomial 50, [39, 37, 76, 3, 81, 36, 49], ⟨27, true, (44083/200000)⟩⟩, ⟨.polynomial 69, [76, 4, 80, 37, 39, 71, 49], ⟨26, true, (12869/100000)⟩⟩, ⟨.polynomial 51, [6, 72, 36, 38, 79, 73, 52], ⟨256, true, (154353/1000000)⟩⟩, ⟨.polynomial 52, [7, 40, 67, 39, 79, 76, 52], ⟨247, true, (188047/1000000)⟩⟩, ⟨.polynomial 53, [81, 41, 32, 40, 0, 74, 54], ⟨267, true, (14653/125000)⟩⟩]
def state42 : List Endpoint := [⟨267, true, (14653/125000)⟩, ⟨247, true, (188047/1000000)⟩, ⟨256, true, (154353/1000000)⟩, ⟨26, true, (12869/100000)⟩, ⟨27, true, (44083/200000)⟩, ⟨167, true, (78501/500000)⟩, ⟨149, true, (132501/1000000)⟩, ⟨17, true, (157637/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 18, [21, 66, 81, 78, 20, 70, 57], ⟨357, true, (41429/250000)⟩⟩, ⟨.polynomial 56, [66, 24, 17, 70, 18, 67, 55], ⟨479, true, (108779/1000000)⟩⟩, ⟨.polynomial 22, [6, 88, 83], ⟨25, true, (81283/200000)⟩⟩, ⟨.polynomial 71, [6, 87, 83], ⟨28, true, (31469/100000)⟩⟩, ⟨.polynomial 60, [17, 39, 78], ⟨37, true, (366907/1000000)⟩⟩, ⟨.polynomial 23, [92, 12, 71], ⟨14, true, (343637/1000000)⟩⟩, ⟨.polynomial 24, [18, 88, 17], ⟨234, true, (14771/40000)⟩⟩, ⟨.polynomial 61, [19, 7, 81], ⟨237, true, (65589/200000)⟩⟩]
def state43 : List Endpoint := [⟨237, true, (65589/200000)⟩, ⟨234, true, (14771/40000)⟩, ⟨14, true, (343637/1000000)⟩, ⟨37, true, (366907/1000000)⟩, ⟨28, true, (31469/100000)⟩, ⟨25, true, (81283/200000)⟩, ⟨479, true, (108779/1000000)⟩, ⟨357, true, (41429/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 62, [31, 79, 6], ⟨349, true, (428531/1000000)⟩⟩, ⟨.polynomial 27, [8, 80, 33], ⟨359, true, (48383/125000)⟩⟩, ⟨.polynomial 28, [85, 84, 15], ⟨137, true, (171501/500000)⟩⟩, ⟨.polynomial 31, [4], ⟨123, true, (14771/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [74, 93, 98, 16, 20, 0, 66], ⟨137, false, (549051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [74, 93, 97, 16, 101, 22, 81], ⟨456, true, (28607/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [74, 24, 50, 27, 99, 30, 79], ⟨169, true, (227037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [74, 88, 99, 28, 9, 93, 30], ⟨146, true, (203561/500000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (203561/500000)⟩, ⟨169, true, (227037/1000000)⟩, ⟨456, true, (28607/200000)⟩, ⟨137, false, (549051/1000000)⟩, ⟨123, true, (14771/40000)⟩, ⟨137, true, (171501/500000)⟩, ⟨359, true, (48383/125000)⟩, ⟨349, true, (428531/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨146, true, (203561/500000)⟩, ⟨169, true, (227037/1000000)⟩, ⟨456, true, (28607/200000)⟩, ⟨137, false, (549051/1000000)⟩, ⟨123, true, (14771/40000)⟩, ⟨137, true, (171501/500000)⟩, ⟨359, true, (48383/125000)⟩, ⟨349, true, (428531/1000000)⟩, ⟨237, true, (65589/200000)⟩, ⟨14, true, (343637/1000000)⟩, ⟨37, true, (366907/1000000)⟩, ⟨28, true, (31469/100000)⟩, ⟨25, true, (81283/200000)⟩, ⟨479, true, (108779/1000000)⟩, ⟨357, true, (41429/250000)⟩, ⟨267, true, (14653/125000)⟩, ⟨247, true, (188047/1000000)⟩, ⟨256, true, (154353/1000000)⟩, ⟨27, true, (44083/200000)⟩, ⟨167, true, (78501/500000)⟩, ⟨149, true, (132501/1000000)⟩, ⟨13, true, (218271/1000000)⟩, ⟨346, true, (79277/500000)⟩, ⟨236, true, (117721/1000000)⟩, ⟨569, true, (324683/1000000)⟩, ⟨148, true, (171577/500000)⟩, ⟨248, true, (83037/250000)⟩, ⟨347, true, (3543/15625)⟩, ⟨157, true, (122853/1000000)⟩, ⟨127, true, (261061/1000000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 27, 28, 30, 31, 35, 39, 45, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [37, 22, 61, 23, 12, 68, 67], ⟨56, true, (46193/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [38, 23, 62, 24, 19, 11, 67], ⟨67, true, (81669/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [39, 24, 63, 25, 62, 16, 50], ⟨567, true, (51707/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 31, 32, 63, 64, 5, 3], ⟨467, true, (144613/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [39, 32, 33, 64, 30, 51, 29], ⟨478, true, (19659/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [39, 50, 10, 32, 26, 14], ⟨17, true, (78977/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [40, 51, 11, 33, 10, 68], ⟨127, true, (261411/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [41, 52, 12, 34, 62, 56], ⟨157, true, (61453/500000)⟩⟩]
def state45 : List Endpoint := [⟨157, true, (61453/500000)⟩, ⟨127, true, (261411/1000000)⟩, ⟨17, true, (78977/500000)⟩, ⟨478, true, (19659/125000)⟩, ⟨467, true, (144613/1000000)⟩, ⟨567, true, (51707/500000)⟩, ⟨67, true, (81669/500000)⟩, ⟨56, true, (46193/125000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 27, 61, 62, 12, 16], ⟨236, true, (118097/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 28, 62, 63, 65, 34, 4], ⟨468, true, (73129/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [41, 11, 61, 64, 67, 17], ⟨346, true, (15863/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [42, 12, 62, 65, 66, 17], ⟨356, true, (15277/100000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [43, 13, 63, 66, 46, 32], ⟨146, false, (30439/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 32, 9, 58, 59, 57, 37], ⟨579, true, (16049/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [44, 33, 11, 6, 72, 71, 3], ⟨347, true, (226849/1000000)⟩⟩, ⟨.polynomial 35, [81, 9, 60], ⟨14, true, (171977/500000)⟩⟩]
def state46 : List Endpoint := [⟨14, true, (171977/500000)⟩, ⟨347, true, (226849/1000000)⟩, ⟨579, true, (16049/125000)⟩, ⟨146, false, (30439/50000)⟩, ⟨356, true, (15277/100000)⟩, ⟨346, true, (15863/100000)⟩, ⟨468, true, (73129/500000)⟩, ⟨236, true, (118097/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 65, [7, 33, 4], ⟨235, true, (21261/50000)⟩⟩, ⟨.polynomial 37, [8, 32, 70], ⟨237, true, (328321/1000000)⟩⟩, ⟨.polynomial 38, [79, 77, 8], ⟨248, true, (166129/500000)⟩⟩, ⟨.polynomial 40, [4, 69, 32], ⟨349, true, (107157/250000)⟩⟩, ⟨.polynomial 41, [34, 70, 6], ⟨359, true, (96777/250000)⟩⟩, ⟨.polynomial 42, [75, 72, 22], ⟨139, true, (413037/1000000)⟩⟩, ⟨.polynomial 43, [67, 17, 65], ⟨148, true, (42909/125000)⟩⟩, ⟨.polynomial 44, [20, 9, 65], ⟨569, true, (162403/500000)⟩⟩]
def state47 : List Endpoint := [⟨569, true, (162403/500000)⟩, ⟨148, true, (42909/125000)⟩, ⟨139, true, (413037/1000000)⟩, ⟨359, true, (96777/250000)⟩, ⟨349, true, (107157/250000)⟩, ⟨248, true, (166129/500000)⟩, ⟨237, true, (328321/1000000)⟩, ⟨235, true, (21261/50000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 45, [92, 78, 45, 12, 57], ⟨36, true, (22353/200000)⟩⟩, ⟨.polynomial 46, [29, 78, 7, 79, 28], ⟨236, true, (118161/1000000)⟩⟩, ⟨.polynomial 3, [83, 77, 6, 80, 57], ⟨346, true, (39661/250000)⟩⟩, ⟨.polynomial 4, [82, 78, 6, 81, 58], ⟨356, true, (19097/125000)⟩⟩, ⟨.polynomial 67, [40, 86, 95, 11, 67], ⟨245, true, (96537/500000)⟩⟩, ⟨.polynomial 47, [98, 86, 13, 33, 65], ⟨13, true, (54747/250000)⟩⟩, ⟨.polynomial 48, [0, 75, 14, 35, 64], ⟨17, true, (31631/200000)⟩⟩, ⟨.polynomial 9, [88, 75, 9, 80, 64], ⟨149, true, (132769/1000000)⟩⟩]
def state48 : List Endpoint := [⟨149, true, (132769/1000000)⟩, ⟨17, true, (31631/200000)⟩, ⟨13, true, (54747/250000)⟩, ⟨245, true, (96537/500000)⟩, ⟨356, true, (19097/125000)⟩, ⟨346, true, (39661/250000)⟩, ⟨236, true, (118161/1000000)⟩, ⟨36, true, (22353/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨149, true, (132769/1000000)⟩, ⟨17, true, (31631/200000)⟩, ⟨13, true, (54747/250000)⟩, ⟨245, true, (96537/500000)⟩, ⟨356, true, (19097/125000)⟩, ⟨346, true, (39661/250000)⟩, ⟨236, true, (118161/1000000)⟩, ⟨36, true, (22353/200000)⟩, ⟨569, true, (162403/500000)⟩, ⟨148, true, (42909/125000)⟩, ⟨139, true, (413037/1000000)⟩, ⟨359, true, (96777/250000)⟩, ⟨248, true, (166129/500000)⟩, ⟨237, true, (328321/1000000)⟩, ⟨235, true, (21261/50000)⟩, ⟨347, true, (226849/1000000)⟩, ⟨579, true, (16049/125000)⟩, ⟨157, true, (61453/500000)⟩, ⟨127, true, (261411/1000000)⟩, ⟨467, true, (144613/1000000)⟩, ⟨67, true, (81669/500000)⟩, ⟨56, true, (46193/125000)⟩, ⟨456, true, (28607/200000)⟩, ⟨123, true, (14771/40000)⟩, ⟨137, true, (171501/500000)⟩, ⟨28, true, (31469/100000)⟩, ⟨25, true, (81283/200000)⟩, ⟨247, true, (188047/1000000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 24, 25, 28, 30, 31, 34, 36, 37, 43, 44, 48, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 13, [52, 27, 51, 60, 24, 59, 35], ⟨167, true, (15719/100000)⟩⟩, ⟨.polynomial 50, [27, 25, 59, 3, 64, 24, 32], ⟨27, true, (221629/1000000)⟩⟩, ⟨.polynomial 69, [59, 4, 63, 25, 27, 54, 32], ⟨26, true, (129041/1000000)⟩⟩, ⟨.polynomial 51, [6, 55, 25, 26, 62, 56, 35], ⟨256, true, (19337/125000)⟩⟩, ⟨.polynomial 52, [7, 28, 50, 27, 62, 59, 35], ⟨247, true, (188517/1000000)⟩⟩, ⟨.polynomial 53, [64, 29, 24, 28, 0, 57, 37], ⟨267, true, (2939/25000)⟩⟩, ⟨.polynomial 18, [20, 49, 64, 61, 19, 53, 40], ⟨357, true, (166013/1000000)⟩⟩, ⟨.polynomial 56, [49, 22, 17, 53, 18, 50, 38], ⟨479, true, (109051/1000000)⟩⟩]
def state49 : List Endpoint := [⟨479, true, (109051/1000000)⟩, ⟨357, true, (166013/1000000)⟩, ⟨267, true, (2939/25000)⟩, ⟨247, true, (188517/1000000)⟩, ⟨256, true, (19337/125000)⟩, ⟨26, true, (129041/1000000)⟩, ⟨27, true, (221629/1000000)⟩, ⟨167, true, (15719/100000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 22, [6, 71, 66], ⟨25, true, (407629/1000000)⟩⟩, ⟨.polynomial 71, [6, 70, 66], ⟨28, true, (315041/1000000)⟩⟩, ⟨.polynomial 60, [17, 30, 61], ⟨37, true, (368103/1000000)⟩⟩, ⟨.polynomial 23, [75, 12, 54], ⟨14, true, (68831/200000)⟩⟩, ⟨.polynomial 24, [18, 71, 17], ⟨234, true, (73961/200000)⟩⟩, ⟨.polynomial 61, [19, 7, 64], ⟨237, true, (328721/1000000)⟩⟩, ⟨.polynomial 62, [29, 62, 6], ⟨349, true, (4289/10000)⟩⟩, ⟨.polynomial 27, [8, 63, 31], ⟨359, true, (77481/200000)⟩⟩]
def state50 : List Endpoint := [⟨359, true, (77481/200000)⟩, ⟨349, true, (4289/10000)⟩, ⟨237, true, (328721/1000000)⟩, ⟨234, true, (73961/200000)⟩, ⟨14, true, (68831/200000)⟩, ⟨37, true, (368103/1000000)⟩, ⟨28, true, (315041/1000000)⟩, ⟨25, true, (407629/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 28, [68, 67, 15], ⟨137, true, (34319/100000)⟩⟩, ⟨.polynomial 31, [4], ⟨123, true, (73961/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [57, 76, 81, 16, 20, 0, 49], ⟨137, false, (548877/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [57, 76, 80, 16, 84, 22, 64], ⟨456, true, (3579/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [57, 24, 41, 27, 82, 30, 62], ⟨169, true, (114017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [57, 71, 82, 28, 9, 76, 30], ⟨146, true, (407291/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [57, 27, 81, 28, 13, 88, 87], ⟨56, true, (184929/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [58, 28, 82, 29, 21, 12, 87], ⟨67, true, (163823/1000000)⟩⟩]
def state51 : List Endpoint := [⟨67, true, (163823/1000000)⟩, ⟨56, true, (184929/500000)⟩, ⟨146, true, (407291/1000000)⟩, ⟨169, true, (114017/500000)⟩, ⟨456, true, (3579/25000)⟩, ⟨137, false, (548877/1000000)⟩, ⟨123, true, (73961/200000)⟩, ⟨137, true, (34319/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [59, 29, 83, 30, 82, 17, 70], ⟨567, true, (3233/31250)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [58, 42, 43, 83, 84, 5, 3], ⟨467, true, (144693/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [59, 43, 44, 84, 38, 71, 35], ⟨478, true, (157317/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [59, 70, 10, 42, 29, 15], ⟨17, true, (158307/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [60, 71, 11, 43, 10, 88], ⟨127, true, (261589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [61, 72, 12, 44, 82, 76], ⟨157, true, (122933/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 29, 81, 82, 12, 16], ⟨236, true, (29589/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 30, 82, 83, 85, 40, 4], ⟨468, true, (73151/500000)⟩⟩]
def state52 : List Endpoint := [⟨468, true, (73151/500000)⟩, ⟨236, true, (29589/250000)⟩, ⟨157, true, (122933/1000000)⟩, ⟨127, true, (261589/1000000)⟩, ⟨17, true, (158307/1000000)⟩, ⟨478, true, (157317/1000000)⟩, ⟨467, true, (144693/1000000)⟩, ⟨567, true, (3233/31250)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨468, true, (73151/500000)⟩, ⟨236, true, (29589/250000)⟩, ⟨157, true, (122933/1000000)⟩, ⟨127, true, (261589/1000000)⟩, ⟨17, true, (158307/1000000)⟩, ⟨478, true, (157317/1000000)⟩, ⟨467, true, (144693/1000000)⟩, ⟨567, true, (3233/31250)⟩, ⟨67, true, (163823/1000000)⟩, ⟨56, true, (184929/500000)⟩, ⟨169, true, (114017/500000)⟩, ⟨456, true, (3579/25000)⟩, ⟨137, false, (548877/1000000)⟩, ⟨123, true, (73961/200000)⟩, ⟨137, true, (34319/100000)⟩, ⟨359, true, (77481/200000)⟩, ⟨349, true, (4289/10000)⟩, ⟨28, true, (315041/1000000)⟩, ⟨25, true, (407629/1000000)⟩, ⟨479, true, (109051/1000000)⟩, ⟨357, true, (166013/1000000)⟩, ⟨267, true, (2939/25000)⟩, ⟨247, true, (188517/1000000)⟩, ⟨256, true, (19337/125000)⟩, ⟨167, true, (15719/100000)⟩, ⟨149, true, (132769/1000000)⟩, ⟨13, true, (54747/250000)⟩, ⟨569, true, (162403/500000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 40, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [29, 10, 49, 52, 55, 16], ⟨346, true, (79341/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [30, 11, 50, 53, 54, 16], ⟨356, true, (76409/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [31, 12, 51, 54, 34, 27], ⟨146, false, (304371/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 27, 9, 46, 47, 45, 30], ⟨579, true, (128413/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [32, 28, 11, 6, 60, 59, 3], ⟨347, true, (226899/1000000)⟩⟩, ⟨.polynomial 35, [69, 9, 48], ⟨14, true, (344307/1000000)⟩⟩, ⟨.polynomial 65, [7, 29, 4], ⟨235, true, (42587/100000)⟩⟩, ⟨.polynomial 37, [8, 28, 58], ⟨237, true, (82229/250000)⟩⟩]
def state53 : List Endpoint := [⟨237, true, (82229/250000)⟩, ⟨235, true, (42587/100000)⟩, ⟨14, true, (344307/1000000)⟩, ⟨347, true, (226899/1000000)⟩, ⟨579, true, (128413/1000000)⟩, ⟨146, false, (304371/500000)⟩, ⟨356, true, (76409/500000)⟩, ⟨346, true, (79341/500000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 38, [67, 65, 8], ⟨248, true, (166151/500000)⟩⟩, ⟨.polynomial 40, [4, 57, 28], ⟨349, true, (8579/20000)⟩⟩, ⟨.polynomial 41, [30, 58, 6], ⟨359, true, (193713/500000)⟩⟩, ⟨.polynomial 42, [63, 60, 21], ⟨139, true, (207017/500000)⟩⟩, ⟨.polynomial 43, [55, 17, 53], ⟨148, true, (343317/1000000)⟩⟩, ⟨.polynomial 44, [20, 9, 53], ⟨569, true, (324869/1000000)⟩⟩, ⟨.polynomial 45, [80, 66, 40, 12, 45], ⟨36, true, (55951/500000)⟩⟩, ⟨.polynomial 46, [28, 66, 7, 67, 27], ⟨236, true, (118389/1000000)⟩⟩]
def state54 : List Endpoint := [⟨236, true, (118389/1000000)⟩, ⟨36, true, (55951/500000)⟩, ⟨569, true, (324869/1000000)⟩, ⟨148, true, (343317/1000000)⟩, ⟨139, true, (207017/500000)⟩, ⟨359, true, (193713/500000)⟩, ⟨349, true, (8579/20000)⟩, ⟨248, true, (166151/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 3, [71, 65, 6, 68, 45], ⟨346, true, (158689/1000000)⟩⟩, ⟨.polynomial 4, [70, 66, 6, 69, 46], ⟨356, true, (152821/1000000)⟩⟩, ⟨.polynomial 67, [36, 74, 83, 11, 55], ⟨245, true, (193453/1000000)⟩⟩, ⟨.polynomial 47, [86, 74, 13, 32, 53], ⟨13, true, (109673/500000)⟩⟩, ⟨.polynomial 48, [0, 63, 14, 34, 52], ⟨17, true, (31681/200000)⟩⟩, ⟨.polynomial 9, [76, 63, 9, 68, 52], ⟨149, true, (8307/62500)⟩⟩, ⟨.polynomial 13, [74, 44, 73, 82, 36, 81, 57], ⟨167, true, (39321/250000)⟩⟩, ⟨.polynomial 50, [41, 37, 81, 3, 86, 36, 54], ⟨27, true, (111143/500000)⟩⟩]
def state55 : List Endpoint := [⟨27, true, (111143/500000)⟩, ⟨167, true, (39321/250000)⟩, ⟨149, true, (8307/62500)⟩, ⟨17, true, (31681/200000)⟩, ⟨13, true, (109673/500000)⟩, ⟨245, true, (193453/1000000)⟩, ⟨356, true, (152821/1000000)⟩, ⟨346, true, (158689/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 69, [81, 4, 85, 37, 41, 76, 54], ⟨26, true, (64609/500000)⟩⟩, ⟨.polynomial 51, [6, 77, 36, 38, 84, 78, 57], ⟨256, true, (1239/8000)⟩⟩, ⟨.polynomial 52, [7, 40, 72, 39, 84, 81, 57], ⟨247, true, (188763/1000000)⟩⟩, ⟨.polynomial 53, [86, 41, 33, 40, 0, 79, 59], ⟨267, true, (117727/1000000)⟩⟩, ⟨.polynomial 18, [21, 71, 86, 83, 20, 75, 62], ⟨357, true, (166167/1000000)⟩⟩, ⟨.polynomial 56, [71, 24, 17, 75, 18, 72, 60], ⟨479, true, (27299/250000)⟩⟩, ⟨.polynomial 22, [6, 93, 88], ⟨25, true, (204143/500000)⟩⟩, ⟨.polynomial 71, [6, 92, 88], ⟨28, true, (157609/500000)⟩⟩]
def state56 : List Endpoint := [⟨28, true, (157609/500000)⟩, ⟨25, true, (204143/500000)⟩, ⟨479, true, (27299/250000)⟩, ⟨357, true, (166167/1000000)⟩, ⟨267, true, (117727/1000000)⟩, ⟨247, true, (188763/1000000)⟩, ⟨256, true, (1239/8000)⟩, ⟨26, true, (64609/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨28, true, (157609/500000)⟩, ⟨25, true, (204143/500000)⟩, ⟨479, true, (27299/250000)⟩, ⟨357, true, (166167/1000000)⟩, ⟨267, true, (117727/1000000)⟩, ⟨247, true, (188763/1000000)⟩, ⟨256, true, (1239/8000)⟩, ⟨26, true, (64609/500000)⟩, ⟨27, true, (111143/500000)⟩, ⟨167, true, (39321/250000)⟩, ⟨149, true, (8307/62500)⟩, ⟨17, true, (31681/200000)⟩, ⟨13, true, (109673/500000)⟩, ⟨245, true, (193453/1000000)⟩, ⟨356, true, (152821/1000000)⟩, ⟨346, true, (158689/1000000)⟩, ⟨236, true, (118389/1000000)⟩, ⟨36, true, (55951/500000)⟩, ⟨569, true, (324869/1000000)⟩, ⟨148, true, (343317/1000000)⟩, ⟨139, true, (207017/500000)⟩, ⟨248, true, (166151/500000)⟩, ⟨347, true, (226899/1000000)⟩, ⟨579, true, (128413/1000000)⟩, ⟨157, true, (122933/1000000)⟩, ⟨127, true, (261589/1000000)⟩, ⟨67, true, (163823/1000000)⟩, ⟨56, true, (184929/500000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 27, 28, 34, 35, 40, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 60, [17, 26, 51], ⟨37, true, (14749/40000)⟩⟩, ⟨.polynomial 23, [65, 12, 44], ⟨14, true, (68881/200000)⟩⟩, ⟨.polynomial 24, [18, 61, 17], ⟨234, true, (185039/500000)⟩⟩, ⟨.polynomial 61, [19, 7, 54], ⟨237, true, (82279/250000)⟩⟩, ⟨.polynomial 62, [26, 52, 6], ⟨349, true, (85819/200000)⟩⟩, ⟨.polynomial 27, [8, 53, 28], ⟨359, true, (19379/50000)⟩⟩, ⟨.polynomial 28, [58, 57, 15], ⟨137, true, (85821/250000)⟩⟩, ⟨.polynomial 31, [4], ⟨123, true, (185039/500000)⟩⟩]
def state57 : List Endpoint := [⟨123, true, (185039/500000)⟩, ⟨137, true, (85821/250000)⟩, ⟨359, true, (19379/50000)⟩, ⟨349, true, (85819/200000)⟩, ⟨237, true, (82279/250000)⟩, ⟨234, true, (185039/500000)⟩, ⟨14, true, (68881/200000)⟩, ⟨37, true, (14749/40000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [47, 66, 71, 16, 20, 0, 39], ⟨137, false, (548789/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [47, 66, 70, 16, 74, 22, 54], ⟨456, true, (143227/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [47, 24, 37, 27, 72, 30, 52], ⟨169, true, (22857/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [48, 14, 74, 10, 73, 31, 53], ⟨179, true, (7943/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [48, 62, 73, 29, 10, 67, 31], ⟨146, true, (81473/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [48, 28, 72, 29, 14, 79, 78], ⟨56, true, (92507/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [49, 29, 73, 30, 22, 13, 78], ⟨67, true, (82041/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [50, 30, 74, 31, 73, 18, 61], ⟨567, true, (51739/500000)⟩⟩]
def state58 : List Endpoint := [⟨567, true, (51739/500000)⟩, ⟨67, true, (82041/500000)⟩, ⟨56, true, (92507/250000)⟩, ⟨146, true, (81473/200000)⟩, ⟨179, true, (7943/62500)⟩, ⟨169, true, (22857/100000)⟩, ⟨456, true, (143227/1000000)⟩, ⟨137, false, (548789/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [49, 40, 41, 74, 75, 6, 3], ⟨467, true, (72367/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [50, 41, 42, 75, 38, 62, 36], ⟨478, true, (157337/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [50, 61, 11, 40, 30, 16], ⟨17, true, (1981/12500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [51, 62, 12, 41, 11, 79], ⟨127, true, (261679/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [52, 63, 13, 42, 73, 67], ⟨157, true, (122947/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [12, 30, 72, 73, 13, 17], ⟨236, true, (14811/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [13, 31, 73, 74, 76, 41, 4], ⟨468, true, (73161/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [52, 12, 72, 75, 78, 18], ⟨346, true, (15871/100000)⟩⟩]
def state59 : List Endpoint := [⟨346, true, (15871/100000)⟩, ⟨468, true, (73161/500000)⟩, ⟨236, true, (14811/125000)⟩, ⟨157, true, (122947/1000000)⟩, ⟨127, true, (261679/1000000)⟩, ⟨17, true, (1981/12500)⟩, ⟨478, true, (157337/1000000)⟩, ⟨467, true, (72367/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [53, 13, 73, 76, 77, 18], ⟨356, true, (152843/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [54, 14, 74, 77, 57, 35], ⟨146, false, (304361/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 35, 9, 69, 70, 68, 44], ⟨579, true, (16053/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [55, 36, 11, 6, 83, 82, 3], ⟨347, true, (113463/500000)⟩⟩, ⟨.polynomial 35, [92, 9, 71], ⟨14, true, (2153/6250)⟩⟩, ⟨.polynomial 65, [7, 35, 4], ⟨235, true, (213103/500000)⟩⟩, ⟨.polynomial 37, [8, 34, 81], ⟨237, true, (65843/200000)⟩⟩, ⟨.polynomial 38, [90, 88, 8], ⟨248, true, (166161/500000)⟩⟩]
def state60 : List Endpoint := [⟨248, true, (166161/500000)⟩, ⟨237, true, (65843/200000)⟩, ⟨235, true, (213103/500000)⟩, ⟨14, true, (2153/6250)⟩, ⟨347, true, (113463/500000)⟩, ⟨579, true, (16053/125000)⟩, ⟨146, false, (304361/500000)⟩, ⟨356, true, (152843/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨248, true, (166161/500000)⟩, ⟨237, true, (65843/200000)⟩, ⟨235, true, (213103/500000)⟩, ⟨14, true, (2153/6250)⟩, ⟨347, true, (113463/500000)⟩, ⟨579, true, (16053/125000)⟩, ⟨356, true, (152843/1000000)⟩, ⟨157, true, (122947/1000000)⟩, ⟨127, true, (261679/1000000)⟩, ⟨478, true, (157337/1000000)⟩, ⟨467, true, (72367/500000)⟩, ⟨567, true, (51739/500000)⟩, ⟨67, true, (82041/500000)⟩, ⟨56, true, (92507/250000)⟩, ⟨179, true, (7943/62500)⟩, ⟨169, true, (22857/100000)⟩, ⟨456, true, (143227/1000000)⟩, ⟨137, false, (548789/1000000)⟩, ⟨123, true, (185039/500000)⟩, ⟨137, true, (85821/250000)⟩, ⟨28, true, (157609/500000)⟩, ⟨25, true, (204143/500000)⟩, ⟨479, true, (27299/250000)⟩, ⟨357, true, (166167/1000000)⟩, ⟨247, true, (188763/1000000)⟩, ⟨13, true, (109673/500000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨38, false, (31923568549/62500000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨28, false, (265195281741/500000000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 7, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 32, 33, 34, 35, 37, 44, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 66, [56, 8, 7], ⟨125, true, (238813/500000)⟩⟩, ⟨.polynomial 40, [5, 47, 23], ⟨349, true, (214561/500000)⟩⟩, ⟨.polynomial 41, [25, 48, 7], ⟨359, true, (387591/1000000)⟩⟩, ⟨.polynomial 42, [53, 50, 18], ⟨139, true, (41457/100000)⟩⟩, ⟨.polynomial 43, [45, 13, 43], ⟨148, true, (343337/1000000)⟩⟩, ⟨.polynomial 44, [16, 10, 43], ⟨569, true, (162451/500000)⟩⟩, ⟨.polynomial 45, [70, 56, 31, 12, 35], ⟨36, true, (11197/100000)⟩⟩, ⟨.polynomial 46, [25, 56, 8, 57, 24], ⟨236, true, (23701/200000)⟩⟩]
def state61 : List Endpoint := [⟨236, true, (23701/200000)⟩, ⟨36, true, (11197/100000)⟩, ⟨569, true, (162451/500000)⟩, ⟨148, true, (343337/1000000)⟩, ⟨139, true, (41457/100000)⟩, ⟨359, true, (387591/1000000)⟩, ⟨349, true, (214561/500000)⟩, ⟨125, true, (238813/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 3, [61, 55, 6, 58, 35], ⟨346, true, (79357/500000)⟩⟩, ⟨.polynomial 4, [60, 56, 6, 59, 36], ⟨356, true, (30569/200000)⟩⟩, ⟨.polynomial 67, [31, 64, 73, 12, 45], ⟨245, true, (193653/1000000)⟩⟩, ⟨.polynomial 47, [76, 64, 14, 29, 43], ⟨13, true, (109763/500000)⟩⟩, ⟨.polynomial 48, [0, 53, 15, 31, 42], ⟨17, true, (158529/1000000)⟩⟩, ⟨.polynomial 9, [66, 53, 9, 58, 42], ⟨149, true, (33247/250000)⟩⟩, ⟨.polynomial 13, [64, 38, 63, 72, 33, 71, 47], ⟨167, true, (157333/1000000)⟩⟩, ⟨.polynomial 50, [36, 34, 71, 3, 76, 33, 44], ⟨27, true, (44527/200000)⟩⟩]
def state62 : List Endpoint := [⟨27, true, (44527/200000)⟩, ⟨167, true, (157333/1000000)⟩, ⟨149, true, (33247/250000)⟩, ⟨17, true, (158529/1000000)⟩, ⟨13, true, (109763/500000)⟩, ⟨245, true, (193653/1000000)⟩, ⟨356, true, (30569/200000)⟩, ⟨346, true, (79357/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 69, [71, 4, 75, 34, 36, 66, 44], ⟨26, true, (32327/250000)⟩⟩, ⟨.polynomial 51, [6, 67, 33, 35, 74, 68, 47], ⟨256, true, (15497/100000)⟩⟩, ⟨.polynomial 52, [7, 37, 62, 36, 74, 71, 47], ⟨247, true, (188891/1000000)⟩⟩, ⟨.polynomial 53, [76, 38, 29, 37, 0, 69, 49], ⟨267, true, (117813/1000000)⟩⟩, ⟨.polynomial 18, [22, 61, 76, 73, 21, 65, 52], ⟨357, true, (83123/500000)⟩⟩, ⟨.polynomial 56, [61, 25, 17, 65, 18, 62, 50], ⟨479, true, (109273/1000000)⟩⟩, ⟨.polynomial 70, [24, 36, 21, 68, 40, 27, 51], ⟨279, true, (83413/500000)⟩⟩, ⟨.polynomial 22, [7, 84, 79], ⟨25, true, (81727/200000)⟩⟩]
def state63 : List Endpoint := [⟨25, true, (81727/200000)⟩, ⟨279, true, (83413/500000)⟩, ⟨479, true, (109273/1000000)⟩, ⟨357, true, (83123/500000)⟩, ⟨267, true, (117813/1000000)⟩, ⟨247, true, (188891/1000000)⟩, ⟨256, true, (15497/100000)⟩, ⟨26, true, (32327/250000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 71, [7, 83, 79], ⟨28, true, (78827/250000)⟩⟩, ⟨.polynomial 60, [18, 37, 74], ⟨37, true, (92263/250000)⟩⟩, ⟨.polynomial 23, [88, 13, 67], ⟨14, true, (344529/1000000)⟩⟩, ⟨.polynomial 24, [19, 84, 18], ⟨234, true, (370219/1000000)⟩⟩, ⟨.polynomial 61, [20, 8, 77], ⟨237, true, (164659/500000)⟩⟩, ⟨.polynomial 62, [33, 75, 7], ⟨349, true, (429199/1000000)⟩⟩, ⟨.polynomial 27, [9, 76, 35], ⟨359, true, (38767/100000)⟩⟩, ⟨.polynomial 28, [81, 80, 16], ⟨137, true, (343333/1000000)⟩⟩]
def state64 : List Endpoint := [⟨137, true, (343333/1000000)⟩, ⟨359, true, (38767/100000)⟩, ⟨349, true, (429199/1000000)⟩, ⟨237, true, (164659/500000)⟩, ⟨234, true, (370219/1000000)⟩, ⟨14, true, (344529/1000000)⟩, ⟨37, true, (92263/250000)⟩, ⟨28, true, (78827/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 31, [4], ⟨123, true, (370219/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [70, 89, 94, 17, 21, 0, 62], ⟨137, false, (68593/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,5, false⟩, [70, 89, 93, 17, 97, 23, 77], ⟨456, true, (71631/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 25, 48, 28, 95, 31, 75], ⟨169, true, (228859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 15, 97, 10, 96, 32, 76], ⟨179, true, (25429/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [71, 85, 96, 30, 10, 90, 32], ⟨146, true, (407401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [71, 29, 95, 30, 22, 12, 100], ⟨67, true, (164219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [72, 30, 96, 31, 95, 18, 83], ⟨567, true, (103489/1000000)⟩⟩]
def state65 : List Endpoint := [⟨567, true, (103489/1000000)⟩, ⟨67, true, (164219/1000000)⟩, ⟨146, true, (407401/1000000)⟩, ⟨179, true, (25429/200000)⟩, ⟨169, true, (228859/1000000)⟩, ⟨456, true, (71631/500000)⟩, ⟨137, false, (68593/125000)⟩, ⟨123, true, (370219/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨567, true, (103489/1000000)⟩, ⟨67, true, (164219/1000000)⟩, ⟨146, true, (407401/1000000)⟩, ⟨179, true, (25429/200000)⟩, ⟨169, true, (228859/1000000)⟩, ⟨456, true, (71631/500000)⟩, ⟨137, false, (68593/125000)⟩, ⟨123, true, (370219/1000000)⟩, ⟨137, true, (343333/1000000)⟩, ⟨359, true, (38767/100000)⟩, ⟨349, true, (429199/1000000)⟩, ⟨237, true, (164659/500000)⟩, ⟨14, true, (344529/1000000)⟩, ⟨28, true, (78827/250000)⟩, ⟨25, true, (81727/200000)⟩, ⟨279, true, (83413/500000)⟩, ⟨479, true, (109273/1000000)⟩, ⟨267, true, (117813/1000000)⟩, ⟨247, true, (188891/1000000)⟩, ⟨256, true, (15497/100000)⟩, ⟨167, true, (157333/1000000)⟩, ⟨149, true, (33247/250000)⟩, ⟨13, true, (109763/500000)⟩, ⟨569, true, (162451/500000)⟩, ⟨148, true, (343337/1000000)⟩, ⟨248, true, (166161/500000)⟩, ⟨347, true, (113463/500000)⟩, ⟨157, true, (122947/1000000)⟩, ⟨127, true, (261679/1000000)⟩, ⟨156, false, (615153/1000000)⟩, ⟨139, false, (658103505673/1000000000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨125, false, (51192890219/62500000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (125271/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20, 21, 22, 25, 26, 28, 34, 35, 40, 44, 47, 48, 66, 67, 68, 69, 70, 71, 72, 73, 75, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [34, 27, 28, 56, 57, 5, 2], ⟨467, true, (72377/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,8, true⟩, [35, 28, 29, 57, 26, 44, 25], ⟨478, true, (78673/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,1, true⟩, [35, 43, 10, 28, 24, 14], ⟨17, true, (19821/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [36, 44, 11, 29, 10, 61], ⟨127, true, (10469/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [37, 45, 12, 30, 55, 49], ⟨157, true, (61477/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [11, 25, 54, 55, 12, 16], ⟨236, true, (29639/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [12, 26, 55, 56, 58, 30, 4], ⟨468, true, (146331/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 3,4, false⟩, [37, 11, 54, 57, 60, 17], ⟨346, true, (6349/40000)⟩⟩]
def state66 : List Endpoint := [⟨346, true, (6349/40000)⟩, ⟨468, true, (146331/1000000)⟩, ⟨236, true, (29639/250000)⟩, ⟨157, true, (61477/500000)⟩, ⟨127, true, (10469/40000)⟩, ⟨17, true, (19821/125000)⟩, ⟨478, true, (78673/500000)⟩, ⟨467, true, (72377/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 3,5, false⟩, [38, 12, 55, 58, 59, 17], ⟨356, true, (19107/125000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,1, true⟩, [39, 13, 56, 59, 42, 30], ⟨146, false, (608711/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [0, 30, 9, 51, 52, 50, 33], ⟨579, true, (12843/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [40, 31, 11, 6, 65, 64, 3], ⟨347, true, (11347/50000)⟩⟩, ⟨.polynomial 35, [74, 9, 53], ⟨14, true, (43071/125000)⟩⟩, ⟨.polynomial 65, [7, 32, 4], ⟨235, true, (213191/500000)⟩⟩, ⟨.polynomial 37, [8, 31, 63], ⟨237, true, (329369/1000000)⟩⟩, ⟨.polynomial 38, [72, 70, 8], ⟨248, true, (332331/1000000)⟩⟩]
def state67 : List Endpoint := [⟨248, true, (332331/1000000)⟩, ⟨237, true, (329369/1000000)⟩, ⟨235, true, (213191/500000)⟩, ⟨14, true, (43071/125000)⟩, ⟨347, true, (11347/50000)⟩, ⟨579, true, (12843/100000)⟩, ⟨146, false, (608711/1000000)⟩, ⟨356, true, (19107/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 66, [72, 12, 11], ⟨125, true, (477679/1000000)⟩⟩, ⟨.polynomial 39, [73, 32, 6], ⟨259, true, (12133/31250)⟩⟩, ⟨.polynomial 40, [6, 64, 34], ⟨349, true, (429213/1000000)⟩⟩, ⟨.polynomial 42, [69, 66, 23], ⟨139, true, (414859/1000000)⟩⟩, ⟨.polynomial 44, [20, 9, 59], ⟨569, true, (324919/1000000)⟩⟩, ⟨.polynomial 45, [85, 71, 43, 12, 53], ⟨36, true, (22401/200000)⟩⟩, ⟨.polynomial 46, [29, 71, 7, 72, 28], ⟨236, true, (29641/250000)⟩⟩, ⟨.polynomial 3, [76, 70, 4, 73, 53], ⟨346, true, (158727/1000000)⟩⟩]
def state68 : List Endpoint := [⟨346, true, (158727/1000000)⟩, ⟨236, true, (29641/250000)⟩, ⟨36, true, (22401/200000)⟩, ⟨569, true, (324919/1000000)⟩, ⟨139, true, (414859/1000000)⟩, ⟨349, true, (429213/1000000)⟩, ⟨259, true, (12133/31250)⟩, ⟨125, true, (477679/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨346, true, (158727/1000000)⟩, ⟨236, true, (29641/250000)⟩, ⟨36, true, (22401/200000)⟩, ⟨569, true, (324919/1000000)⟩, ⟨139, true, (414859/1000000)⟩, ⟨259, true, (12133/31250)⟩, ⟨125, true, (477679/1000000)⟩, ⟨248, true, (332331/1000000)⟩, ⟨235, true, (213191/500000)⟩, ⟨14, true, (43071/125000)⟩, ⟨347, true, (11347/50000)⟩, ⟨579, true, (12843/100000)⟩, ⟨467, true, (72377/500000)⟩, ⟨67, true, (164219/1000000)⟩, ⟨179, true, (25429/200000)⟩, ⟨456, true, (71631/500000)⟩, ⟨123, true, (370219/1000000)⟩, ⟨137, true, (343333/1000000)⟩, ⟨28, true, (78827/250000)⟩, ⟨25, true, (81727/200000)⟩, ⟨247, true, (188891/1000000)⟩, ⟨138, false, (813446467/1250000000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨124, false, (874729/1000000)⟩, ⟨234, false, (649371693001/1000000000000)⟩, ⟨35, false, (875831/1000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (124169/1000000)⟩, ⟨268, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 23, 25, 27, 29, 31, 32, 37, 38, 42, 55, 56, 57, 59, 60, 61, 62, 64, 65, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 67, [19, 39, 48, 8, 26], ⟨245, true, (193759/1000000)⟩⟩, ⟨.polynomial 47, [50, 39, 10, 17, 25], ⟨13, true, (219619/1000000)⟩⟩, ⟨.polynomial 48, [0, 31, 11, 19, 25], ⟨17, true, (158593/1000000)⟩⟩, ⟨.polynomial 13, [38, 23, 37, 46, 20, 45, 28], ⟨167, true, (78679/500000)⟩⟩, ⟨.polynomial 50, [23, 21, 45, 2, 50, 20, 26], ⟨27, true, (11141/50000)⟩⟩, ⟨.polynomial 69, [45, 3, 49, 21, 23, 40, 26], ⟨26, true, (64677/500000)⟩⟩, ⟨.polynomial 51, [5, 41, 21, 22, 48, 42, 29], ⟨256, true, (155019/1000000)⟩⟩, ⟨.polynomial 52, [6, 24, 37, 23, 48, 45, 29], ⟨247, true, (188959/1000000)⟩⟩]
def state69 : List Endpoint := [⟨247, true, (188959/1000000)⟩, ⟨256, true, (155019/1000000)⟩, ⟨26, true, (64677/500000)⟩, ⟨27, true, (11141/50000)⟩, ⟨167, true, (78679/500000)⟩, ⟨17, true, (158593/1000000)⟩, ⟨13, true, (219619/1000000)⟩, ⟨245, true, (193759/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 53, [50, 25, 20, 24, 0, 43, 31], ⟨267, true, (58929/500000)⟩⟩, ⟨.polynomial 54, [2, 13, 12, 25, 14, 44, 31], ⟨269, true, (63/250)⟩⟩, ⟨.polynomial 70, [18, 24, 16, 41, 26, 21, 32], ⟨279, true, (41727/250000)⟩⟩, ⟨.polynomial 71, [5, 55, 51], ⟨28, true, (157677/500000)⟩⟩, ⟨.polynomial 60, [14, 25, 46], ⟨37, true, (46153/125000)⟩⟩, ⟨.polynomial 72, [15, 57, 46], ⟨38, true, (59601/200000)⟩⟩, ⟨.polynomial 23, [61, 11, 43], ⟨14, true, (344593/1000000)⟩⟩, ⟨.polynomial 24, [16, 57, 15], ⟨234, true, (370291/1000000)⟩⟩]
def state70 : List Endpoint := [⟨234, true, (370291/1000000)⟩, ⟨14, true, (344593/1000000)⟩, ⟨38, true, (59601/200000)⟩, ⟨37, true, (46153/125000)⟩, ⟨28, true, (157677/500000)⟩, ⟨279, true, (41727/250000)⟩, ⟨269, true, (63/250)⟩, ⟨267, true, (58929/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨234, true, (370291/1000000)⟩, ⟨14, true, (344593/1000000)⟩, ⟨38, true, (59601/200000)⟩, ⟨37, true, (46153/125000)⟩, ⟨28, true, (157677/500000)⟩, ⟨279, true, (41727/250000)⟩, ⟨269, true, (63/250)⟩, ⟨267, true, (58929/500000)⟩, ⟨27, true, (11141/50000)⟩, ⟨167, true, (78679/500000)⟩, ⟨13, true, (219619/1000000)⟩, ⟨236, true, (29641/250000)⟩, ⟨248, true, (332331/1000000)⟩, ⟨347, true, (11347/50000)⟩, ⟨579, true, (12843/100000)⟩, ⟨135, false, (875831/1000000)⟩, ⟨134, false, (874729/1000000)⟩, ⟨25, false, (10401972437/15625000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (566531/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 14, 17, 23, 26, 27, 38, 39, 43, 44, 45, 48, 50, 51, 53, 54, 57, 58, 59, 60, 61, 62, 65] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.polynomial 61, [11, 7, 21], ⟨237, true, (164711/500000)⟩⟩, ⟨.polynomial 73, [12, 7, 21], ⟨239, true, (115891/250000)⟩⟩, ⟨.polynomial 74, [27, 7, 16], ⟨259, true, (194169/500000)⟩⟩, ⟨.polynomial 28, [25, 24, 12], ⟨137, true, (171679/500000)⟩⟩, ⟨.polynomial 31, [4], ⟨123, true, (370291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,1, false⟩, [22, 30, 35, 13, 15, 0, 20], ⟨137, false, (548721/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [22, 25, 2, 19, 1, 33], ⟨127, true, (261749/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 2,3, false⟩, [1, 16, 28, 29, 2, 6], ⟨236, true, (11859/100000)⟩⟩]
def state71 : List Endpoint := [⟨236, true, (11859/100000)⟩, ⟨127, true, (261749/1000000)⟩, ⟨137, false, (548721/1000000)⟩, ⟨123, true, (370291/1000000)⟩, ⟨137, true, (171679/500000)⟩, ⟨259, true, (194169/500000)⟩, ⟨239, true, (115891/250000)⟩, ⟨237, true, (164711/500000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-157677/500000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-59601/200000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-344593/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-115891/250000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-332331/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-194169/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-11859/100000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-41727/250000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-46153/125000),[])]
def factor19 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-261749/1000000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (157677/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((157677/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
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
  · have he := hb (⟨38, true, (59601/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((59601/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (344593/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((344593/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (115891/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((115891/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (332331/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((332331/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (194169/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((194169/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (11859/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((11859/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (41727/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((41727/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (46153/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((46153/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (261749/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((261749/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((193557/1000000),(264571/500000)), ((27351/200000),(409361/1000000)), ((150073/250000),(872509/1000000)), ((287161/500000),(872509/1000000)), ((287161/500000),(872509/1000000)), ((287161/500000),(218401/250000)), ((402659/1000000),(713897/1000000)), ((6447/40000),(419597/1000000)), ((30873/100000),(169537/250000)), ((466291/1000000),(390223/500000)), ((386261/500000),1), ((28693/200000),(487959/1000000)), ((27351/200000),(484587/1000000)), ((4669/6250),1)]

def box0 : Box := [((185287/1000000),(66267/125000)), ((134891/1000000),(412267/1000000)), ((119691/200000),(875831/1000000)), ((566531/1000000),(874729/1000000)), ((566531/1000000),(875831/1000000)), ((566531/1000000),(874729/1000000)), ((391757/1000000),(89937/125000)), ((153461/1000000),(85249/200000)), ((11807/40000),(342047/500000)), ((907/2000),(781807/1000000)), ((752293/1000000),1), ((130123/1000000),(24529/50000)), ((134891/1000000),(245757/500000)), ((147597/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(185287/1000000)⟩, ⟨1,1,true,(134891/1000000)⟩, ⟨2,11,true,(130123/1000000)⟩, ⟨3,0,false,(66267/125000)⟩, ⟨4,12,true,(134891/1000000)⟩, ⟨5,1,false,(412267/1000000)⟩, ⟨5,2,true,(119691/200000)⟩, ⟨6,11,false,(24529/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((185287/1000000),(66267/125000)), ((134891/1000000),(412267/1000000)), ((119691/200000),(437551/500000)), ((8949/15625),(874729/1000000)), ((566531/1000000),(875831/1000000)), ((566531/1000000),(218621/250000)), ((391757/1000000),(143401/200000)), ((160211/1000000),(85249/200000)), ((11807/40000),(342047/500000)), ((907/2000),(781807/1000000)), ((382253/500000),1), ((130123/1000000),(24529/50000)), ((134891/1000000),(487493/1000000)), ((184869/250000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(487493/1000000)⟩, ⟨8,2,false,(437551/500000)⟩, ⟨8,10,true,(382253/500000)⟩, ⟨9,3,true,(8949/15625)⟩, ⟨10,5,false,(218621/250000)⟩, ⟨10,13,true,(184869/250000)⟩, ⟨11,7,true,(160211/1000000)⟩, ⟨12,6,false,(143401/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((185287/1000000),(66267/125000)), ((134891/1000000),(412267/1000000)), ((119691/200000),(437551/500000)), ((8949/15625),(218621/250000)), ((566531/1000000),(875831/1000000)), ((566531/1000000),(218621/250000)), ((199829/500000),(143401/200000)), ((160211/1000000),(10541/25000)), ((76369/250000),(681613/1000000)), ((57861/125000),(195413/250000)), ((382253/500000),1), ((130123/1000000),(24529/50000)), ((134891/1000000),(487493/1000000)), ((184869/250000),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(301799/1000000)⟩, ⟨14,9,false,(195413/250000)⟩, ⟨15,7,false,(10541/25000)⟩, ⟨16,6,true,(199829/500000)⟩, ⟨17,8,false,(681613/1000000)⟩, ⟨18,9,true,(57861/125000)⟩, ⟨19,8,true,(76369/250000)⟩, ⟨20,3,false,(218621/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((185287/1000000),(66267/125000)), ((26993/200000),(412267/1000000)), ((119691/200000),(875061/1000000)), ((8949/15625),(437177/500000)), ((566531/1000000),(875061/1000000)), ((8949/15625),(437177/500000)), ((199829/500000),(143401/200000)), ((160211/1000000),(10541/25000)), ((76369/250000),(681613/1000000)), ((57861/125000),(195413/250000)), ((382253/500000),1), ((130123/1000000),(24529/50000)), ((26993/200000),(487493/1000000)), ((184869/250000),1)]
def cutGroup3 : List Cut := [⟨20,5,true,(8949/15625)⟩, ⟨21,4,false,(437551/500000)⟩, ⟨22,2,false,(875061/1000000)⟩, ⟨23,4,false,(875061/1000000)⟩, ⟨24,3,false,(437177/500000)⟩, ⟨25,5,false,(437177/500000)⟩, ⟨26,12,true,(26993/200000)⟩, ⟨27,1,true,(26993/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((192441/1000000),(529761/1000000)), ((136381/1000000),(411497/1000000)), ((119989/200000),(875061/1000000)), ((8949/15625),(437177/500000)), ((8949/15625),(875061/1000000)), ((8949/15625),(437177/500000)), ((199829/500000),(143401/200000)), ((160211/1000000),(10541/25000)), ((76369/250000),(681613/1000000)), ((57861/125000),(195413/250000)), ((382253/500000),1), ((35563/250000),(24529/50000)), ((136381/1000000),(487493/1000000)), ((184869/250000),1)]
def cutGroup4 : List Cut := [⟨28,4,true,(8949/15625)⟩, ⟨0,0,true,(192441/1000000)⟩, ⟨1,1,true,(136381/1000000)⟩, ⟨2,11,true,(35563/250000)⟩, ⟨3,0,false,(529761/1000000)⟩, ⟨4,12,true,(136381/1000000)⟩, ⟨5,1,false,(411497/1000000)⟩, ⟨5,2,true,(119989/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((192441/1000000),(529761/1000000)), ((136381/1000000),(411497/1000000)), ((119989/200000),(872969/1000000)), ((71717/125000),(437177/500000)), ((8949/15625),(875061/1000000)), ((8949/15625),(8741/10000)), ((199829/500000),(143401/200000)), ((160999/1000000),(10541/25000)), ((76369/250000),(681613/1000000)), ((57861/125000),(195413/250000)), ((154279/200000),1), ((35563/250000),(244771/500000)), ((136381/1000000),(486723/1000000)), ((186401/250000),1)]
def cutGroup5 : List Cut := [⟨6,11,false,(244771/500000)⟩, ⟨7,12,false,(486723/1000000)⟩, ⟨8,2,false,(872969/1000000)⟩, ⟨8,10,true,(154279/200000)⟩, ⟨9,3,true,(71717/125000)⟩, ⟨10,5,false,(8741/10000)⟩, ⟨10,13,true,(186401/250000)⟩, ⟨11,7,true,(160999/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((192441/1000000),(529761/1000000)), ((136381/1000000),(411497/1000000)), ((119989/200000),(872969/1000000)), ((71717/125000),(8741/10000)), ((8949/15625),(875061/1000000)), ((8949/15625),(8741/10000)), ((401767/1000000),(714577/1000000)), ((160999/1000000),(26293/62500)), ((61437/200000),(170167/250000)), ((465343/1000000),(390637/500000)), ((154279/200000),1), ((35563/250000),(244771/500000)), ((136381/1000000),(486723/1000000)), ((186401/250000),1)]
def cutGroup6 : List Cut := [⟨12,6,false,(714577/1000000)⟩, ⟨14,9,false,(390637/500000)⟩, ⟨15,7,false,(26293/62500)⟩, ⟨16,6,true,(401767/1000000)⟩, ⟨17,8,false,(170167/250000)⟩, ⟨18,9,true,(465343/1000000)⟩, ⟨19,8,true,(61437/200000)⟩, ⟨20,3,false,(8741/10000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((192441/1000000),(529761/1000000)), ((17063/125000),(411497/1000000)), ((119989/200000),(34917/40000)), ((71717/125000),(174747/200000)), ((8949/15625),(34917/40000)), ((71717/125000),(174747/200000)), ((401767/1000000),(714577/1000000)), ((160999/1000000),(26293/62500)), ((61437/200000),(170167/250000)), ((465343/1000000),(390637/500000)), ((154279/200000),1), ((35563/250000),(244771/500000)), ((17063/125000),(486723/1000000)), ((186401/250000),1)]
def cutGroup7 : List Cut := [⟨20,5,true,(71717/125000)⟩, ⟨21,4,false,(872969/1000000)⟩, ⟨22,2,false,(34917/40000)⟩, ⟨23,4,false,(34917/40000)⟩, ⟨24,3,false,(174747/200000)⟩, ⟨25,5,false,(174747/200000)⟩, ⟨26,12,true,(17063/125000)⟩, ⟨27,1,true,(17063/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((193557/1000000),(264571/500000)), ((17091/125000),(409361/1000000)), ((119989/200000),(34917/40000)), ((71717/125000),(34917/40000)), ((71717/125000),(34917/40000)), ((71717/125000),(174747/200000)), ((401767/1000000),(714577/1000000)), ((160999/1000000),(26293/62500)), ((61437/200000),(170167/250000)), ((465343/1000000),(390637/500000)), ((154279/200000),1), ((28693/200000),(244771/500000)), ((17091/125000),(486723/1000000)), ((186401/250000),1)]
def cutGroup8 : List Cut := [⟨28,3,false,(34917/40000)⟩, ⟨28,4,true,(71717/125000)⟩, ⟨0,0,true,(193557/1000000)⟩, ⟨1,1,true,(17091/125000)⟩, ⟨2,11,true,(28693/200000)⟩, ⟨3,0,false,(264571/500000)⟩, ⟨4,12,true,(17091/125000)⟩, ⟨5,1,false,(409361/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((193557/1000000),(264571/500000)), ((17091/125000),(409361/1000000)), ((150073/250000),(872509/1000000)), ((287161/500000),(34917/40000)), ((71717/125000),(34917/40000)), ((71717/125000),(218419/250000)), ((401767/1000000),(714577/1000000)), ((160999/1000000),(26293/62500)), ((61437/200000),(170167/250000)), ((465343/1000000),(390637/500000)), ((386261/500000),1), ((28693/200000),(487959/1000000)), ((17091/125000),(484587/1000000)), ((4669/6250),1)]
def cutGroup9 : List Cut := [⟨5,2,true,(150073/250000)⟩, ⟨6,11,false,(487959/1000000)⟩, ⟨7,12,false,(484587/1000000)⟩, ⟨8,2,false,(872509/1000000)⟩, ⟨8,10,true,(386261/500000)⟩, ⟨9,3,true,(287161/500000)⟩, ⟨10,5,false,(218419/250000)⟩, ⟨10,13,true,(4669/6250)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((193557/1000000),(264571/500000)), ((17091/125000),(409361/1000000)), ((150073/250000),(872509/1000000)), ((287161/500000),(34917/40000)), ((71717/125000),(34917/40000)), ((71717/125000),(218419/250000)), ((402659/1000000),(713897/1000000)), ((6447/40000),(419597/1000000)), ((30873/100000),(169537/250000)), ((466291/1000000),(390223/500000)), ((386261/500000),1), ((28693/200000),(487959/1000000)), ((17091/125000),(484587/1000000)), ((4669/6250),1)]
def cutGroup10 : List Cut := [⟨11,7,true,(6447/40000)⟩, ⟨12,6,false,(713897/1000000)⟩, ⟨14,9,false,(390223/500000)⟩, ⟨15,7,false,(419597/1000000)⟩, ⟨16,6,true,(402659/1000000)⟩, ⟨17,8,false,(169537/250000)⟩, ⟨18,9,true,(466291/1000000)⟩, ⟨19,8,true,(30873/100000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨20,5,true,(287161/500000)⟩, ⟨21,4,false,(872509/1000000)⟩, ⟨25,5,false,(218401/250000)⟩, ⟨26,12,true,(27351/200000)⟩, ⟨27,1,true,(27351/200000)⟩, ⟨28,3,false,(872509/1000000)⟩, ⟨28,4,true,(287161/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state71, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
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
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  exact coordinate_bounds p hbox hs hstate71


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBPR : OrientHolds false (Bracket.eval W (2,6,8)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmppmpm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFQ hBPR hCPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmppmpmm
