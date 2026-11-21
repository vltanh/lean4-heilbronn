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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmpmpmmp

/-! The scalar contradiction of the BC/FS route Rppmmmpmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmpmpmmpm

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

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (1,7,8) false, Bracket.fact (3,7,9) true, Bracket.fact (6,8,9) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmpmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-3350481327263/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-527270823257/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((5971583153/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((35243483/393756250))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-44983079487/10040000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1229913083173/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-9928760083/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-67037067537/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((332085829473/7843750000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((523224304187/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb17 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (1,7,8) false) :: (Bracket.fact (3,7,9) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .central true, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((10066907969941/15687500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨589, false, (43573826783/63001000000)⟩, ⟨158, false, (12974950107/15750250000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (20227001082179/31375000000000)⟩, ⟨138, false, (16085338175509/25100000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (10434992253/15750250000)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (10066907969941/15687500000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨39, false, (25970901133/31500500000)⟩, ⟨37, false, (522584903/787512500)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (23942480827/50000000000)⟩, ⟨25, false, (33884294933899/50200000000000)⟩, ⟨24, false, (34485310533899/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (10092123417821/31375000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (10155057292821/31375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5620592030059/15687500000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmpmmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (43573826783/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((43573826783/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (12974950107/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((12974950107/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (10925049501/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((10925049501/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (20227001082179/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((20227001082179/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (16085338175509/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((16085338175509/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (10365793997/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10365793997/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,8) false (10434992253/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 7 8 false
              [(-1,[8, 11]), (1,[1, 11]), (1,[9, 10]), (-1,[1, 9])] ((10434992253/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (25970901133/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((25970901133/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (12974950107/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((12974950107/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10365793997/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10365793997/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (10066907969941/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((10066907969941/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (10066907969941/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((10066907969941/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (25970901133/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((25970901133/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (522584903/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((522584903/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (23942480827/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((23942480827/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (33884294933899/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((33884294933899/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (34485310533899/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((34485310533899/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (10092123417821/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-10092123417821/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (10155057292821/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-10155057292821/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (5620592030059/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5620592030059/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,0,2,7,8⟩
def clause : Clause := [[(1,[25, 578]), (-1,[57, 258]), (-1,[58, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,2,4,8,9⟩
def clause : Clause := [[(-1,[247, 789]), (-1,[278, 479]), (1,[279, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 8 3 5 1 9
def clause : Clause := [[(1,[135, 89]), (-1,[159, 38]), (-1,[139, 58]), (-1,[359, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 1 6 8
def clause : Clause := [[(1,[16, 258]), (-1,[168, 25]), (-1,[68, 125]), (-1,[18, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 9 3 4 1 8
def clause : Clause := [[(1,[134, 289]), (-1,[148, 239]), (-1,[138, 249]), (-1,[348, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(-1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (1,[279, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 7 8 3 5 1 9
def clause : Clause := [[(-1,[135, 789]), (-1,[159, 378]), (-1,[139, 578]), (1,[359, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 7 9 3 4 1 8
def clause : Clause := [[(-1,[134, 789]), (1,[148, 379]), (-1,[138, 479]), (-1,[348, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 8 9 0 2 5 7
def clause : Clause := [[(-1,[25, 789]), (-1,[257, 89]), (-1,[57, 289]), (1,[27, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 8 9 0 5 6 7
def clause : Clause := [[(-1,[56, 789]), (-1,[567, 89]), (1,[67, 589]), (-1,[57, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.supportPent (0,1,9,7,8) false
def clause : Clause := [(rel.index facts true).getD []]
end C66

namespace C67
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,9,2)]), (-1,[(9,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,1,8) 6
def clause : Clause := [[(1,[138]), (-1,[136]), (-1,[168]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (1,[346, 137]), (-1,[347, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,3,4,8,9⟩
def clause : Clause := [[(1,[134, 189]), (-1,[138, 149]), (-1,[139, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(1,[357, 167]), (-1,[137, 567]), (-1,[367, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (-1,[178, 245]), (1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 4 1 2 3 7 9
def clause : Clause := [[(-1,[237, 149]), (-1,[379, 124]), (1,[279, 134]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C107

namespace C108
def rel : Relation := Relation.fan (2,7,8) 6
def clause : Clause := [[(1,[278]), (-1,[267]), (-1,[678]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨5,0,6,7,8⟩
def clause : Clause := [[(1,[56, 578]), (-1,[57, 568]), (-1,[58, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,2,3,4,1⟩
def clause : Clause := [[(-1,[237, 147]), (-1,[247, 137]), (1,[127, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(-1,[24, 136]), (1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (-1,[257]), (1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(-1,[136, 378]), (1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨7,3,1,8,9⟩
def clause : Clause := [[(-1,[137, 789]), (-1,[378, 179]), (1,[379, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 3 6 0 2 1 7
def clause : Clause := [[(-1,[12, 367]), (1,[127, 36]), (-1,[17, 236]), (-1,[27, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 3 9 2 1 6 7
def clause : Clause := [[(-1,[126, 379]), (1,[167, 239]), (-1,[267, 139]), (-1,[127, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (-1,[137, 456]), (1,[347, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 6 9 2 4 1 7
def clause : Clause := [[(-1,[124, 679]), (-1,[147, 269]), (1,[127, 469]), (-1,[247, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.supportQuad (4,2,7,5) [6] false 0
def clause : Clause := [(rel.index facts true).getD []]
end C139

namespace C140
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨3,1,7,8,9⟩
def clause : Clause := [[(1,[137, 389]), (-1,[138, 379]), (-1,[139, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨6,2,4,5,1⟩
def clause : Clause := [[(-1,[246, 156]), (-1,[256, 146]), (1,[126, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,2,4,5,7⟩
def clause : Clause := [[(-1,[246, 567]), (-1,[256, 467]), (1,[267, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,3,4,5,7⟩
def clause : Clause := [[(-1,[346, 567]), (1,[356, 467]), (-1,[367, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,2,3,1,6⟩
def clause : Clause := [[(1,[237, 167]), (-1,[127, 367]), (-1,[267, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨7,2,3,1,9⟩
def clause : Clause := [[(-1,[237, 179]), (-1,[127, 379]), (1,[279, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(1,[347, 157]), (-1,[357, 147]), (-1,[137, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(-1,[347, 789]), (-1,[378, 479]), (1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(-1,[457, 679]), (1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(-1,[157, 678]), (-1,[567, 178]), (1,[578, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 2 5 3 4 6 7
def clause : Clause := [[(-1,[346, 257]), (1,[467, 235]), (-1,[367, 245]), (-1,[347, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 2 5 3 4 7 8
def clause : Clause := [[(1,[347, 258]), (-1,[478, 235]), (-1,[378, 245]), (-1,[348, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 3 1 4 5 6 7
def clause : Clause := [[(-1,[456, 137]), (-1,[567, 134]), (1,[467, 135]), (1,[457, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 3 1 4 7 8 9
def clause : Clause := [[(-1,[478, 139]), (-1,[789, 134]), (1,[489, 137]), (-1,[479, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 3 9 4 5 6 7
def clause : Clause := [[(-1,[456, 379]), (-1,[567, 349]), (1,[467, 359]), (-1,[457, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 4 1 3 7 8 9
def clause : Clause := [[(-1,[378, 149]), (-1,[789, 134]), (-1,[389, 147]), (1,[379, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 4 7 3 1 6 9
def clause : Clause := [[(-1,[136, 479]), (1,[169, 347]), (-1,[369, 147]), (-1,[139, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 1 6 5 7 8 9
def clause : Clause := [[(-1,[578, 169]), (-1,[789, 156]), (1,[589, 167]), (-1,[579, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(1,[134, 689]), (-1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.affine (4,5,1,6)
def clause : Clause := [[(1,[145]), (1,[146]), (-1,[456]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,8) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C68.terms (by
      have h := p.upper_area.1
      norm_num [C68.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C69.terms (by
      have h := p.upper_area.2
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C70.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C70.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C71.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C72.terms (by
      have hS := p.triangle_spread (i := 4) (j := 6) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 9) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 9) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C73.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C74.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 1) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (4,2,7,5) [6] false 0 (by decide +kernel) (by decide +kernel),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 65], ⟨167, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [17, 73, 45], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [17, 74, 42], ⟨279, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [12, 57, 47], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [102, 93, 100, 98, 32], ⟨13, true, (108433/1000000)⟩⟩, ⟨.polynomial 5, [103, 91, 102, 97, 31], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [100, 87, 98, 94, 27], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [93, 90, 92, 91, 27], ⟨15, true, (103239/1000000)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (108433/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨279, false, (100899/200000)⟩, ⟨127, false, (100899/200000)⟩, ⟨167, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 74, 79, 77, 25], ⟨269, true, (141011/1000000)⟩⟩, ⟨.polynomial 9, [107, 67, 4, 89, 35], ⟨123, true, (13519/125000)⟩⟩, ⟨.polynomial 10, [108, 67, 104, 87, 29], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 11, [1, 71, 88, 72, 16], ⟨234, true, (14551/125000)⟩⟩, ⟨.polynomial 12, [74, 65, 72, 70, 21], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 13, [71, 63, 69, 68, 17], ⟨356, true, (140361/1000000)⟩⟩, ⟨.polynomial 14, [2, 58, 86, 75, 30], ⟨347, true, (233261/1000000)⟩⟩, ⟨.polynomial 15, [87, 57, 86, 59, 31], ⟨479, true, (103239/1000000)⟩⟩]
def state1 : List Endpoint := [⟨479, true, (103239/1000000)⟩, ⟨347, true, (233261/1000000)⟩, ⟨356, true, (140361/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨234, true, (14551/125000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (13519/125000)⟩, ⟨269, true, (141011/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [110, 84, 103, 96, 44], ⟨357, true, (6703/50000)⟩⟩, ⟨.polynomial 17, [104, 84, 103, 85, 45], ⟨578, true, (6703/50000)⟩⟩, ⟨.polynomial 18, [10, 52, 104, 56, 19], ⟨59, true, (3541/31250)⟩⟩, ⟨.polynomial 19, [115, 61, 102, 93, 41], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 20, [10, 64, 94, 74, 29], ⟨127, true, (46477/200000)⟩⟩, ⟨.polynomial 21, [79, 65, 75, 69, 30], ⟨157, true, (2259/20000)⟩⟩, ⟨.polynomial 22, [83, 60, 74, 70, 29], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 23, [116, 67, 113, 77, 19], ⟨17, true, (102863/1000000)⟩⟩]
def state2 : List Endpoint := [⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (46477/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨59, true, (3541/31250)⟩, ⟨578, true, (6703/50000)⟩, ⟨357, true, (6703/50000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [96, 54, 87, 8, 21], ⟨478, true, (4341/40000)⟩⟩, ⟨.polynomial 25, [63, 14, 77, 111, 81, 109, 32], ⟨89, true, (10001/31250)⟩⟩, ⟨.polynomial 26, [59, 123, 107, 96, 110, 95, 39], ⟨16, true, (103441/1000000)⟩⟩, ⟨.polynomial 27, [88, 92, 71, 106, 81, 100, 23], ⟨126, true, (196509/1000000)⟩⟩, ⟨.polynomial 28, [71, 104, 81, 99, 88, 8, 37], ⟨289, true, (10001/31250)⟩⟩, ⟨.polynomial 29, [117, 81, 65, 24, 10, 84, 36], ⟨69, true, (33837/250000)⟩⟩, ⟨.polynomial 30, [104, 81, 74, 109, 102, 85, 28], ⟨346, true, (196509/1000000)⟩⟩, ⟨.polynomial 31, [119, 80, 112, 14, 117, 82, 56], ⟨568, true, (155151/1000000)⟩⟩]
def state3 : List Endpoint := [⟨568, true, (155151/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨69, true, (33837/250000)⟩, ⟨289, true, (10001/31250)⟩, ⟨126, true, (196509/1000000)⟩, ⟨16, true, (103441/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨478, true, (4341/40000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨568, true, (155151/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨69, true, (33837/250000)⟩, ⟨289, true, (10001/31250)⟩, ⟨126, true, (196509/1000000)⟩, ⟨16, true, (103441/1000000)⟩, ⟨89, true, (10001/31250)⟩, ⟨478, true, (4341/40000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨157, true, (2259/20000)⟩, ⟨127, true, (46477/200000)⟩, ⟨129, true, (243/2500)⟩, ⟨578, true, (6703/50000)⟩, ⟨479, true, (103239/1000000)⟩, ⟨347, true, (233261/1000000)⟩, ⟨356, true, (140361/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (141011/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨167, false, (55329/200000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (20227001082179/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (10434992253/15750250000)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨39, false, (25970901133/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (23942480827/50000000000)⟩, ⟨25, false, (33884294933899/50200000000000)⟩, ⟨24, false, (34485310533899/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (10092123417821/31375000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (10155057292821/31375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 23, 25, 26, 31, 32, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 53, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 76, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 100, 101, 103, 104, 105, 106, 107, 109, 110, 112, 113, 114, 115, 118, 119, 120, 122, 123, 127, 128, 129, 130] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [56, 82, 11, 69, 78, 64, 36], ⟨378, true, (61667/500000)⟩⟩, ⟨.polynomial 33, [82, 62, 77, 69, 80, 67, 38], ⟨456, true, (27223/250000)⟩⟩, ⟨.polynomial 34, [86, 58, 77, 72, 85, 62, 38], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 35, [75, 12, 49, 83, 6, 59, 28], ⟨279, true, (167091/1000000)⟩⟩, ⟨.polynomial 36, [20, 91, 94, 67, 24, 57, 46], ⟨169, true, (3583/31250)⟩⟩, ⟨.polynomial 37, [22, 91, 93, 67, 23, 57, 47], ⟨678, true, (47967/500000)⟩⟩, ⟨.polynomial 38, [86, 53, 15, 80, 18, 61, 41], ⟨167, true, (47967/500000)⟩⟩, ⟨.polynomial 39, [78, 0, 67, 69, 77, 59, 35], ⟨467, true, (100259/1000000)⟩⟩]
def state4 : List Endpoint := [⟨467, true, (100259/1000000)⟩, ⟨167, true, (47967/500000)⟩, ⟨678, true, (47967/500000)⟩, ⟨169, true, (3583/31250)⟩, ⟨279, true, (167091/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨456, true, (27223/250000)⟩, ⟨378, true, (61667/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [62, 69, 72, 59, 25, 3, 36], ⟨689, true, (68857/500000)⟩⟩, ⟨.polynomial 41, [76, 55, 62, 8, 72, 22, 36], ⟨178, true, (150619/1000000)⟩⟩, ⟨.polynomial 42, [80, 56, 74, 24, 79, 58, 35], ⟨379, true, (135453/1000000)⟩⟩, ⟨.polynomial 43, [106, 57, 86, 17, 100, 14, 34], ⟨27, true, (6179/50000)⟩⟩, ⟨.polynomial 44, [102, 58, 64, 18, 101, 3, 35], ⟨67, true, (19813/200000)⟩⟩, ⟨.polynomial 45, [33, 0, 75], ⟨37, true, (36913/125000)⟩⟩, ⟨.polynomial 46, [105, 22, 70], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 47, [104, 2, 67], ⟨56, true, (57013/200000)⟩⟩]
def state5 : List Endpoint := [⟨56, true, (57013/200000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (36913/125000)⟩, ⟨67, true, (19813/200000)⟩, ⟨27, true, (6179/50000)⟩, ⟨379, true, (135453/1000000)⟩, ⟨178, true, (150619/1000000)⟩, ⟨689, true, (68857/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [105, 55, 29], ⟨78, false, (129887/200000)⟩⟩, ⟨.polynomial 49, [22, 102, 66], ⟨18, true, (289441/1000000)⟩⟩, ⟨.polynomial 50, [5, 103, 12], ⟨78, true, (287999/1000000)⟩⟩, ⟨.polynomial 51, [98, 95, 17], ⟨245, true, (73723/250000)⟩⟩, ⟨.polynomial 52, [56, 99, 24], ⟨146, false, (293493/500000)⟩⟩, ⟨.polynomial 53, [57, 32, 77], ⟨247, false, (55111/100000)⟩⟩, ⟨.polynomial 54, [101, 96, 14], ⟨247, true, (286259/1000000)⟩⟩, ⟨.polynomial 55, [99, 96, 23], ⟨258, true, (341151/1000000)⟩⟩]
def state6 : List Endpoint := [⟨258, true, (341151/1000000)⟩, ⟨247, true, (286259/1000000)⟩, ⟨247, false, (55111/100000)⟩, ⟨146, false, (293493/500000)⟩, ⟨245, true, (73723/250000)⟩, ⟨78, true, (287999/1000000)⟩, ⟨18, true, (289441/1000000)⟩, ⟨78, false, (129887/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [98, 97, 18], ⟨278, true, (140967/500000)⟩⟩, ⟨.polynomial 57, [55, 40, 81], ⟨137, false, (275117/500000)⟩⟩, ⟨.polynomial 58, [23, 15, 76], ⟨359, true, (185503/500000)⟩⟩, ⟨.polynomial 59, [92, 89, 20], ⟨137, true, (140967/500000)⟩⟩, ⟨.polynomial 60, [93, 89, 23], ⟨139, true, (18791/62500)⟩⟩, ⟨.polynomial 61, [85, 21, 22], ⟨146, true, (289193/1000000)⟩⟩, ⟨.polynomial 62, [86, 37, 20], ⟨148, true, (22009/62500)⟩⟩, ⟨.polynomial 63, [38, 45, 77], ⟨489, true, (76191/250000)⟩⟩]
def state7 : List Endpoint := [⟨489, true, (76191/250000)⟩, ⟨148, true, (22009/62500)⟩, ⟨146, true, (289193/1000000)⟩, ⟨139, true, (18791/62500)⟩, ⟨137, true, (140967/500000)⟩, ⟨359, true, (185503/500000)⟩, ⟨137, false, (275117/500000)⟩, ⟨278, true, (140967/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [42, 84, 25], ⟨156, true, (75471/250000)⟩⟩, ⟨.polynomial 65, [116, 7], ⟨123, true, (16117/125000)⟩⟩, ⟨.polynomial 66, [16, 17], ⟨17, true, (52847/500000)⟩⟩, ⟨.polynomial 67, [118, 13], ⟨234, true, (128697/1000000)⟩⟩, ⟨.polynomial 68, [106], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 69, [104], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [83, 117, 130, 131, 82, 78], ⟨56, false, (579103/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [83, 114, 128, 27, 135, 81], ⟨37, false, (622153/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, false, (622153/1000000)⟩, ⟨56, false, (579103/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨234, true, (128697/1000000)⟩, ⟨17, true, (52847/500000)⟩, ⟨123, true, (16117/125000)⟩, ⟨156, true, (75471/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, false, (622153/1000000)⟩, ⟨56, false, (579103/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨234, true, (128697/1000000)⟩, ⟨17, true, (52847/500000)⟩, ⟨123, true, (16117/125000)⟩, ⟨156, true, (75471/250000)⟩, ⟨489, true, (76191/250000)⟩, ⟨148, true, (22009/62500)⟩, ⟨146, true, (289193/1000000)⟩, ⟨139, true, (18791/62500)⟩, ⟨137, true, (140967/500000)⟩, ⟨359, true, (185503/500000)⟩, ⟨278, true, (140967/500000)⟩, ⟨258, true, (341151/1000000)⟩, ⟨247, true, (286259/1000000)⟩, ⟨247, false, (55111/100000)⟩, ⟨146, false, (293493/500000)⟩, ⟨245, true, (73723/250000)⟩, ⟨78, true, (287999/1000000)⟩, ⟨18, true, (289441/1000000)⟩, ⟨56, true, (57013/200000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (36913/125000)⟩, ⟨67, true, (19813/200000)⟩, ⟨27, true, (6179/50000)⟩, ⟨379, true, (135453/1000000)⟩, ⟨178, true, (150619/1000000)⟩, ⟨467, true, (100259/1000000)⟩, ⟨279, true, (167091/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨378, true, (61667/500000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨69, true, (33837/250000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (46477/200000)⟩, ⟨356, true, (140361/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨269, true, (141011/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨167, false, (55329/200000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (20227001082179/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨278, false, (10434992253/15750250000)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨39, false, (25970901133/31500500000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (23942480827/50000000000)⟩, ⟨25, false, (33884294933899/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 36, 37, 39, 41, 42, 44, 49, 51, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 92, 93, 96, 97, 98, 99, 100, 101, 102, 104, 105, 107, 109, 110, 111, 113, 114, 115, 116, 117, 119, 122, 123, 125, 127, 128, 129, 131, 132, 134, 136] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [66, 86, 95, 26, 43, 61], ⟨78, false, (310371/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [67, 87, 96, 27, 95, 16], ⟨578, true, (142623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 40, 24, 44, 95, 13, 72], ⟨169, true, (20067/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 34, 98, 27, 96, 14, 73], ⟨179, true, (115033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [4, 81, 29, 46, 98, 43, 2], ⟨568, true, (204729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [68, 81, 39, 47, 25, 37, 72], ⟨678, true, (4799/40000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [7, 75, 31, 101, 100, 1], ⟨578, true, (144329/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [6, 1, 99, 32, 106, 98, 97], ⟨236, true, (60433/500000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (60433/500000)⟩, ⟨578, true, (144329/1000000)⟩, ⟨678, true, (4799/40000)⟩, ⟨568, true, (204729/1000000)⟩, ⟨179, true, (115033/1000000)⟩, ⟨169, true, (20067/125000)⟩, ⟨578, true, (142623/1000000)⟩, ⟨78, false, (310371/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [67, 84, 49, 0, 22, 40, 75], ⟨678, true, (24403/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [67, 19, 44, 98, 99, 90, 87], ⟨368, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [68, 81, 47, 26, 68], ⟨127, false, (124309/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [69, 82, 48, 27, 15, 93], ⟨347, true, (30039/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [70, 83, 49, 28, 18, 64], ⟨137, false, (96711/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [71, 84, 50, 29, 103, 94, 91], ⟨378, true, (76873/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [72, 85, 51, 30, 102, 50], ⟨479, true, (4421/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [32, 44, 100, 104, 113, 38, 20], ⟨16, true, (64097/500000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (64097/500000)⟩, ⟨479, true, (4421/40000)⟩, ⟨378, true, (76873/500000)⟩, ⟨137, false, (96711/200000)⟩, ⟨347, true, (30039/125000)⟩, ⟨127, false, (124309/250000)⟩, ⟨368, true, (22547/200000)⟩, ⟨678, true, (24403/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [71, 84, 100, 51, 46, 12, 83], ⟨679, true, (51921/500000)⟩⟩, ⟨.barycentric ⟨(2,8,7), 6, 4,5, false⟩, [71, 8, 101, 102, 36, 91, 90], ⟨456, true, (130181/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [70, 28, 97, 51, 20, 21], ⟨456, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [71, 90, 31, 7, 21, 22], ⟨457, false, (51893/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [72, 91, 32, 8, 100, 95], ⟨157, true, (113363/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [73, 92, 33, 9, 34, 93, 91], ⟨579, true, (122497/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [72, 1, 34, 53, 103, 95, 31], ⟨478, true, (135147/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [71, 20, 99, 102, 104, 32, 31], ⟨468, true, (160931/1000000)⟩⟩]
def state11 : List Endpoint := [⟨468, true, (160931/1000000)⟩, ⟨478, true, (135147/1000000)⟩, ⟨579, true, (122497/1000000)⟩, ⟨157, true, (113363/1000000)⟩, ⟨457, false, (51893/250000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨456, true, (130181/1000000)⟩, ⟨679, true, (51921/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨468, true, (160931/1000000)⟩, ⟨478, true, (135147/1000000)⟩, ⟨579, true, (122497/1000000)⟩, ⟨157, true, (113363/1000000)⟩, ⟨457, false, (51893/250000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨456, true, (130181/1000000)⟩, ⟨679, true, (51921/500000)⟩, ⟨16, true, (64097/500000)⟩, ⟨479, true, (4421/40000)⟩, ⟨378, true, (76873/500000)⟩, ⟨137, false, (96711/200000)⟩, ⟨347, true, (30039/125000)⟩, ⟨127, false, (124309/250000)⟩, ⟨368, true, (22547/200000)⟩, ⟨678, true, (24403/200000)⟩, ⟨236, true, (60433/500000)⟩, ⟨578, true, (144329/1000000)⟩, ⟨568, true, (204729/1000000)⟩, ⟨179, true, (115033/1000000)⟩, ⟨169, true, (20067/125000)⟩, ⟨37, false, (622153/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨234, true, (128697/1000000)⟩, ⟨123, true, (16117/125000)⟩, ⟨156, true, (75471/250000)⟩, ⟨148, true, (22009/62500)⟩, ⟨146, true, (289193/1000000)⟩, ⟨139, true, (18791/62500)⟩, ⟨247, true, (286259/1000000)⟩, ⟨146, false, (293493/500000)⟩, ⟨18, true, (289441/1000000)⟩, ⟨56, true, (57013/200000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨379, true, (135453/1000000)⟩, ⟨178, true, (150619/1000000)⟩, ⟨467, true, (100259/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨167, false, (55329/200000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (20227001082179/31375000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (23942480827/50000000000)⟩, ⟨25, false, (33884294933899/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 26, 28, 30, 31, 33, 34, 35, 40, 42, 45, 46, 47, 51, 52, 53, 55, 57, 60, 63, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 116, 117, 119, 120, 121, 122, 123] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [46, 20, 72, 74, 48, 66], ⟨156, false, (610199/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [45, 64, 10, 2, 34, 32, 86], ⟨17, true, (150561/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [46, 65, 11, 3, 40, 16, 74], ⟨367, true, (55011/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [47, 66, 12, 4, 30, 67, 23], ⟨167, true, (132463/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [3, 0, 69, 7, 73, 30, 4], ⟨478, true, (36279/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,1, true⟩, [48, 68, 7, 22, 80, 78, 33], ⟨137, true, (339321/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [49, 69, 8, 23, 31, 70, 26], ⟨167, true, (6759/50000)⟩⟩, ⟨.polynomial 70, [4, 72], ⟨35, true, (44367/62500)⟩⟩]
def state12 : List Endpoint := [⟨35, true, (44367/62500)⟩, ⟨167, true, (6759/50000)⟩, ⟨137, true, (339321/1000000)⟩, ⟨478, true, (36279/250000)⟩, ⟨167, true, (132463/1000000)⟩, ⟨367, true, (55011/500000)⟩, ⟨17, true, (150561/1000000)⟩, ⟨156, false, (610199/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 71, [73, 23], ⟨58, true, (144373/200000)⟩⟩, ⟨.polynomial 0, [88, 2], ⟨124, true, (73503/100000)⟩⟩, ⟨.polynomial 72, [89, 17], ⟨249, true, (175923/250000)⟩⟩, ⟨.polynomial 73, [8, 47], ⟨134, true, (717131/1000000)⟩⟩, ⟨.polynomial 74, [9, 77], ⟨135, true, (44367/62500)⟩⟩, ⟨.polynomial 75, [100, 11, 80], ⟨14, true, (336561/1000000)⟩⟩, ⟨.polynomial 76, [22, 98, 78], ⟨18, true, (157097/500000)⟩⟩, ⟨.polynomial 77, [31, 94, 12], ⟨237, true, (20243/62500)⟩⟩]
def state13 : List Endpoint := [⟨237, true, (20243/62500)⟩, ⟨18, true, (157097/500000)⟩, ⟨14, true, (336561/1000000)⟩, ⟨135, true, (44367/62500)⟩, ⟨134, true, (717131/1000000)⟩, ⟨249, true, (175923/250000)⟩, ⟨124, true, (73503/100000)⟩, ⟨58, true, (144373/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 78, [98, 97, 22], ⟨245, true, (316181/1000000)⟩⟩, ⟨.polynomial 79, [98, 95, 35], ⟨258, true, (390729/1000000)⟩⟩, ⟨.polynomial 3, [68, 12, 85], ⟨347, false, (222087/500000)⟩⟩, ⟨.polynomial 80, [31, 53, 28], ⟨349, true, (48629/100000)⟩⟩, ⟨.polynomial 81, [57, 54, 22], ⟨359, true, (400503/1000000)⟩⟩, ⟨.polynomial 82, [95, 35, 85], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 83, [96, 94, 42], ⟨139, true, (43317/125000)⟩⟩, ⟨.polynomial 84, [90, 18, 58], ⟨148, true, (77747/200000)⟩⟩]
def state14 : List Endpoint := [⟨148, true, (77747/200000)⟩, ⟨139, true, (43317/125000)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (400503/1000000)⟩, ⟨349, true, (48629/100000)⟩, ⟨347, false, (222087/500000)⟩, ⟨258, true, (390729/1000000)⟩, ⟨245, true, (316181/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 85, [60, 33, 31], ⟨469, true, (157313/500000)⟩⟩, ⟨.polynomial 86, [28, 42, 60], ⟨158, true, (408311/1000000)⟩⟩, ⟨.polynomial 87, [91, 28, 33], ⟨569, true, (319339/1000000)⟩⟩, ⟨.polynomial 6, [19, 111, 68, 59, 85], ⟨36, true, (106933/1000000)⟩⟩, ⟨.polynomial 10, [118, 68, 20, 111, 85], ⟨38, true, (813/8000)⟩⟩, ⟨.polynomial 12, [106, 7, 105, 16, 79], ⟨358, true, (23483/200000)⟩⟩, ⟨.polynomial 88, [18, 27, 42, 104, 41], ⟨346, true, (41877/200000)⟩⟩, ⟨.polynomial 89, [18, 28, 68, 105, 42], ⟨356, true, (188931/1000000)⟩⟩]
def state15 : List Endpoint := [⟨356, true, (188931/1000000)⟩, ⟨346, true, (41877/200000)⟩, ⟨358, true, (23483/200000)⟩, ⟨38, true, (813/8000)⟩, ⟨36, true, (106933/1000000)⟩, ⟨569, true, (319339/1000000)⟩, ⟨158, true, (408311/1000000)⟩, ⟨469, true, (157313/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨356, true, (188931/1000000)⟩, ⟨346, true, (41877/200000)⟩, ⟨358, true, (23483/200000)⟩, ⟨38, true, (813/8000)⟩, ⟨36, true, (106933/1000000)⟩, ⟨569, true, (319339/1000000)⟩, ⟨158, true, (408311/1000000)⟩, ⟨469, true, (157313/500000)⟩, ⟨148, true, (77747/200000)⟩, ⟨139, true, (43317/125000)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (400503/1000000)⟩, ⟨349, true, (48629/100000)⟩, ⟨347, false, (222087/500000)⟩, ⟨258, true, (390729/1000000)⟩, ⟨245, true, (316181/1000000)⟩, ⟨237, true, (20243/62500)⟩, ⟨18, true, (157097/500000)⟩, ⟨14, true, (336561/1000000)⟩, ⟨135, true, (44367/62500)⟩, ⟨134, true, (717131/1000000)⟩, ⟨249, true, (175923/250000)⟩, ⟨124, true, (73503/100000)⟩, ⟨58, true, (144373/200000)⟩, ⟨167, true, (6759/50000)⟩, ⟨137, true, (339321/1000000)⟩, ⟨367, true, (55011/500000)⟩, ⟨468, true, (160931/1000000)⟩, ⟨457, false, (51893/250000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨679, true, (51921/500000)⟩, ⟨378, true, (76873/500000)⟩, ⟨137, false, (96711/200000)⟩, ⟨127, false, (124309/250000)⟩, ⟨678, true, (24403/200000)⟩, ⟨568, true, (204729/1000000)⟩, ⟨179, true, (115033/1000000)⟩, ⟨169, true, (20067/125000)⟩, ⟨37, false, (622153/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨234, true, (128697/1000000)⟩, ⟨123, true, (16117/125000)⟩, ⟨247, true, (286259/1000000)⟩, ⟨146, false, (293493/500000)⟩, ⟨56, true, (57013/200000)⟩, ⟨379, true, (135453/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨167, false, (55329/200000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨27, false, (23942480827/50000000000)⟩, ⟨25, false, (33884294933899/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 32, 36, 37, 39, 42, 43, 45, 47, 50, 51, 52, 53, 54, 55, 56, 61, 62, 64, 66, 71, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 90, [40, 72, 15, 77, 39], ⟨248, true, (16901/125000)⟩⟩, ⟨.polynomial 15, [43, 47, 22, 71, 60], ⟨479, true, (111553/1000000)⟩⟩, ⟨.polynomial 17, [88, 16, 25, 82, 67], ⟨578, true, (153293/1000000)⟩⟩, ⟨.polynomial 20, [44, 73, 25, 28, 57], ⟨127, true, (74559/250000)⟩⟩, ⟨.polynomial 21, [23, 74, 29, 78, 58], ⟨157, true, (61567/500000)⟩⟩, ⟨.polynomial 22, [25, 74, 14, 79, 57], ⟨149, true, (3123/25000)⟩⟩, ⟨.polynomial 91, [16, 0, 15, 14, 60], ⟨189, true, (196269/1000000)⟩⟩, ⟨.polynomial 92, [95, 88, 51, 89, 36], ⟨26, true, (6427/50000)⟩⟩]
def state16 : List Endpoint := [⟨26, true, (6427/50000)⟩, ⟨189, true, (196269/1000000)⟩, ⟨149, true, (3123/25000)⟩, ⟨157, true, (61567/500000)⟩, ⟨127, true, (74559/250000)⟩, ⟨578, true, (153293/1000000)⟩, ⟨479, true, (111553/1000000)⟩, ⟨248, true, (16901/125000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 93, [90, 8, 89, 9, 37], ⟨236, true, (5417/40000)⟩⟩, ⟨.polynomial 94, [91, 44, 90, 36, 38], ⟨268, true, (62161/500000)⟩⟩, ⟨.polynomial 95, [92, 15, 91, 17, 39], ⟨269, true, (43109/200000)⟩⟩, ⟨.polynomial 96, [98, 91, 97, 53, 39], ⟨27, true, (84961/500000)⟩⟩, ⟨.polynomial 96, [76, 40, 99, 92, 54], ⟨57, false, (31701/100000)⟩⟩, ⟨.polynomial 97, [38, 81, 39, 8, 60], ⟨357, true, (1019/6250)⟩⟩, ⟨.polynomial 25, [83, 17, 23, 37, 25, 31, 66], ⟨89, true, (1759/4000)⟩⟩, ⟨.polynomial 98, [81, 37, 8, 57, 51, 14, 73], ⟨178, true, (31967/200000)⟩⟩]
def state17 : List Endpoint := [⟨178, true, (31967/200000)⟩, ⟨89, true, (1759/4000)⟩, ⟨357, true, (1019/6250)⟩, ⟨57, false, (31701/100000)⟩, ⟨27, true, (84961/500000)⟩, ⟨269, true, (43109/200000)⟩, ⟨268, true, (62161/500000)⟩, ⟨236, true, (5417/40000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 99, [86, 30, 0, 31, 24, 96, 73], ⟨478, true, (74773/500000)⟩⟩, ⟨.polynomial 27, [37, 96, 87, 8, 42, 99, 30], ⟨126, true, (15597/62500)⟩⟩, ⟨.polynomial 30, [40, 44, 88, 9, 60, 94, 51], ⟨346, true, (241507/1000000)⟩⟩, ⟨.polynomial 31, [63, 50, 103, 5, 42, 45, 57], ⟨568, true, (222471/1000000)⟩⟩, ⟨.polynomial 33, [35, 95, 101, 32, 102, 31, 80], ⟨456, true, (4643/31250)⟩⟩, ⟨.polynomial 33, [36, 96, 102, 33, 103, 32, 50], ⟨239, true, (81801/200000)⟩⟩, ⟨.polynomial 100, [104, 67, 101, 34, 64, 97, 82], ⟨467, true, (22429/200000)⟩⟩, ⟨.polynomial 101, [39, 17, 68, 45, 1, 93, 77], ⟨279, true, (203149/1000000)⟩⟩]
def state18 : List Endpoint := [⟨279, true, (203149/1000000)⟩, ⟨467, true, (22429/200000)⟩, ⟨239, true, (81801/200000)⟩, ⟨456, true, (4643/31250)⟩, ⟨568, true, (222471/1000000)⟩, ⟨346, true, (241507/1000000)⟩, ⟨126, true, (15597/62500)⟩, ⟨478, true, (74773/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 102, [24, 94, 92, 44, 50, 98, 67], ⟨357, true, (83351/500000)⟩⟩, ⟨.polynomial 40, [31, 100, 35, 30, 27, 62, 77], ⟨689, true, (173669/1000000)⟩⟩, ⟨.polynomial 41, [45, 92, 95, 57, 35, 23, 77], ⟨178, true, (177211/1000000)⟩⟩, ⟨.polynomial 42, [47, 93, 37, 25, 104, 63, 77], ⟨379, true, (29407/200000)⟩⟩, ⟨.polynomial 44, [72, 94, 96, 13, 114, 2, 76], ⟨67, true, (120813/1000000)⟩⟩, ⟨.polynomial 103, [21, 117, 111], ⟨24, true, (15727/50000)⟩⟩, ⟨.polynomial 104, [93, 116, 5], ⟨37, false, (616793/1000000)⟩⟩, ⟨.polynomial 45, [35, 2, 57], ⟨37, true, (42221/125000)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (42221/125000)⟩, ⟨37, false, (616793/1000000)⟩, ⟨24, true, (15727/50000)⟩, ⟨67, true, (120813/1000000)⟩, ⟨379, true, (29407/200000)⟩, ⟨178, true, (177211/1000000)⟩, ⟨689, true, (173669/1000000)⟩, ⟨357, true, (83351/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨37, true, (42221/125000)⟩, ⟨37, false, (616793/1000000)⟩, ⟨24, true, (15727/50000)⟩, ⟨67, true, (120813/1000000)⟩, ⟨379, true, (29407/200000)⟩, ⟨178, true, (177211/1000000)⟩, ⟨357, true, (83351/500000)⟩, ⟨279, true, (203149/1000000)⟩, ⟨467, true, (22429/200000)⟩, ⟨456, true, (4643/31250)⟩, ⟨568, true, (222471/1000000)⟩, ⟨346, true, (241507/1000000)⟩, ⟨126, true, (15597/62500)⟩, ⟨478, true, (74773/500000)⟩, ⟨57, false, (31701/100000)⟩, ⟨27, true, (84961/500000)⟩, ⟨269, true, (43109/200000)⟩, ⟨268, true, (62161/500000)⟩, ⟨236, true, (5417/40000)⟩, ⟨149, true, (3123/25000)⟩, ⟨157, true, (61567/500000)⟩, ⟨127, true, (74559/250000)⟩, ⟨479, true, (111553/1000000)⟩, ⟨248, true, (16901/125000)⟩, ⟨356, true, (188931/1000000)⟩, ⟨358, true, (23483/200000)⟩, ⟨36, true, (106933/1000000)⟩, ⟨569, true, (319339/1000000)⟩, ⟨139, true, (43317/125000)⟩, ⟨138, true, (59747/200000)⟩, ⟨18, true, (157097/500000)⟩, ⟨14, true, (336561/1000000)⟩, ⟨135, true, (44367/62500)⟩, ⟨134, true, (717131/1000000)⟩, ⟨249, true, (175923/250000)⟩, ⟨58, true, (144373/200000)⟩, ⟨167, true, (6759/50000)⟩, ⟨137, true, (339321/1000000)⟩, ⟨367, true, (55011/500000)⟩, ⟨679, true, (51921/500000)⟩, ⟨378, true, (76873/500000)⟩, ⟨137, false, (96711/200000)⟩, ⟨678, true, (24403/200000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (33884294933899/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 26, 27, 28, 30, 31, 32, 34, 36, 37, 41, 42, 49, 50, 51, 52, 53, 55, 56, 57, 58, 62, 63, 64, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 47, [79, 3, 62], ⟨56, true, (306813/1000000)⟩⟩, ⟨.polynomial 105, [19, 73, 39], ⟨237, true, (338447/1000000)⟩⟩, ⟨.polynomial 51, [77, 76, 11], ⟨245, true, (20911/62500)⟩⟩, ⟨.polynomial 52, [57, 78, 15], ⟨146, false, (533943/1000000)⟩⟩, ⟨.polynomial 53, [58, 25, 68], ⟨247, false, (485259/1000000)⟩⟩, ⟨.polynomial 54, [80, 77, 13], ⟨247, true, (59629/200000)⟩⟩, ⟨.polynomial 55, [80, 23, 16], ⟨258, true, (439793/1000000)⟩⟩, ⟨.polynomial 56, [79, 24, 49], ⟨278, true, (339337/1000000)⟩⟩]
def state20 : List Endpoint := [⟨278, true, (339337/1000000)⟩, ⟨258, true, (439793/1000000)⟩, ⟨247, true, (59629/200000)⟩, ⟨247, false, (485259/1000000)⟩, ⟨146, false, (533943/1000000)⟩, ⟨245, true, (20911/62500)⟩, ⟨237, true, (338447/1000000)⟩, ⟨56, true, (306813/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [72, 16, 44], ⟨146, true, (13613/40000)⟩⟩, ⟨.polynomial 62, [73, 22, 14], ⟨148, true, (419757/1000000)⟩⟩, ⟨.polynomial 106, [18, 32, 49], ⟨469, true, (16377/50000)⟩⟩, ⟨.polynomial 64, [31, 73, 47], ⟨156, true, (175657/500000)⟩⟩, ⟨.polynomial 65, [10, 53], ⟨123, true, (44617/250000)⟩⟩, ⟨.polynomial 107, [44, 70], ⟨15, true, (392/3125)⟩⟩, ⟨.polynomial 67, [12, 9], ⟨234, true, (35581/200000)⟩⟩, ⟨.polynomial 68, [48], ⟨145, false, (282869/1000000)⟩⟩]
def state21 : List Endpoint := [⟨145, false, (282869/1000000)⟩, ⟨234, true, (35581/200000)⟩, ⟨15, true, (392/3125)⟩, ⟨123, true, (44617/250000)⟩, ⟨156, true, (175657/500000)⟩, ⟨469, true, (16377/50000)⟩, ⟨148, true, (419757/1000000)⟩, ⟨146, true, (13613/40000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 69, [48], ⟨345, false, (18133/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [76, 90, 96, 32, 52, 10], ⟨578, true, (160053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [76, 42, 17, 44, 96, 46, 81], ⟨169, true, (181749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [77, 25, 98, 19, 97, 47, 82], ⟨179, true, (119901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [21, 58, 23, 46, 55, 45, 2], ⟨568, true, (232627/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [76, 89, 37, 39, 13, 61, 81], ⟨678, true, (140813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [76, 13, 34, 97, 98, 92, 51], ⟨368, true, (114829/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [77, 87, 44, 17, 77], ⟨127, false, (9707/20000)⟩⟩]
def state22 : List Endpoint := [⟨127, false, (9707/20000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨678, true, (140813/1000000)⟩, ⟨568, true, (232627/1000000)⟩, ⟨179, true, (119901/1000000)⟩, ⟨169, true, (181749/1000000)⟩, ⟨578, true, (160053/1000000)⟩, ⟨345, false, (18133/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [78, 88, 45, 18, 9, 57], ⟨347, true, (262813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [79, 89, 46, 19, 12, 74], ⟨137, false, (466413/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [80, 90, 47, 20, 102, 96, 55], ⟨378, true, (81491/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [81, 91, 48, 21, 50, 17], ⟨478, true, (157129/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [82, 92, 49, 22, 62, 47], ⟨479, true, (117157/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, true⟩, [83, 93, 50, 23, 81, 13], ⟨157, false, (359161/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [83, 19, 46, 105, 111, 61, 108], ⟨16, true, (30579/200000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [82, 92, 48, 43, 38, 11, 91], ⟨679, true, (109481/1000000)⟩⟩]
def state23 : List Endpoint := [⟨679, true, (109481/1000000)⟩, ⟨16, true, (30579/200000)⟩, ⟨157, false, (359161/1000000)⟩, ⟨479, true, (117157/1000000)⟩, ⟨478, true, (157129/1000000)⟩, ⟨378, true, (81491/500000)⟩, ⟨137, false, (466413/1000000)⟩, ⟨347, true, (262813/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [81, 23, 101, 43, 15, 16], ⟨456, false, (4021/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [82, 97, 70, 8, 18, 87], ⟨247, false, (425297/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [83, 98, 71, 9, 17, 18], ⟨457, false, (175633/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 0,5, false⟩, [9, 71, 73, 104, 93, 21, 49], ⟨56, false, (528591/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 72, 74, 105, 106, 26, 8], ⟨468, true, (36573/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [11, 73, 75, 106, 84, 7], ⟨156, false, (283293/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [34, 74, 46, 102, 103, 101, 65], ⟨579, true, (66211/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 0,1, true⟩, [83, 99, 10, 11, 70, 69, 117], ⟨17, true, (32603/200000)⟩⟩]
def state24 : List Endpoint := [⟨17, true, (32603/200000)⟩, ⟨579, true, (66211/500000)⟩, ⟨156, false, (283293/500000)⟩, ⟨468, true, (36573/200000)⟩, ⟨56, false, (528591/1000000)⟩, ⟨457, false, (175633/1000000)⟩, ⟨247, false, (425297/1000000)⟩, ⟨456, false, (4021/15625)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨17, true, (32603/200000)⟩, ⟨579, true, (66211/500000)⟩, ⟨156, false, (283293/500000)⟩, ⟨468, true, (36573/200000)⟩, ⟨56, false, (528591/1000000)⟩, ⟨457, false, (175633/1000000)⟩, ⟨247, false, (425297/1000000)⟩, ⟨456, false, (4021/15625)⟩, ⟨679, true, (109481/1000000)⟩, ⟨16, true, (30579/200000)⟩, ⟨479, true, (117157/1000000)⟩, ⟨478, true, (157129/1000000)⟩, ⟨378, true, (81491/500000)⟩, ⟨137, false, (466413/1000000)⟩, ⟨347, true, (262813/1000000)⟩, ⟨127, false, (9707/20000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨678, true, (140813/1000000)⟩, ⟨568, true, (232627/1000000)⟩, ⟨179, true, (119901/1000000)⟩, ⟨169, true, (181749/1000000)⟩, ⟨578, true, (160053/1000000)⟩, ⟨234, true, (35581/200000)⟩, ⟨156, true, (175657/500000)⟩, ⟨148, true, (419757/1000000)⟩, ⟨146, true, (13613/40000)⟩, ⟨247, true, (59629/200000)⟩, ⟨146, false, (533943/1000000)⟩, ⟨245, true, (20911/62500)⟩, ⟨56, true, (306813/1000000)⟩, ⟨24, true, (15727/50000)⟩, ⟨379, true, (29407/200000)⟩, ⟨178, true, (177211/1000000)⟩, ⟨357, true, (83351/500000)⟩, ⟨467, true, (22429/200000)⟩, ⟨346, true, (241507/1000000)⟩, ⟨268, true, (62161/500000)⟩, ⟨236, true, (5417/40000)⟩, ⟨149, true, (3123/25000)⟩, ⟨157, true, (61567/500000)⟩, ⟨358, true, (23483/200000)⟩, ⟨139, true, (43317/125000)⟩, ⟨138, true, (59747/200000)⟩, ⟨134, true, (717131/1000000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 28, 30, 31, 34, 36, 37, 39, 42, 44, 45, 46, 48, 51, 57, 58, 59, 60, 65, 68, 69, 73, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [45, 58, 10, 11, 43, 42, 41], ⟨137, true, (365659/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [46, 59, 11, 12, 36, 17, 67], ⟨367, true, (116597/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [47, 60, 12, 13, 27, 61, 22], ⟨167, true, (18283/125000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [5, 0, 63, 42, 67, 27, 6], ⟨478, true, (41541/250000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [48, 62, 5, 25, 27, 63, 24], ⟨167, true, (148271/1000000)⟩⟩, ⟨.polynomial 70, [3, 65], ⟨35, true, (716447/1000000)⟩⟩, ⟨.polynomial 71, [66, 23], ⟨58, true, (740663/1000000)⟩⟩, ⟨.polynomial 0, [77, 2], ⟨124, true, (748121/1000000)⟩⟩]
def state25 : List Endpoint := [⟨124, true, (748121/1000000)⟩, ⟨58, true, (740663/1000000)⟩, ⟨35, true, (716447/1000000)⟩, ⟨167, true, (148271/1000000)⟩, ⟨478, true, (41541/250000)⟩, ⟨167, true, (18283/125000)⟩, ⟨367, true, (116597/1000000)⟩, ⟨137, true, (365659/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 72, [78, 16], ⟨249, true, (709331/1000000)⟩⟩, ⟨.polynomial 73, [7, 43], ⟨134, true, (91949/125000)⟩⟩, ⟨.polynomial 74, [8, 70], ⟨135, true, (716447/1000000)⟩⟩, ⟨.polynomial 75, [89, 11, 73], ⟨14, true, (69803/200000)⟩⟩, ⟨.polynomial 76, [21, 87, 71], ⟨18, true, (67779/200000)⟩⟩, ⟨.polynomial 77, [50, 83, 11], ⟨237, true, (172511/500000)⟩⟩, ⟨.polynomial 108, [84, 50, 31], ⟨278, true, (71627/200000)⟩⟩, ⟨.polynomial 3, [65, 14, 77], ⟨347, false, (104459/250000)⟩⟩]
def state26 : List Endpoint := [⟨347, false, (104459/250000)⟩, ⟨278, true, (71627/200000)⟩, ⟨237, true, (172511/500000)⟩, ⟨18, true, (67779/200000)⟩, ⟨14, true, (69803/200000)⟩, ⟨135, true, (716447/1000000)⟩, ⟨134, true, (91949/125000)⟩, ⟨249, true, (709331/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [30, 47, 26], ⟨349, true, (105401/200000)⟩⟩, ⟨.polynomial 81, [50, 48, 18], ⟨359, true, (446159/1000000)⟩⟩, ⟨.polynomial 109, [31, 16, 13], ⟨136, false, (40309/200000)⟩⟩, ⟨.polynomial 82, [86, 35, 78], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 83, [87, 86, 40], ⟨139, true, (367749/1000000)⟩⟩, ⟨.polynomial 84, [83, 17, 53], ⟨148, true, (3491/8000)⟩⟩, ⟨.polynomial 85, [56, 32, 30], ⟨469, true, (338783/1000000)⟩⟩, ⟨.polynomial 86, [62, 44, 55], ⟨158, true, (230199/500000)⟩⟩]
def state27 : List Endpoint := [⟨158, true, (230199/500000)⟩, ⟨469, true, (338783/1000000)⟩, ⟨148, true, (3491/8000)⟩, ⟨139, true, (367749/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨136, false, (40309/200000)⟩, ⟨359, true, (446159/1000000)⟩, ⟨349, true, (105401/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 87, [84, 25, 32], ⟨569, true, (334903/1000000)⟩⟩, ⟨.polynomial 10, [105, 65, 19, 99, 81], ⟨38, true, (25747/250000)⟩⟩, ⟨.polynomial 12, [95, 6, 94, 15, 76], ⟨358, true, (118407/1000000)⟩⟩, ⟨.polynomial 89, [16, 25, 60, 94, 40], ⟨356, true, (212341/1000000)⟩⟩, ⟨.polynomial 110, [50, 6, 20, 96, 78], ⟨248, true, (167951/1000000)⟩⟩, ⟨.polynomial 111, [57, 67, 21, 92, 82], ⟨145, true, (127063/1000000)⟩⟩, ⟨.polynomial 15, [56, 68, 21, 92, 84], ⟨479, true, (23551/200000)⟩⟩, ⟨.polynomial 112, [108, 49, 24, 91, 35], ⟨578, true, (4281/25000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (4281/25000)⟩, ⟨479, true, (23551/200000)⟩, ⟨145, true, (127063/1000000)⟩, ⟨248, true, (167951/1000000)⟩, ⟨356, true, (212341/1000000)⟩, ⟨358, true, (118407/1000000)⟩, ⟨38, true, (25747/250000)⟩, ⟨569, true, (334903/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 21, [21, 94, 31, 2, 82], ⟨157, true, (64513/500000)⟩⟩, ⟨.polynomial 22, [23, 94, 12, 3, 81], ⟨149, true, (131361/1000000)⟩⟩, ⟨.polynomial 93, [107, 6, 106, 69, 41], ⟨236, true, (164013/1000000)⟩⟩, ⟨.polynomial 94, [108, 53, 107, 38, 42], ⟨268, true, (18769/125000)⟩⟩, ⟨.polynomial 95, [109, 11, 108, 13, 43], ⟨269, true, (243459/1000000)⟩⟩, ⟨.polynomial 113, [23, 99, 63, 36, 21], ⟨127, true, (337707/1000000)⟩⟩, ⟨.polynomial 113, [24, 100, 64, 37, 53], ⟨347, true, (290731/1000000)⟩⟩, ⟨.polynomial 114, [65, 71, 24, 101, 54], ⟨478, true, (88741/500000)⟩⟩]
def state29 : List Endpoint := [⟨478, true, (88741/500000)⟩, ⟨347, true, (290731/1000000)⟩, ⟨127, true, (337707/1000000)⟩, ⟨269, true, (243459/1000000)⟩, ⟨268, true, (18769/125000)⟩, ⟨236, true, (164013/1000000)⟩, ⟨149, true, (131361/1000000)⟩, ⟨157, true, (64513/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨478, true, (88741/500000)⟩, ⟨347, true, (290731/1000000)⟩, ⟨127, true, (337707/1000000)⟩, ⟨269, true, (243459/1000000)⟩, ⟨268, true, (18769/125000)⟩, ⟨236, true, (164013/1000000)⟩, ⟨149, true, (131361/1000000)⟩, ⟨157, true, (64513/500000)⟩, ⟨578, true, (4281/25000)⟩, ⟨479, true, (23551/200000)⟩, ⟨145, true, (127063/1000000)⟩, ⟨248, true, (167951/1000000)⟩, ⟨356, true, (212341/1000000)⟩, ⟨358, true, (118407/1000000)⟩, ⟨38, true, (25747/250000)⟩, ⟨569, true, (334903/1000000)⟩, ⟨158, true, (230199/500000)⟩, ⟨139, true, (367749/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨136, false, (40309/200000)⟩, ⟨359, true, (446159/1000000)⟩, ⟨349, true, (105401/200000)⟩, ⟨347, false, (104459/250000)⟩, ⟨18, true, (67779/200000)⟩, ⟨14, true, (69803/200000)⟩, ⟨135, true, (716447/1000000)⟩, ⟨134, true, (91949/125000)⟩, ⟨249, true, (709331/1000000)⟩, ⟨124, true, (748121/1000000)⟩, ⟨58, true, (740663/1000000)⟩, ⟨167, true, (148271/1000000)⟩, ⟨367, true, (116597/1000000)⟩, ⟨137, true, (365659/1000000)⟩, ⟨17, true, (32603/200000)⟩, ⟨579, true, (66211/500000)⟩, ⟨457, false, (175633/1000000)⟩, ⟨247, false, (425297/1000000)⟩, ⟨456, false, (4021/15625)⟩, ⟨679, true, (109481/1000000)⟩, ⟨378, true, (81491/500000)⟩, ⟨127, false, (9707/20000)⟩, ⟨678, true, (140813/1000000)⟩, ⟨179, true, (119901/1000000)⟩, ⟨169, true, (181749/1000000)⟩, ⟨247, true, (59629/200000)⟩, ⟨146, false, (533943/1000000)⟩, ⟨245, true, (20911/62500)⟩, ⟨56, true, (306813/1000000)⟩, ⟨24, true, (15727/50000)⟩, ⟨379, true, (29407/200000)⟩, ⟨346, true, (241507/1000000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 35, 38, 39, 40, 41, 45, 46, 47, 48, 52, 55, 57, 59, 60, 66, 67, 68, 69, 70, 71, 75, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 25, [67, 14, 17, 29, 20, 23, 55], ⟨89, true, (30887/62500)⟩⟩, ⟨.polynomial 27, [27, 77, 69, 6, 33, 80, 23], ⟨126, true, (17601/62500)⟩⟩, ⟨.polynomial 115, [50, 75, 26, 7, 87, 52, 62], ⟨36, true, (31077/250000)⟩⟩, ⟨.polynomial 30, [31, 34, 71, 8, 47, 76, 43], ⟨346, true, (268279/1000000)⟩⟩, ⟨.polynomial 33, [50, 76, 82, 25, 83, 24, 65], ⟨456, true, (40379/250000)⟩⟩, ⟨.polynomial 33, [51, 77, 83, 26, 84, 25, 42], ⟨239, true, (118149/250000)⟩⟩, ⟨.polynomial 116, [34, 55, 74, 0, 50, 23, 46], ⟨349, true, (5431/10000)⟩⟩, ⟨.polynomial 100, [86, 56, 83, 0, 51, 79, 68], ⟨467, true, (6103/50000)⟩⟩]
def state30 : List Endpoint := [⟨467, true, (6103/50000)⟩, ⟨349, true, (5431/10000)⟩, ⟨239, true, (118149/250000)⟩, ⟨456, true, (40379/250000)⟩, ⟨346, true, (268279/1000000)⟩, ⟨36, true, (31077/250000)⟩, ⟨126, true, (17601/62500)⟩, ⟨89, true, (30887/62500)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 102, [20, 76, 74, 34, 39, 18, 53], ⟨357, true, (192853/1000000)⟩⟩, ⟨.polynomial 40, [25, 81, 27, 24, 22, 52, 64], ⟨689, true, (47087/250000)⟩⟩, ⟨.polynomial 41, [35, 74, 77, 49, 27, 18, 64], ⟨178, true, (192247/1000000)⟩⟩, ⟨.polynomial 117, [57, 49, 89, 20, 90, 45, 48], ⟨279, true, (232747/1000000)⟩⟩, ⟨.polynomial 42, [38, 76, 30, 21, 86, 54, 65], ⟨379, true, (2386/15625)⟩⟩, ⟨.polynomial 44, [60, 77, 79, 12, 96, 3, 64], ⟨67, true, (133031/1000000)⟩⟩, ⟨.polynomial 104, [77, 97, 5], ⟨37, false, (295321/500000)⟩⟩, ⟨.polynomial 45, [12, 1, 46], ⟨37, true, (23371/62500)⟩⟩]
def state31 : List Endpoint := [⟨37, true, (23371/62500)⟩, ⟨37, false, (295321/500000)⟩, ⟨67, true, (133031/1000000)⟩, ⟨379, true, (2386/15625)⟩, ⟨279, true, (232747/1000000)⟩, ⟨178, true, (192247/1000000)⟩, ⟨689, true, (47087/250000)⟩, ⟨357, true, (192853/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 47, [99, 2, 82], ⟨56, true, (319031/1000000)⟩⟩, ⟨.polynomial 118, [22, 95, 29], ⟨235, true, (234677/500000)⟩⟩, ⟨.polynomial 119, [23, 16, 37], ⟨123, true, (61021/250000)⟩⟩, ⟨.polynomial 120, [24, 22, 91], ⟨239, true, (62559/125000)⟩⟩, ⟨.polynomial 51, [99, 98, 15], ⟨245, true, (86879/250000)⟩⟩, ⟨.polynomial 121, [57, 98, 56], ⟨245, false, (50793/100000)⟩⟩, ⟨.polynomial 52, [82, 101, 20], ⟨146, false, (501879/1000000)⟩⟩, ⟨.polynomial 54, [102, 99, 15], ⟨247, true, (15403/50000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (15403/50000)⟩, ⟨146, false, (501879/1000000)⟩, ⟨245, false, (50793/100000)⟩, ⟨245, true, (86879/250000)⟩, ⟨239, true, (62559/125000)⟩, ⟨123, true, (61021/250000)⟩, ⟨235, true, (234677/500000)⟩, ⟨56, true, (319031/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 122, [22, 28, 89], ⟨128, true, (16399/31250)⟩⟩, ⟨.polynomial 56, [101, 29, 66], ⟨278, true, (76793/200000)⟩⟩, ⟨.polynomial 57, [27, 58, 94], ⟨134, true, (74939/100000)⟩⟩, ⟨.polynomial 61, [95, 19, 57], ⟨146, true, (363331/1000000)⟩⟩, ⟨.polynomial 62, [96, 28, 17], ⟨148, true, (462729/1000000)⟩⟩, ⟨.polynomial 64, [36, 95, 59], ⟨156, true, (370297/1000000)⟩⟩, ⟨.polynomial 123, [12, 8], ⟨234, true, (118157/500000)⟩⟩, ⟨.polynomial 68, [41], ⟨134, false, (872937/1000000)⟩⟩]
def state33 : List Endpoint := [⟨134, false, (872937/1000000)⟩, ⟨234, true, (118157/500000)⟩, ⟨156, true, (370297/1000000)⟩, ⟨148, true, (462729/1000000)⟩, ⟨146, true, (363331/1000000)⟩, ⟨134, true, (74939/100000)⟩, ⟨278, true, (76793/200000)⟩, ⟨128, true, (16399/31250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨134, false, (872937/1000000)⟩, ⟨234, true, (118157/500000)⟩, ⟨156, true, (370297/1000000)⟩, ⟨148, true, (462729/1000000)⟩, ⟨146, true, (363331/1000000)⟩, ⟨134, true, (74939/100000)⟩, ⟨278, true, (76793/200000)⟩, ⟨128, true, (16399/31250)⟩, ⟨247, true, (15403/50000)⟩, ⟨146, false, (501879/1000000)⟩, ⟨245, true, (86879/250000)⟩, ⟨239, true, (62559/125000)⟩, ⟨123, true, (61021/250000)⟩, ⟨56, true, (319031/1000000)⟩, ⟨37, true, (23371/62500)⟩, ⟨37, false, (295321/500000)⟩, ⟨67, true, (133031/1000000)⟩, ⟨379, true, (2386/15625)⟩, ⟨279, true, (232747/1000000)⟩, ⟨178, true, (192247/1000000)⟩, ⟨357, true, (192853/1000000)⟩, ⟨467, true, (6103/50000)⟩, ⟨346, true, (268279/1000000)⟩, ⟨36, true, (31077/250000)⟩, ⟨126, true, (17601/62500)⟩, ⟨347, true, (290731/1000000)⟩, ⟨127, true, (337707/1000000)⟩, ⟨269, true, (243459/1000000)⟩, ⟨268, true, (18769/125000)⟩, ⟨236, true, (164013/1000000)⟩, ⟨149, true, (131361/1000000)⟩, ⟨145, true, (127063/1000000)⟩, ⟨248, true, (167951/1000000)⟩, ⟨356, true, (212341/1000000)⟩, ⟨358, true, (118407/1000000)⟩, ⟨569, true, (334903/1000000)⟩, ⟨139, true, (367749/1000000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨14, true, (69803/200000)⟩, ⟨135, true, (716447/1000000)⟩, ⟨249, true, (709331/1000000)⟩, ⟨58, true, (740663/1000000)⟩, ⟨167, true, (148271/1000000)⟩, ⟨367, true, (116597/1000000)⟩, ⟨137, true, (365659/1000000)⟩, ⟨17, true, (32603/200000)⟩, ⟨247, false, (425297/1000000)⟩, ⟨378, true, (81491/500000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 28, 29, 30, 33, 34, 35, 36, 37, 38, 42, 43, 44, 45, 47, 49, 50, 56, 57, 59, 61, 62, 63, 64, 65, 68, 71, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 68, [5], ⟨145, false, (25061/100000)⟩⟩, ⟨.polynomial 69, [40], ⟨345, false, (283553/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 35, 15, 25, 80, 38, 65], ⟨169, true, (48251/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [62, 23, 82, 17, 44, 37], ⟨578, true, (175529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 24, 83, 18, 82, 40, 67], ⟨179, true, (15269/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [20, 48, 21, 28, 46, 39, 1], ⟨568, true, (126633/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [63, 74, 33, 35, 12, 53, 66], ⟨678, true, (151563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 11, 31, 82, 83, 77, 44], ⟨368, true, (115051/1000000)⟩⟩]
def state34 : List Endpoint := [⟨368, true, (115051/1000000)⟩, ⟨678, true, (151563/1000000)⟩, ⟨568, true, (126633/500000)⟩, ⟨179, true, (15269/125000)⟩, ⟨578, true, (175529/1000000)⟩, ⟨169, true, (48251/250000)⟩, ⟨345, false, (283553/1000000)⟩, ⟨145, false, (25061/100000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 72, 34, 16, 64], ⟨127, false, (95087/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [65, 73, 35, 17, 21, 9], ⟨137, false, (447607/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [66, 74, 36, 18, 86, 80, 47], ⟨378, true, (33209/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [67, 75, 37, 19, 22, 63, 47], ⟨379, false, (65971/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [68, 76, 38, 20, 44, 15], ⟨478, true, (36091/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [69, 77, 39, 21, 53, 43], ⟨479, true, (15179/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [70, 78, 40, 22, 21, 64], ⟨178, false, (352761/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [61, 36, 87, 90, 96, 53, 60], ⟨16, true, (164293/1000000)⟩⟩]
def state35 : List Endpoint := [⟨16, true, (164293/1000000)⟩, ⟨178, false, (352761/1000000)⟩, ⟨479, true, (15179/125000)⟩, ⟨478, true, (36091/200000)⟩, ⟨379, false, (65971/250000)⟩, ⟨378, true, (33209/200000)⟩, ⟨137, false, (447607/1000000)⟩, ⟨127, false, (95087/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [70, 77, 44, 40, 34, 11, 76], ⟨679, true, (14259/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [17, 21, 86, 39, 15, 16], ⟨456, false, (12161/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [18, 82, 62, 43, 19, 74], ⟨247, false, (39079/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [19, 83, 63, 44, 17, 18], ⟨457, false, (76903/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [20, 84, 64, 45, 59, 51], ⟨157, true, (8097/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 63, 64, 90, 91, 24, 8], ⟨468, true, (207481/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [31, 64, 43, 86, 87, 85, 57], ⟨579, true, (5513/40000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [72, 83, 9, 10, 28, 60, 59], ⟨137, true, (378379/1000000)⟩⟩]
def state36 : List Endpoint := [⟨137, true, (378379/1000000)⟩, ⟨579, true, (5513/40000)⟩, ⟨468, true, (207481/1000000)⟩, ⟨157, true, (8097/62500)⟩, ⟨457, false, (76903/500000)⟩, ⟨247, false, (39079/100000)⟩, ⟨456, false, (12161/50000)⟩, ⟨679, true, (14259/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [73, 84, 10, 11, 46, 16, 92], ⟨367, true, (3009/25000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [73, 85, 2, 21, 27, 86, 22], ⟨167, true, (77833/500000)⟩⟩, ⟨.polynomial 70, [1, 88], ⟨35, true, (72021/100000)⟩⟩, ⟨.polynomial 71, [89, 20], ⟨58, true, (751413/1000000)⟩⟩, ⟨.polynomial 0, [100, 2], ⟨124, true, (188879/250000)⟩⟩, ⟨.polynomial 74, [4, 91], ⟨135, true, (72021/100000)⟩⟩, ⟨.polynomial 124, [53, 46, 5], ⟨37, true, (377699/1000000)⟩⟩, ⟨.polynomial 76, [15, 108, 92], ⟨18, true, (350293/1000000)⟩⟩]
def state37 : List Endpoint := [⟨18, true, (350293/1000000)⟩, ⟨37, true, (377699/1000000)⟩, ⟨135, true, (72021/100000)⟩, ⟨124, true, (188879/250000)⟩, ⟨58, true, (751413/1000000)⟩, ⟨35, true, (72021/100000)⟩, ⟨167, true, (77833/500000)⟩, ⟨367, true, (3009/25000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨18, true, (350293/1000000)⟩, ⟨37, true, (377699/1000000)⟩, ⟨135, true, (72021/100000)⟩, ⟨124, true, (188879/250000)⟩, ⟨58, true, (751413/1000000)⟩, ⟨35, true, (72021/100000)⟩, ⟨167, true, (77833/500000)⟩, ⟨367, true, (3009/25000)⟩, ⟨137, true, (378379/1000000)⟩, ⟨579, true, (5513/40000)⟩, ⟨468, true, (207481/1000000)⟩, ⟨157, true, (8097/62500)⟩, ⟨457, false, (76903/500000)⟩, ⟨247, false, (39079/100000)⟩, ⟨456, false, (12161/50000)⟩, ⟨679, true, (14259/125000)⟩, ⟨178, false, (352761/1000000)⟩, ⟨479, true, (15179/125000)⟩, ⟨379, false, (65971/250000)⟩, ⟨378, true, (33209/200000)⟩, ⟨137, false, (447607/1000000)⟩, ⟨127, false, (95087/200000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨678, true, (151563/1000000)⟩, ⟨568, true, (126633/500000)⟩, ⟨179, true, (15269/125000)⟩, ⟨578, true, (175529/1000000)⟩, ⟨169, true, (48251/250000)⟩, ⟨145, false, (25061/100000)⟩, ⟨134, false, (872937/1000000)⟩, ⟨247, true, (15403/50000)⟩, ⟨245, true, (86879/250000)⟩, ⟨56, true, (319031/1000000)⟩, ⟨379, true, (2386/15625)⟩, ⟨279, true, (232747/1000000)⟩, ⟨178, true, (192247/1000000)⟩, ⟨357, true, (192853/1000000)⟩, ⟨467, true, (6103/50000)⟩, ⟨346, true, (268279/1000000)⟩, ⟨347, true, (290731/1000000)⟩, ⟨268, true, (18769/125000)⟩, ⟨236, true, (164013/1000000)⟩, ⟨149, true, (131361/1000000)⟩, ⟨358, true, (118407/1000000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 40, 42, 45, 49, 50, 51, 52, 53, 54, 57, 60, 61, 62, 66, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 77, [41, 68, 7], ⟨237, true, (377373/1000000)⟩⟩, ⟨.polynomial 125, [70, 35, 10], ⟨259, true, (115893/250000)⟩⟩, ⟨.polynomial 108, [70, 42, 25], ⟨278, true, (78943/200000)⟩⟩, ⟨.polynomial 3, [42, 11, 63], ⟨134, true, (76211/100000)⟩⟩, ⟨.polynomial 3, [33, 12, 64], ⟨347, false, (200779/500000)⟩⟩, ⟨.polynomial 80, [44, 38, 22], ⟨349, true, (564867/1000000)⟩⟩, ⟨.polynomial 81, [42, 39, 15], ⟨359, true, (241691/500000)⟩⟩, ⟨.polynomial 109, [27, 14, 13], ⟨136, false, (171581/1000000)⟩⟩]
def state38 : List Endpoint := [⟨136, false, (171581/1000000)⟩, ⟨359, true, (241691/500000)⟩, ⟨349, true, (564867/1000000)⟩, ⟨347, false, (200779/500000)⟩, ⟨134, true, (76211/100000)⟩, ⟨278, true, (78943/200000)⟩, ⟨259, true, (115893/250000)⟩, ⟨237, true, (377373/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 109, [28, 73, 15], ⟨167, false, (234247/1000000)⟩⟩, ⟨.polynomial 82, [74, 31, 66], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 83, [75, 74, 37], ⟨139, true, (94751/250000)⟩⟩, ⟨.polynomial 85, [48, 28, 26], ⟨469, true, (89391/250000)⟩⟩, ⟨.polynomial 86, [23, 38, 47], ⟨158, true, (31083/62500)⟩⟩, ⟨.polynomial 87, [71, 22, 28], ⟨569, true, (344897/1000000)⟩⟩, ⟨.polynomial 10, [91, 57, 19, 86, 68], ⟨38, true, (4143/40000)⟩⟩, ⟨.polynomial 12, [82, 5, 81, 17, 44], ⟨358, true, (59661/500000)⟩⟩]
def state39 : List Endpoint := [⟨358, true, (59661/500000)⟩, ⟨38, true, (4143/40000)⟩, ⟨569, true, (344897/1000000)⟩, ⟨158, true, (31083/62500)⟩, ⟨469, true, (89391/250000)⟩, ⟨139, true, (94751/250000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨167, false, (234247/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 89, [18, 23, 52, 81, 36], ⟨356, true, (233731/1000000)⟩⟩, ⟨.polynomial 126, [82, 36, 7, 24, 37], ⟨368, true, (115451/1000000)⟩⟩, ⟨.polynomial 111, [49, 60, 21, 79, 69], ⟨145, true, (66123/500000)⟩⟩, ⟨.polynomial 21, [21, 79, 27, 0, 48], ⟨157, true, (134051/1000000)⟩⟩, ⟨.polynomial 22, [16, 79, 9, 1, 67], ⟨149, true, (138047/1000000)⟩⟩, ⟨.polynomial 93, [92, 4, 91, 59, 35], ⟨236, true, (191953/1000000)⟩⟩, ⟨.polynomial 94, [93, 46, 92, 32, 36], ⟨268, true, (7047/40000)⟩⟩, ⟨.polynomial 95, [94, 9, 93, 11, 37], ⟨269, true, (268599/1000000)⟩⟩]
def state40 : List Endpoint := [⟨269, true, (268599/1000000)⟩, ⟨268, true, (7047/40000)⟩, ⟨236, true, (191953/1000000)⟩, ⟨149, true, (138047/1000000)⟩, ⟨157, true, (134051/1000000)⟩, ⟨145, true, (66123/500000)⟩, ⟨368, true, (115451/1000000)⟩, ⟨356, true, (233731/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 96, [99, 93, 98, 54, 36], ⟨27, true, (30313/125000)⟩⟩, ⟨.polynomial 23, [26, 85, 100, 33, 20], ⟨17, true, (87553/500000)⟩⟩, ⟨.polynomial 113, [25, 86, 56, 34, 21], ⟨127, true, (94419/250000)⟩⟩, ⟨.polynomial 113, [26, 87, 57, 35, 48], ⟨347, true, (31899/100000)⟩⟩, ⟨.polynomial 114, [58, 63, 25, 88, 49], ⟨478, true, (201777/1000000)⟩⟩, ⟨.polynomial 97, [37, 87, 36, 9, 20], ⟨357, true, (2191/10000)⟩⟩, ⟨.polynomial 127, [38, 86, 49, 55, 46], ⟨379, true, (629/4000)⟩⟩, ⟨.polynomial 127, [39, 87, 50, 56, 49], ⟨178, true, (210213/1000000)⟩⟩]
def state41 : List Endpoint := [⟨178, true, (210213/1000000)⟩, ⟨379, true, (629/4000)⟩, ⟨357, true, (2191/10000)⟩, ⟨478, true, (201777/1000000)⟩, ⟨347, true, (31899/100000)⟩, ⟨127, true, (94419/250000)⟩, ⟨17, true, (87553/500000)⟩, ⟨27, true, (30313/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨178, true, (210213/1000000)⟩, ⟨379, true, (629/4000)⟩, ⟨357, true, (2191/10000)⟩, ⟨478, true, (201777/1000000)⟩, ⟨347, true, (31899/100000)⟩, ⟨127, true, (94419/250000)⟩, ⟨17, true, (87553/500000)⟩, ⟨27, true, (30313/125000)⟩, ⟨269, true, (268599/1000000)⟩, ⟨268, true, (7047/40000)⟩, ⟨236, true, (191953/1000000)⟩, ⟨149, true, (138047/1000000)⟩, ⟨145, true, (66123/500000)⟩, ⟨368, true, (115451/1000000)⟩, ⟨356, true, (233731/1000000)⟩, ⟨358, true, (59661/500000)⟩, ⟨38, true, (4143/40000)⟩, ⟨569, true, (344897/1000000)⟩, ⟨158, true, (31083/62500)⟩, ⟨139, true, (94751/250000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨136, false, (171581/1000000)⟩, ⟨359, true, (241691/500000)⟩, ⟨349, true, (564867/1000000)⟩, ⟨347, false, (200779/500000)⟩, ⟨134, true, (76211/100000)⟩, ⟨259, true, (115893/250000)⟩, ⟨18, true, (350293/1000000)⟩, ⟨124, true, (188879/250000)⟩, ⟨58, true, (751413/1000000)⟩, ⟨367, true, (3009/25000)⟩, ⟨137, true, (378379/1000000)⟩, ⟨579, true, (5513/40000)⟩, ⟨468, true, (207481/1000000)⟩, ⟨247, false, (39079/100000)⟩, ⟨456, false, (12161/50000)⟩, ⟨679, true, (14259/125000)⟩, ⟨378, true, (33209/200000)⟩, ⟨127, false, (95087/200000)⟩, ⟨678, true, (151563/1000000)⟩, ⟨179, true, (15269/125000)⟩, ⟨169, true, (48251/250000)⟩, ⟨145, false, (25061/100000)⟩, ⟨247, true, (15403/50000)⟩, ⟨245, true, (86879/250000)⟩, ⟨56, true, (319031/1000000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 30, 32, 35, 36, 39, 40, 41, 42, 45, 46, 47, 51, 53, 55, 57, 59, 60, 62, 63, 64, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 25, [60, 16, 19, 29, 22, 27, 49], ⟨89, true, (132273/250000)⟩⟩, ⟨.polynomial 27, [26, 69, 62, 11, 32, 72, 25], ⟨126, true, (30859/100000)⟩⟩, ⟨.polynomial 128, [77, 32, 8, 12, 9, 68, 40], ⟨36, true, (141677/1000000)⟩⟩, ⟨.polynomial 30, [31, 33, 64, 13, 46, 69, 41], ⟨346, true, (18067/62500)⟩⟩, ⟨.polynomial 33, [48, 69, 74, 27, 75, 26, 59], ⟨456, true, (43097/250000)⟩⟩, ⟨.polynomial 33, [49, 70, 75, 28, 76, 27, 40], ⟨239, true, (266849/500000)⟩⟩, ⟨.polynomial 116, [34, 7, 67, 0, 49, 25, 44], ⟨349, true, (29993/50000)⟩⟩, ⟨.polynomial 100, [78, 8, 75, 0, 50, 72, 62], ⟨467, true, (32889/250000)⟩⟩]
def state42 : List Endpoint := [⟨467, true, (32889/250000)⟩, ⟨349, true, (29993/50000)⟩, ⟨239, true, (266849/500000)⟩, ⟨456, true, (43097/250000)⟩, ⟨346, true, (18067/62500)⟩, ⟨36, true, (141677/1000000)⟩, ⟨126, true, (30859/100000)⟩, ⟨89, true, (132273/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 129, [6, 9, 76, 27, 13, 73, 63], ⟨167, true, (1579/10000)⟩⟩, ⟨.polynomial 130, [69, 13, 28, 73, 31, 70, 58], ⟨479, true, (125349/1000000)⟩⟩, ⟨.polynomial 131, [35, 69, 71, 24, 41, 5, 34], ⟨156, true, (24567/62500)⟩⟩, ⟨.polynomial 132, [55, 51, 73, 16, 37, 72, 64], ⟨157, true, (137691/1000000)⟩⟩, ⟨.polynomial 133, [40, 48, 73, 20, 55, 53, 50], ⟨469, true, (35887/100000)⟩⟩, ⟨.polynomial 40, [31, 78, 33, 30, 28, 54, 62], ⟨689, true, (39501/200000)⟩⟩, ⟨.polynomial 117, [58, 50, 84, 4, 85, 46, 49], ⟨279, true, (263617/1000000)⟩⟩, ⟨.polynomial 42, [40, 72, 35, 5, 82, 55, 63], ⟨379, true, (4979/31250)⟩⟩]
def state43 : List Endpoint := [⟨379, true, (4979/31250)⟩, ⟨279, true, (263617/1000000)⟩, ⟨689, true, (39501/200000)⟩, ⟨469, true, (35887/100000)⟩, ⟨157, true, (137691/1000000)⟩, ⟨156, true, (24567/62500)⟩, ⟨479, true, (125349/1000000)⟩, ⟨167, true, (1579/10000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 44, [61, 73, 75, 15, 90, 2, 62], ⟨67, true, (70299/500000)⟩⟩, ⟨.polynomial 45, [14, 0, 47], ⟨37, true, (80527/200000)⟩⟩, ⟨.polynomial 47, [92, 1, 77], ⟨56, true, (163299/500000)⟩⟩, ⟨.polynomial 119, [29, 17, 40], ⟨123, true, (164481/500000)⟩⟩, ⟨.polynomial 120, [30, 28, 85], ⟨239, true, (34597/62500)⟩⟩, ⟨.polynomial 134, [65, 75, 63], ⟨125, false, (779589/1000000)⟩⟩, ⟨.polynomial 51, [93, 92, 17], ⟨245, true, (89597/250000)⟩⟩, ⟨.polynomial 54, [57, 91, 15], ⟨246, false, (83117/500000)⟩⟩]
def state44 : List Endpoint := [⟨246, false, (83117/500000)⟩, ⟨245, true, (89597/250000)⟩, ⟨125, false, (779589/1000000)⟩, ⟨239, true, (34597/62500)⟩, ⟨123, true, (164481/500000)⟩, ⟨56, true, (163299/500000)⟩, ⟨37, true, (80527/200000)⟩, ⟨67, true, (70299/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨246, false, (83117/500000)⟩, ⟨245, true, (89597/250000)⟩, ⟨125, false, (779589/1000000)⟩, ⟨239, true, (34597/62500)⟩, ⟨123, true, (164481/500000)⟩, ⟨56, true, (163299/500000)⟩, ⟨37, true, (80527/200000)⟩, ⟨379, true, (4979/31250)⟩, ⟨279, true, (263617/1000000)⟩, ⟨469, true, (35887/100000)⟩, ⟨157, true, (137691/1000000)⟩, ⟨156, true, (24567/62500)⟩, ⟨167, true, (1579/10000)⟩, ⟨467, true, (32889/250000)⟩, ⟨346, true, (18067/62500)⟩, ⟨36, true, (141677/1000000)⟩, ⟨126, true, (30859/100000)⟩, ⟨178, true, (210213/1000000)⟩, ⟨357, true, (2191/10000)⟩, ⟨478, true, (201777/1000000)⟩, ⟨347, true, (31899/100000)⟩, ⟨127, true, (94419/250000)⟩, ⟨269, true, (268599/1000000)⟩, ⟨268, true, (7047/40000)⟩, ⟨236, true, (191953/1000000)⟩, ⟨149, true, (138047/1000000)⟩, ⟨145, true, (66123/500000)⟩, ⟨368, true, (115451/1000000)⟩, ⟨356, true, (233731/1000000)⟩, ⟨358, true, (59661/500000)⟩, ⟨569, true, (344897/1000000)⟩, ⟨139, true, (94751/250000)⟩, ⟨58, true, (751413/1000000)⟩, ⟨367, true, (3009/25000)⟩, ⟨137, true, (378379/1000000)⟩, ⟨468, true, (207481/1000000)⟩, ⟨247, false, (39079/100000)⟩, ⟨378, true, (33209/200000)⟩, ⟨678, true, (151563/1000000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨148, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨128, false, (25970901133/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 15, 16, 20, 21, 22, 24, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 53, 54, 55, 57, 58, 61, 63, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 54, [63, 60, 13], ⟨247, true, (79389/250000)⟩⟩, ⟨.polynomial 135, [1, 24, 36], ⟨248, true, (108711/500000)⟩⟩, ⟨.polynomial 136, [65, 24, 11], ⟨249, true, (720469/1000000)⟩⟩, ⟨.polynomial 122, [19, 26, 54], ⟨128, true, (115553/200000)⟩⟩, ⟨.polynomial 56, [64, 27, 42], ⟨278, true, (210369/500000)⟩⟩, ⟨.polynomial 57, [25, 39, 59], ⟨134, true, (790369/1000000)⟩⟩, ⟨.polynomial 137, [24, 40, 16], ⟨135, true, (73517/100000)⟩⟩, ⟨.polynomial 138, [65, 34, 58], ⟨138, true, (301451/1000000)⟩⟩]
def state45 : List Endpoint := [⟨138, true, (301451/1000000)⟩, ⟨135, true, (73517/100000)⟩, ⟨134, true, (790369/1000000)⟩, ⟨278, true, (210369/500000)⟩, ⟨128, true, (115553/200000)⟩, ⟨249, true, (720469/1000000)⟩, ⟨248, true, (108711/500000)⟩, ⟨247, true, (79389/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 61, [62, 21, 20], ⟨146, true, (47807/125000)⟩⟩, ⟨.polynomial 62, [63, 28, 26], ⟨148, true, (50499/100000)⟩⟩, ⟨.polynomial 139, [11, 46], ⟨457, true, (98739/1000000)⟩⟩, ⟨.polynomial 68, [37], ⟨134, false, (433877/500000)⟩⟩, ⟨.polynomial 68, [6], ⟨145, false, (209631/1000000)⟩⟩, ⟨.polynomial 69, [6], ⟨345, false, (26483/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 42, 19, 29, 79, 45, 67], ⟨169, true, (19957/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [64, 33, 81, 21, 47, 44], ⟨578, true, (200493/1000000)⟩⟩]
def state46 : List Endpoint := [⟨578, true, (200493/1000000)⟩, ⟨169, true, (19957/100000)⟩, ⟨345, false, (26483/100000)⟩, ⟨145, false, (209631/1000000)⟩, ⟨134, false, (433877/500000)⟩, ⟨457, true, (98739/1000000)⟩, ⟨148, true, (50499/100000)⟩, ⟨146, true, (47807/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 34, 82, 22, 81, 47, 69], ⟨179, true, (61673/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 7,8, true⟩, [65, 74, 39, 41, 12, 54, 67], ⟨678, true, (79767/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [65, 9, 34, 81, 65], ⟨126, false, (401039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [66, 73, 40, 18, 66], ⟨127, false, (465939/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [67, 74, 41, 19, 24, 8], ⟨137, false, (106597/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [68, 75, 42, 20, 85, 80, 13], ⟨378, true, (84261/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,9, false⟩, [69, 76, 43, 21, 25, 65, 53], ⟨379, false, (241277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,8, true⟩, [70, 77, 44, 22, 21, 13], ⟨478, true, (51507/250000)⟩⟩]
def state47 : List Endpoint := [⟨478, true, (51507/250000)⟩, ⟨379, false, (241277/1000000)⟩, ⟨378, true, (84261/500000)⟩, ⟨137, false, (106597/250000)⟩, ⟨127, false, (465939/1000000)⟩, ⟨126, false, (401039/1000000)⟩, ⟨678, true, (79767/500000)⟩, ⟨179, true, (61673/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [71, 78, 45, 23, 21, 49], ⟨479, true, (126459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,1, true⟩, [72, 79, 46, 24, 27, 12], ⟨157, false, (251551/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, true⟩, [73, 80, 47, 25, 22, 67], ⟨178, false, (16949/50000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 7,9, false⟩, [72, 78, 50, 43, 35, 10, 77], ⟨679, true, (11873/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [16, 19, 86, 42, 14, 15], ⟨456, false, (10903/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [17, 83, 63, 49, 17], ⟨347, false, (3171/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [18, 84, 64, 50, 16, 17], ⟨457, false, (64531/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [19, 85, 65, 51, 19], ⟨147, false, (34077/200000)⟩⟩]
def state48 : List Endpoint := [⟨147, false, (34077/200000)⟩, ⟨457, false, (64531/500000)⟩, ⟨347, false, (3171/8000)⟩, ⟨456, false, (10903/50000)⟩, ⟨679, true, (11873/100000)⟩, ⟨178, false, (16949/50000)⟩, ⟨157, false, (251551/1000000)⟩, ⟨479, true, (126459/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨147, false, (34077/200000)⟩, ⟨457, false, (64531/500000)⟩, ⟨347, false, (3171/8000)⟩, ⟨456, false, (10903/50000)⟩, ⟨679, true, (11873/100000)⟩, ⟨178, false, (16949/50000)⟩, ⟨157, false, (251551/1000000)⟩, ⟨479, true, (126459/1000000)⟩, ⟨478, true, (51507/250000)⟩, ⟨379, false, (241277/1000000)⟩, ⟨378, true, (84261/500000)⟩, ⟨137, false, (106597/250000)⟩, ⟨127, false, (465939/1000000)⟩, ⟨126, false, (401039/1000000)⟩, ⟨678, true, (79767/500000)⟩, ⟨179, true, (61673/500000)⟩, ⟨578, true, (200493/1000000)⟩, ⟨169, true, (19957/100000)⟩, ⟨145, false, (209631/1000000)⟩, ⟨134, false, (433877/500000)⟩, ⟨457, true, (98739/1000000)⟩, ⟨148, true, (50499/100000)⟩, ⟨146, true, (47807/125000)⟩, ⟨138, true, (301451/1000000)⟩, ⟨134, true, (790369/1000000)⟩, ⟨247, true, (79389/250000)⟩, ⟨245, true, (89597/250000)⟩, ⟨125, false, (779589/1000000)⟩, ⟨379, true, (4979/31250)⟩, ⟨157, true, (137691/1000000)⟩, ⟨156, true, (24567/62500)⟩, ⟨167, true, (1579/10000)⟩, ⟨467, true, (32889/250000)⟩, ⟨178, true, (210213/1000000)⟩, ⟨357, true, (2191/10000)⟩, ⟨347, true, (31899/100000)⟩, ⟨127, true, (94419/250000)⟩, ⟨236, true, (191953/1000000)⟩, ⟨149, true, (138047/1000000)⟩, ⟨569, true, (344897/1000000)⟩, ⟨139, true, (94751/250000)⟩, ⟨367, true, (3009/25000)⟩, ⟨589, false, (43573826783/63001000000)⟩, ⟨489, false, (10925049501/15750250000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 31, 33, 34, 39, 42, 43, 44, 45, 49, 50, 52, 53, 56, 57, 62, 63, 65, 71, 72, 74, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,4, false⟩, [11, 31, 41, 57, 24, 35], ⟨346, true, (292679/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,8, false⟩, [12, 32, 42, 58, 24, 11], ⟨368, true, (121849/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [13, 33, 43, 59, 21, 2], ⟨146, false, (470703/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,7, true⟩, [14, 34, 44, 60, 5, 56], ⟨467, false, (85891/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [15, 35, 45, 61, 62, 25, 12], ⟨468, true, (58487/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 5,1, true⟩, [16, 36, 46, 62, 49, 11], ⟨156, false, (123193/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 37, 38, 59, 60, 58, 45], ⟨579, true, (142769/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,1, true⟩, [50, 56, 14, 15, 31, 30, 47], ⟨137, true, (390037/1000000)⟩⟩]
def state49 : List Endpoint := [⟨137, true, (390037/1000000)⟩, ⟨579, true, (142769/1000000)⟩, ⟨156, false, (123193/250000)⟩, ⟨468, true, (58487/250000)⟩, ⟨467, false, (85891/500000)⟩, ⟨146, false, (470703/1000000)⟩, ⟨368, true, (121849/1000000)⟩, ⟨346, true, (292679/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [51, 57, 15, 16, 7, 6, 64], ⟨367, true, (125031/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [52, 58, 16, 17, 31, 59, 26], ⟨167, true, (81731/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [4, 0, 61, 39, 65, 31, 5], ⟨478, true, (105069/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 1,6, false⟩, [53, 60, 4, 27, 41, 61, 28], ⟨167, true, (164241/1000000)⟩⟩, ⟨.polynomial 77, [49, 71, 3], ⟨237, true, (6406/15625)⟩⟩, ⟨.polynomial 1, [38, 49, 66], ⟨124, true, (98529/125000)⟩⟩, ⟨.polynomial 3, [49, 6, 67], ⟨134, true, (802027/1000000)⟩⟩, ⟨.polynomial 3, [34, 7, 68], ⟨347, false, (384717/1000000)⟩⟩]
def state50 : List Endpoint := [⟨347, false, (384717/1000000)⟩, ⟨134, true, (802027/1000000)⟩, ⟨124, true, (98529/125000)⟩, ⟨237, true, (6406/15625)⟩, ⟨167, true, (164241/1000000)⟩, ⟨478, true, (105069/500000)⟩, ⟨167, true, (81731/500000)⟩, ⟨367, true, (125031/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 80, [51, 44, 23], ⟨349, true, (604777/1000000)⟩⟩, ⟨.polynomial 140, [51, 9, 46], ⟨135, true, (186707/250000)⟩⟩, ⟨.polynomial 81, [52, 46, 11], ⟨359, true, (521197/1000000)⟩⟩, ⟨.polynomial 109, [30, 10, 7], ⟨136, false, (34279/250000)⟩⟩, ⟨.polynomial 109, [31, 77, 11], ⟨167, false, (208357/1000000)⟩⟩, ⟨.polynomial 82, [78, 19, 71], ⟨138, true, (307849/1000000)⟩⟩, ⟨.polynomial 83, [79, 78, 39], ⟨139, true, (38557/100000)⟩⟩, ⟨.polynomial 141, [76, 55, 11], ⟨146, true, (388797/1000000)⟩⟩]
def state51 : List Endpoint := [⟨146, true, (388797/1000000)⟩, ⟨139, true, (38557/100000)⟩, ⟨138, true, (307849/1000000)⟩, ⟨167, false, (208357/1000000)⟩, ⟨136, false, (34279/250000)⟩, ⟨359, true, (521197/1000000)⟩, ⟨135, true, (186707/250000)⟩, ⟨349, true, (604777/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 84, [77, 13, 57], ⟨148, true, (513351/1000000)⟩⟩, ⟨.polynomial 85, [57, 32, 29], ⟨469, true, (75349/200000)⟩⟩, ⟨.polynomial 142, [55, 77, 14], ⟨156, true, (98733/250000)⟩⟩, ⟨.polynomial 87, [78, 20, 31], ⟨569, true, (354499/1000000)⟩⟩, ⟨.polynomial 88, [13, 19, 63, 85, 39], ⟨346, true, (76189/250000)⟩⟩, ⟨.polynomial 89, [11, 20, 63, 86, 40], ⟨356, true, (133391/500000)⟩⟩, ⟨.polynomial 143, [8, 58, 7, 40, 41], ⟨389, true, (267423/1000000)⟩⟩, ⟨.polynomial 111, [57, 69, 17, 85, 77], ⟨145, true, (1751/12500)⟩⟩]
def state52 : List Endpoint := [⟨145, true, (1751/12500)⟩, ⟨389, true, (267423/1000000)⟩, ⟨356, true, (133391/500000)⟩, ⟨346, true, (76189/250000)⟩, ⟨569, true, (354499/1000000)⟩, ⟨156, true, (98733/250000)⟩, ⟨469, true, (75349/200000)⟩, ⟨148, true, (513351/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨145, true, (1751/12500)⟩, ⟨389, true, (267423/1000000)⟩, ⟨356, true, (133391/500000)⟩, ⟨346, true, (76189/250000)⟩, ⟨569, true, (354499/1000000)⟩, ⟨156, true, (98733/250000)⟩, ⟨469, true, (75349/200000)⟩, ⟨148, true, (513351/1000000)⟩, ⟨146, true, (388797/1000000)⟩, ⟨139, true, (38557/100000)⟩, ⟨138, true, (307849/1000000)⟩, ⟨167, false, (208357/1000000)⟩, ⟨136, false, (34279/250000)⟩, ⟨359, true, (521197/1000000)⟩, ⟨349, true, (604777/1000000)⟩, ⟨347, false, (384717/1000000)⟩, ⟨134, true, (802027/1000000)⟩, ⟨124, true, (98529/125000)⟩, ⟨237, true, (6406/15625)⟩, ⟨367, true, (125031/1000000)⟩, ⟨137, true, (390037/1000000)⟩, ⟨467, false, (85891/500000)⟩, ⟨457, false, (64531/500000)⟩, ⟨456, false, (10903/50000)⟩, ⟨679, true, (11873/100000)⟩, ⟨178, false, (16949/50000)⟩, ⟨379, false, (241277/1000000)⟩, ⟨378, true, (84261/500000)⟩, ⟨137, false, (106597/250000)⟩, ⟨127, false, (465939/1000000)⟩, ⟨126, false, (401039/1000000)⟩, ⟨678, true, (79767/500000)⟩, ⟨179, true, (61673/500000)⟩, ⟨145, false, (209631/1000000)⟩, ⟨134, false, (433877/500000)⟩, ⟨457, true, (98739/1000000)⟩, ⟨247, true, (79389/250000)⟩, ⟨245, true, (89597/250000)⟩, ⟨125, false, (779589/1000000)⟩, ⟨379, true, (4979/31250)⟩, ⟨467, true, (32889/250000)⟩, ⟨357, true, (2191/10000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23, 24, 28, 33, 35, 36, 37, 41, 42, 43, 44, 45, 46, 47, 50, 51, 52, 57, 58, 59, 60, 64, 66, 76, 77, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 92, 93, 94] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 22, [16, 49, 9, 0, 42], ⟨149, true, (146719/1000000)⟩⟩, ⟨.polynomial 93, [57, 3, 56, 4, 24], ⟨236, true, (121877/500000)⟩⟩, ⟨.polynomial 144, [58, 7, 57, 10, 32], ⟨456, true, (11359/62500)⟩⟩, ⟨.polynomial 145, [59, 51, 58, 43, 26], ⟨267, true, (9577/100000)⟩⟩, ⟨.polynomial 95, [60, 8, 59, 10, 27], ⟨269, true, (155933/500000)⟩⟩, ⟨.polynomial 146, [8, 53, 24, 2, 26], ⟨356, true, (297271/1000000)⟩⟩, ⟨.polynomial 113, [24, 56, 42, 26, 21], ⟨127, true, (84211/200000)⟩⟩, ⟨.polynomial 113, [25, 57, 43, 27, 36], ⟨347, true, (347657/1000000)⟩⟩]
def state53 : List Endpoint := [⟨347, true, (347657/1000000)⟩, ⟨127, true, (84211/200000)⟩, ⟨356, true, (297271/1000000)⟩, ⟨269, true, (155933/500000)⟩, ⟨267, true, (9577/100000)⟩, ⟨456, true, (11359/62500)⟩, ⟨236, true, (121877/500000)⟩, ⟨149, true, (146719/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 147, [1, 27, 4, 28, 19], ⟨237, true, (86389/200000)⟩⟩, ⟨.polynomial 148, [0, 41, 2, 48, 37], ⟨279, true, (17643/62500)⟩⟩, ⟨.polynomial 149, [46, 42, 0, 60, 39], ⟨479, true, (140409/1000000)⟩⟩, ⟨.polynomial 150, [52, 61, 31, 46, 26], ⟨157, true, (38267/250000)⟩⟩, ⟨.polynomial 151, [4, 58, 39, 1, 38], ⟨478, true, (232073/1000000)⟩⟩, ⟨.polynomial 127, [33, 59, 40, 45, 38], ⟨379, true, (21041/125000)⟩⟩, ⟨.polynomial 127, [34, 60, 41, 46, 40], ⟨178, true, (236491/1000000)⟩⟩, ⟨.polynomial 152, [50, 39, 4, 63, 36], ⟨579, true, (7213/50000)⟩⟩]
def state54 : List Endpoint := [⟨579, true, (7213/50000)⟩, ⟨178, true, (236491/1000000)⟩, ⟨379, true, (21041/125000)⟩, ⟨478, true, (232073/1000000)⟩, ⟨157, true, (38267/250000)⟩, ⟨479, true, (140409/1000000)⟩, ⟨279, true, (17643/62500)⟩, ⟨237, true, (86389/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 153, [4, 47, 64, 1, 27], ⟨578, true, (111379/500000)⟩⟩, ⟨.polynomial 154, [20, 71, 36, 54, 9, 72, 38], ⟨235, true, (614057/1000000)⟩⟩, ⟨.polynomial 155, [5, 0, 45, 55, 71, 72, 33], ⟨258, true, (8592/15625)⟩⟩, ⟨.polynomial 99, [69, 0, 4, 56, 26, 73, 57], ⟨478, true, (47111/200000)⟩⟩, ⟨.polynomial 27, [36, 16, 70, 18, 40, 76, 35], ⟨126, true, (352863/1000000)⟩⟩, ⟨.polynomial 156, [18, 41, 69, 37, 43, 33, 63], ⟨467, true, (18223/125000)⟩⟩, ⟨.polynomial 157, [2, 31, 68, 38, 11, 32, 50], ⟨489, true, (48931/100000)⟩⟩, ⟨.polynomial 33, [60, 74, 78, 37, 79, 36, 68], ⟨456, true, (18333/100000)⟩⟩]
def state55 : List Endpoint := [⟨456, true, (18333/100000)⟩, ⟨489, true, (48931/100000)⟩, ⟨467, true, (18223/125000)⟩, ⟨126, true, (352863/1000000)⟩, ⟨478, true, (47111/200000)⟩, ⟨258, true, (8592/15625)⟩, ⟨235, true, (614057/1000000)⟩, ⟨578, true, (111379/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨456, true, (18333/100000)⟩, ⟨489, true, (48931/100000)⟩, ⟨467, true, (18223/125000)⟩, ⟨126, true, (352863/1000000)⟩, ⟨578, true, (111379/500000)⟩, ⟨579, true, (7213/50000)⟩, ⟨379, true, (21041/125000)⟩, ⟨347, true, (347657/1000000)⟩, ⟨127, true, (84211/200000)⟩, ⟨356, true, (297271/1000000)⟩, ⟨269, true, (155933/500000)⟩, ⟨267, true, (9577/100000)⟩, ⟨149, true, (146719/1000000)⟩, ⟨389, true, (267423/1000000)⟩, ⟨139, true, (38557/100000)⟩, ⟨138, true, (307849/1000000)⟩, ⟨167, false, (208357/1000000)⟩, ⟨359, true, (521197/1000000)⟩, ⟨349, true, (604777/1000000)⟩, ⟨347, false, (384717/1000000)⟩, ⟨134, true, (802027/1000000)⟩, ⟨124, true, (98529/125000)⟩, ⟨137, true, (390037/1000000)⟩, ⟨467, false, (85891/500000)⟩, ⟨456, false, (10903/50000)⟩, ⟨679, true, (11873/100000)⟩, ⟨378, true, (84261/500000)⟩, ⟨127, false, (465939/1000000)⟩, ⟨145, false, (209631/1000000)⟩, ⟨134, false, (433877/500000)⟩, ⟨457, true, (98739/1000000)⟩, ⟨247, true, (79389/250000)⟩, ⟨245, true, (89597/250000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 7, 8, 10, 16, 17, 18, 19, 20, 23, 25, 33, 34, 35, 37, 38, 39, 40, 41, 44, 45, 47, 48, 51, 53, 57, 58, 59, 60, 61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 33, [32, 42, 45, 18, 46, 17, 24], ⟨239, true, (316531/500000)⟩⟩, ⟨.polynomial 116, [22, 7, 42, 0, 32, 15, 28], ⟨349, true, (6739/10000)⟩⟩, ⟨.polynomial 129, [18, 38, 13, 16, 10, 44, 5], ⟨379, false, (114501/500000)⟩⟩, ⟨.polynomial 158, [3, 9, 42, 1, 33, 45, 26], ⟨359, true, (298969/500000)⟩⟩, ⟨.polynomial 159, [30, 16, 41, 24, 17, 45, 1], ⟨148, true, (135571/250000)⟩⟩, ⟨.polynomial 130, [45, 12, 19, 35, 1, 46, 38], ⟨479, true, (143767/1000000)⟩⟩, ⟨.polynomial 160, [49, 0, 48, 47, 20, 8, 25], ⟨169, true, (101671/500000)⟩⟩, ⟨.polynomial 131, [27, 46, 48, 16, 29, 7, 26], ⟨156, true, (90321/200000)⟩⟩]
def state56 : List Endpoint := [⟨156, true, (90321/200000)⟩, ⟨169, true, (101671/500000)⟩, ⟨479, true, (143767/1000000)⟩, ⟨148, true, (135571/250000)⟩, ⟨359, true, (298969/500000)⟩, ⟨379, false, (114501/500000)⟩, ⟨349, true, (6739/10000)⟩, ⟨239, true, (316531/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 161, [12, 1, 45, 0, 13, 46, 24], ⟨589, true, (3021/6250)⟩⟩, ⟨.polynomial 133, [30, 34, 50, 19, 40, 2, 36], ⟨469, true, (401689/1000000)⟩⟩, ⟨.polynomial 162, [5, 52, 25, 0, 54, 3, 39], ⟨689, true, (13901/62500)⟩⟩, ⟨.polynomial 163, [43, 0, 56, 12, 57, 2, 45], ⟨456, true, (194147/1000000)⟩⟩, ⟨.polynomial 52, [47, 58, 15], ⟨146, false, (53829/125000)⟩⟩, ⟨.polynomial 164, [1, 0, 5], ⟨145, true, (2689/12500)⟩⟩]
def state57 : List Endpoint := [⟨145, true, (2689/12500)⟩, ⟨146, false, (53829/125000)⟩, ⟨456, true, (194147/1000000)⟩, ⟨689, true, (13901/62500)⟩, ⟨469, true, (401689/1000000)⟩, ⟨589, true, (3021/6250)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmpmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR hQRS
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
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
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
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
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  exact false_of_endpoints (index := areaIndex (4,5,1))
    (l := 0) (u := 42) (low := (2689/12500)) (high := (209631/1000000))
    hstate57 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRppmmmpmpmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rppmmmpmpmmpm
