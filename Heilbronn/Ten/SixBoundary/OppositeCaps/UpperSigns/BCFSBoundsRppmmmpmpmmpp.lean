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

/-! The scalar contradiction of the BC/FS route BoundsRppmmmpmpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmpmmpp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (5,2,7) false, Bracket.fact (4,7,9) false, Bracket.fact (6,8,9) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩]) ht10 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb15
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht15⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((10066907969941/15687500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb16 := (Bracket.fact (5,2,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 1 8 false
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((16085338175509/25100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((20227001082179/31375000000000))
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

def seeds : List Endpoint := [⟨389, false, (16040385075509/25100000000000)⟩, ⟨139, false, (20227001082179/31375000000000)⟩, ⟨138, false, (16085338175509/25100000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (10066907969941/15687500000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (33884294933899/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmpmmp.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (16040385075509/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((16040385075509/25100000000000))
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
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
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
    cap_seed hs (0,4,5) true (10066907969941/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((10066907969941/15687500000000))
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
    cap_seed hs (0,2,5) true (33884294933899/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((33884294933899/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmmp.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (-1,[68, 469]), (1,[69, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 2 3 4 1 7
def clause : Clause := [[(1,[134, 27]), (-1,[147, 23]), (-1,[137, 24]), (-1,[347, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 5 0 6 8 9
def clause : Clause := [[(-1,[68, 459]), (-1,[689, 45]), (1,[89, 456]), (-1,[69, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 9 0 5 6 8
def clause : Clause := [[(-1,[56, 189]), (-1,[568, 19]), (-1,[68, 159]), (1,[58, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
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
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (5,9,1,0,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (9,5,4,8,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,4,6,8,9⟩
def clause : Clause := [[(1,[456, 589]), (-1,[458, 569]), (-1,[459, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(1,[678, 259]), (-1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (-1,[179, 245]), (1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C111

namespace C112
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (-1,[257]), (1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C114

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.1
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have h := p.upper_area.2
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    signed_clause hs C111.terms (by simpa [C111.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 66, 22], ⟨69, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [13, 58, 34], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [8, 45, 35], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [85, 76, 82, 81, 23], ⟨13, true, (108433/1000000)⟩⟩, ⟨.polynomial 4, [86, 74, 84, 81, 23], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [83, 71, 82, 77, 22], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [76, 73, 75, 74, 22], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [79, 72, 76, 73, 24], ⟨69, true, (230777/1000000)⟩⟩]
def state0 : List Endpoint := [⟨69, true, (230777/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (108433/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨127, false, (100899/200000)⟩, ⟨69, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [89, 61, 87, 64, 20], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [91, 55, 5, 73, 28], ⟨123, true, (13519/125000)⟩⟩, ⟨.polynomial 10, [0, 57, 71, 58, 12], ⟨234, true, (14551/125000)⟩⟩, ⟨.polynomial 11, [60, 53, 58, 57, 17], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 12, [58, 51, 57, 56, 13], ⟨356, true, (140361/1000000)⟩⟩, ⟨.polynomial 13, [2, 46, 70, 61, 25], ⟨347, true, (233261/1000000)⟩⟩, ⟨.polynomial 14, [92, 44, 7, 59, 18], ⟨59, true, (53249/500000)⟩⟩, ⟨.polynomial 15, [85, 49, 0, 50, 33], ⟨589, true, (116011/1000000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (116011/1000000)⟩, ⟨59, true, (53249/500000)⟩, ⟨347, true, (233261/1000000)⟩, ⟨356, true, (140361/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨234, true, (14551/125000)⟩, ⟨123, true, (13519/125000)⟩, ⟨29, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [6, 49, 75, 59, 22], ⟨127, true, (46477/200000)⟩⟩, ⟨.polynomial 17, [65, 47, 58, 53, 21], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 18, [93, 40, 84, 49, 17], ⟨468, true, (102863/1000000)⟩⟩, ⟨.polynomial 19, [76, 45, 70, 52, 17], ⟨478, true, (102863/1000000)⟩⟩, ⟨.polynomial 20, [15, 57, 85, 81, 27], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 21, [91, 43, 87, 5, 37], ⟨568, true, (116609/500000)⟩⟩, ⟨.polynomial 22, [13, 47, 89, 72, 38], ⟨129, true, (53249/500000)⟩⟩, ⟨.polynomial 23, [83, 44, 73, 61, 23], ⟨279, true, (141597/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (141597/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨568, true, (116609/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨478, true, (102863/1000000)⟩, ⟨468, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (46477/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [57, 106, 67, 105, 10, 103, 30], ⟨27, true, (123427/1000000)⟩⟩, ⟨.polynomial 25, [73, 77, 58, 88, 68, 83, 22], ⟨126, true, (196509/1000000)⟩⟩, ⟨.polynomial 26, [85, 66, 59, 89, 83, 70, 24], ⟨346, true, (196509/1000000)⟩⟩, ⟨.polynomial 27, [60, 88, 10, 74, 84, 69, 39], ⟨378, true, (61667/500000)⟩⟩, ⟨.polynomial 28, [94, 62, 50, 104, 20, 63, 44], ⟨456, true, (123163/1000000)⟩⟩, ⟨.polynomial 29, [93, 62, 83, 77, 91, 65, 41], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 30, [96, 57, 52, 101, 95, 59, 29], ⟨578, true, (196509/1000000)⟩⟩, ⟨.polynomial 31, [103, 56, 9, 98, 97, 61, 48], ⟨169, true, (61711/500000)⟩⟩]
def state3 : List Endpoint := [⟨169, true, (61711/500000)⟩, ⟨578, true, (196509/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨378, true, (61667/500000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨27, true, (123427/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨169, true, (61711/500000)⟩, ⟨578, true, (196509/1000000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨378, true, (61667/500000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨27, true, (123427/1000000)⟩, ⟨279, true, (141597/1000000)⟩, ⟨129, true, (53249/500000)⟩, ⟨568, true, (116609/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨478, true, (102863/1000000)⟩, ⟨468, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (46477/200000)⟩, ⟨347, true, (233261/1000000)⟩, ⟨356, true, (140361/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨69, true, (230777/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (10066907969941/15687500000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (33884294933899/50200000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 23, 24, 26, 27, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 76, 78, 79, 80, 81, 82, 84, 86, 87, 88, 90, 91, 93, 94, 97, 98, 99, 102, 103, 106, 107, 108, 110, 111, 114] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [22, 41, 70, 62, 19, 42, 27], ⟨67, true, (11943/125000)⟩⟩, ⟨.polynomial 33, [19, 0, 74, 56, 12, 47, 39], ⟨678, true, (3039/31250)⟩⟩, ⟨.polynomial 34, [69, 43, 16, 64, 11, 50, 33], ⟨167, true, (2423/25000)⟩⟩, ⟨.polynomial 35, [63, 0, 55, 58, 62, 49, 27], ⟨467, true, (50199/500000)⟩⟩, ⟨.polynomial 36, [11, 78, 67], ⟨25, true, (309427/1000000)⟩⟩, ⟨.polynomial 37, [26, 4, 60], ⟨37, true, (291783/1000000)⟩⟩, ⟨.polynomial 38, [82, 77, 19], ⟨48, true, (288863/1000000)⟩⟩, ⟨.polynomial 39, [81, 6, 53], ⟨56, true, (35193/125000)⟩⟩]
def state4 : List Endpoint := [⟨56, true, (35193/125000)⟩, ⟨48, true, (288863/1000000)⟩, ⟨37, true, (291783/1000000)⟩, ⟨25, true, (309427/1000000)⟩, ⟨467, true, (50199/500000)⟩, ⟨167, true, (2423/25000)⟩, ⟨678, true, (3039/31250)⟩, ⟨67, true, (11943/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [45, 79, 18], ⟨56, false, (550277/1000000)⟩⟩, ⟨.polynomial 41, [83, 46, 10], ⟨78, false, (293493/500000)⟩⟩, ⟨.polynomial 42, [81, 30, 46], ⟨689, false, (276359/500000)⟩⟩, ⟨.polynomial 43, [77, 75, 14], ⟨245, true, (309163/1000000)⟩⟩, ⟨.polynomial 44, [44, 78, 18], ⟨146, false, (293493/500000)⟩⟩, ⟨.polynomial 45, [45, 28, 62], ⟨247, false, (55111/100000)⟩⟩, ⟨.polynomial 46, [80, 76, 10], ⟨247, true, (143199/500000)⟩⟩, ⟨.polynomial 47, [78, 23, 59], ⟨259, true, (327597/1000000)⟩⟩]
def state5 : List Endpoint := [⟨259, true, (327597/1000000)⟩, ⟨247, true, (143199/500000)⟩, ⟨247, false, (55111/100000)⟩, ⟨146, false, (293493/500000)⟩, ⟨245, true, (309163/1000000)⟩, ⟨689, false, (276359/500000)⟩, ⟨78, false, (293493/500000)⟩, ⟨56, false, (550277/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [42, 32, 65], ⟨137, false, (275117/500000)⟩⟩, ⟨.polynomial 49, [73, 72, 14], ⟨137, true, (7073/25000)⟩⟩, ⟨.polynomial 50, [74, 72, 18], ⟨139, true, (154711/500000)⟩⟩, ⟨.polynomial 51, [23, 72, 59], ⟨389, true, (154667/500000)⟩⟩, ⟨.polynomial 52, [69, 16, 17], ⟨146, true, (145159/500000)⟩⟩, ⟨.polynomial 53, [70, 33, 64], ⟨148, true, (288863/1000000)⟩⟩, ⟨.polynomial 54, [20, 63, 62], ⟨689, true, (17703/62500)⟩⟩, ⟨.polynomial 55, [92, 6], ⟨123, true, (16117/125000)⟩⟩]
def state6 : List Endpoint := [⟨123, true, (16117/125000)⟩, ⟨689, true, (17703/62500)⟩, ⟨148, true, (288863/1000000)⟩, ⟨146, true, (145159/500000)⟩, ⟨389, true, (154667/500000)⟩, ⟨139, true, (154711/500000)⟩, ⟨137, true, (7073/25000)⟩, ⟨137, false, (275117/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [69, 15], ⟨59, true, (32231/250000)⟩⟩, ⟨.polynomial 57, [94, 11], ⟨234, true, (128697/1000000)⟩⟩, ⟨.polynomial 58, [71, 15], ⟨589, true, (64129/500000)⟩⟩, ⟨.polynomial 59, [86], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 60, [85], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [68, 92, 103, 36, 109, 67], ⟨37, false, (622153/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [68, 47, 22, 51, 102, 11, 77], ⟨169, true, (81259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 33, 105, 25, 24, 89, 82], ⟨478, true, (24971/200000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (24971/200000)⟩, ⟨169, true, (81259/500000)⟩, ⟨37, false, (622153/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨589, true, (64129/500000)⟩, ⟨234, true, (128697/1000000)⟩, ⟨59, true, (32231/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [2, 87, 31, 53, 25, 90, 0], ⟨468, true, (127563/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [24, 79, 32, 107, 26, 84, 0], ⟨478, true, (131943/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [71, 44, 105, 26, 112, 45], ⟨36, true, (21569/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [72, 45, 106, 27, 10, 105], ⟨69, true, (236603/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [26, 34, 107, 35, 116, 105, 104], ⟨236, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [73, 14, 1, 108, 74, 12], ⟨56, false, (486567/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [74, 15, 2, 109, 60, 99], ⟨268, true, (106999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [75, 16, 3, 110, 116, 90, 89], ⟨456, true, (153107/1000000)⟩⟩]
def state8 : List Endpoint := [⟨456, true, (153107/1000000)⟩, ⟨268, true, (106999/1000000)⟩, ⟨56, false, (486567/1000000)⟩, ⟨236, true, (122469/1000000)⟩, ⟨69, true, (236603/1000000)⟩, ⟨36, true, (21569/200000)⟩, ⟨478, true, (131943/1000000)⟩, ⟨468, true, (127563/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨456, true, (153107/1000000)⟩, ⟨268, true, (106999/1000000)⟩, ⟨56, false, (486567/1000000)⟩, ⟨236, true, (122469/1000000)⟩, ⟨69, true, (236603/1000000)⟩, ⟨36, true, (21569/200000)⟩, ⟨478, true, (131943/1000000)⟩, ⟨169, true, (81259/500000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨589, true, (64129/500000)⟩, ⟨234, true, (128697/1000000)⟩, ⟨59, true, (32231/250000)⟩, ⟨123, true, (16117/125000)⟩, ⟨689, true, (17703/62500)⟩, ⟨148, true, (288863/1000000)⟩, ⟨146, true, (145159/500000)⟩, ⟨389, true, (154667/500000)⟩, ⟨137, true, (7073/25000)⟩, ⟨259, true, (327597/1000000)⟩, ⟨247, true, (143199/500000)⟩, ⟨146, false, (293493/500000)⟩, ⟨245, true, (309163/1000000)⟩, ⟨56, true, (35193/125000)⟩, ⟨25, true, (309427/1000000)⟩, ⟨467, true, (50199/500000)⟩, ⟨167, true, (2423/25000)⟩, ⟨678, true, (3039/31250)⟩, ⟨67, true, (11943/125000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨279, true, (141597/1000000)⟩, ⟨38, true, (53249/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (46477/200000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (10066907969941/15687500000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 27, 28, 32, 35, 36, 37, 38, 39, 42, 45, 48, 51, 54, 55, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 116, 118, 119, 120] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [48, 14, 4, 76, 78, 10], ⟨568, true, (237881/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [46, 1, 72, 74, 73, 20], ⟨269, true, (74027/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [46, 59, 36, 22, 46], ⟨127, false, (497097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [47, 60, 37, 23, 14, 70], ⟨347, true, (120211/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [48, 61, 38, 24, 17, 42], ⟨137, false, (60427/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [49, 62, 39, 25, 77, 38], ⟨479, true, (110543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [49, 0, 37, 26, 81, 72, 23], ⟨378, true, (20461/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [46, 21, 5, 8, 29, 66, 65], ⟨456, true, (32571/200000)⟩⟩]
def state9 : List Endpoint := [⟨456, true, (32571/200000)⟩, ⟨378, true, (20461/125000)⟩, ⟨479, true, (110543/1000000)⟩, ⟨137, false, (60427/125000)⟩, ⟨347, true, (120211/500000)⟩, ⟨127, false, (497097/1000000)⟩, ⟨269, true, (74027/500000)⟩, ⟨568, true, (237881/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [46, 24, 72, 38, 16, 17], ⟨456, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [47, 66, 27, 5, 20, 53], ⟨247, false, (486919/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [48, 67, 28, 6, 23, 84], ⟨127, true, (118847/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [49, 68, 29, 7, 19, 20], ⟨457, false, (51807/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [50, 69, 30, 8, 77, 72], ⟨157, true, (56751/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [49, 0, 31, 42, 97, 37, 96], ⟨27, true, (162859/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 40, 77, 78, 79, 43], ⟨356, true, (20117/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 41, 78, 79, 81, 30, 21], ⟨468, true, (34543/250000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (34543/250000)⟩, ⟨356, true, (20117/125000)⟩, ⟨27, true, (162859/1000000)⟩, ⟨157, true, (56751/500000)⟩, ⟨457, false, (51807/250000)⟩, ⟨127, true, (118847/500000)⟩, ⟨247, false, (486919/1000000)⟩, ⟨456, false, (273533/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [37, 42, 41, 73, 74, 72, 70], ⟨579, true, (122469/1000000)⟩⟩, ⟨.polynomial 61, [72, 44], ⟨58, true, (348549/500000)⟩⟩, ⟨.polynomial 62, [46, 70], ⟨89, true, (347697/500000)⟩⟩, ⟨.polynomial 63, [88, 45], ⟨124, true, (69677/100000)⟩⟩, ⟨.polynomial 64, [83, 45], ⟨134, true, (87531/125000)⟩⟩, ⟨.polynomial 65, [7, 100, 91], ⟨25, true, (348859/1000000)⟩⟩, ⟨.polynomial 66, [27, 26, 84], ⟨39, true, (54681/125000)⟩⟩, ⟨.polynomial 67, [104, 99, 7], ⟨48, true, (81043/250000)⟩⟩]
def state11 : List Endpoint := [⟨48, true, (81043/250000)⟩, ⟨39, true, (54681/125000)⟩, ⟨25, true, (348859/1000000)⟩, ⟨134, true, (87531/125000)⟩, ⟨124, true, (69677/100000)⟩, ⟨89, true, (347697/500000)⟩, ⟨58, true, (348549/500000)⟩, ⟨579, true, (122469/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [27, 93, 87], ⟨237, true, (308469/1000000)⟩⟩, ⟨.polynomial 69, [28, 23, 87], ⟨239, true, (363523/1000000)⟩⟩, ⟨.polynomial 70, [99, 97, 18], ⟨245, true, (69771/200000)⟩⟩, ⟨.polynomial 71, [97, 16, 14], ⟨125, true, (111049/250000)⟩⟩, ⟨.polynomial 72, [99, 29, 27], ⟨258, true, (10947/25000)⟩⟩, ⟨.polynomial 73, [25, 90, 23], ⟨349, true, (88793/200000)⟩⟩, ⟨.polynomial 74, [59, 91, 13], ⟨359, true, (179011/500000)⟩⟩, ⟨.polynomial 75, [95, 93, 38], ⟨139, true, (174259/500000)⟩⟩]
def state12 : List Endpoint := [⟨139, true, (174259/500000)⟩, ⟨359, true, (179011/500000)⟩, ⟨349, true, (88793/200000)⟩, ⟨258, true, (10947/25000)⟩, ⟨125, true, (111049/250000)⟩, ⟨245, true, (69771/200000)⟩, ⟨239, true, (363523/1000000)⟩, ⟨237, true, (308469/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨139, true, (174259/500000)⟩, ⟨359, true, (179011/500000)⟩, ⟨349, true, (88793/200000)⟩, ⟨258, true, (10947/25000)⟩, ⟨125, true, (111049/250000)⟩, ⟨245, true, (69771/200000)⟩, ⟨239, true, (363523/1000000)⟩, ⟨237, true, (308469/1000000)⟩, ⟨48, true, (81043/250000)⟩, ⟨39, true, (54681/125000)⟩, ⟨25, true, (348859/1000000)⟩, ⟨134, true, (87531/125000)⟩, ⟨124, true, (69677/100000)⟩, ⟨89, true, (347697/500000)⟩, ⟨58, true, (348549/500000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨468, true, (34543/250000)⟩, ⟨356, true, (20117/125000)⟩, ⟨457, false, (51807/250000)⟩, ⟨247, false, (486919/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨378, true, (20461/125000)⟩, ⟨479, true, (110543/1000000)⟩, ⟨137, false, (60427/125000)⟩, ⟨127, false, (497097/1000000)⟩, ⟨568, true, (237881/1000000)⟩, ⟨56, false, (486567/1000000)⟩, ⟨236, true, (122469/1000000)⟩, ⟨478, true, (131943/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨59, true, (32231/250000)⟩, ⟨689, true, (17703/62500)⟩, ⟨137, true, (7073/25000)⟩, ⟨247, true, (143199/500000)⟩, ⟨56, true, (35193/125000)⟩, ⟨467, true, (50199/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 25, 26, 27, 29, 31, 34, 35, 38, 40, 44, 46, 50, 52, 55, 57, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 115, 116] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 76, [21, 61, 52], ⟨389, true, (43711/125000)⟩⟩, ⟨.polynomial 77, [58, 29, 55], ⟨148, true, (317943/1000000)⟩⟩, ⟨.polynomial 78, [37, 24, 55], ⟨469, true, (303941/1000000)⟩⟩, ⟨.polynomial 79, [58, 18, 56], ⟨569, true, (308469/1000000)⟩⟩, ⟨.polynomial 4, [85, 18, 14, 40, 55], ⟨28, true, (116353/1000000)⟩⟩, ⟨.polynomial 7, [39, 18, 35, 79, 55], ⟨69, true, (237051/1000000)⟩⟩, ⟨.polynomial 80, [85, 61, 82, 23, 32], ⟨357, true, (10213/62500)⟩⟩, ⟨.polynomial 81, [66, 3, 65, 32, 27], ⟨589, true, (46439/250000)⟩⟩]
def state13 : List Endpoint := [⟨589, true, (46439/250000)⟩, ⟨357, true, (10213/62500)⟩, ⟨69, true, (237051/1000000)⟩, ⟨28, true, (116353/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨469, true, (303941/1000000)⟩, ⟨148, true, (317943/1000000)⟩, ⟨389, true, (43711/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 17, [19, 64, 8, 68, 46], ⟨149, true, (7713/62500)⟩⟩, ⟨.polynomial 82, [87, 79, 43, 81, 29], ⟨26, true, (127343/1000000)⟩⟩, ⟨.polynomial 83, [82, 35, 80, 26, 30], ⟨268, true, (7991/62500)⟩⟩, ⟨.polynomial 84, [83, 7, 81, 8, 31], ⟨269, true, (26027/125000)⟩⟩, ⟨.polynomial 85, [89, 81, 88, 45, 30], ⟨27, true, (85133/500000)⟩⟩, ⟨.polynomial 20, [8, 12, 26, 86, 54], ⟨38, true, (30051/250000)⟩⟩, ⟨.polynomial 21, [28, 45, 88, 6, 63], ⟨568, true, (244983/1000000)⟩⟩, ⟨.polynomial 86, [88, 9, 14, 5, 21, 89, 56], ⟨36, true, (3579/31250)⟩⟩]
def state14 : List Endpoint := [⟨36, true, (3579/31250)⟩, ⟨568, true, (244983/1000000)⟩, ⟨38, true, (30051/250000)⟩, ⟨27, true, (85133/500000)⟩, ⟨269, true, (26027/125000)⟩, ⟨268, true, (7991/62500)⟩, ⟨26, true, (127343/1000000)⟩, ⟨149, true, (7713/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 87, [80, 85, 79, 20, 48, 86, 64], ⟨167, true, (10129/100000)⟩⟩, ⟨.polynomial 88, [69, 87, 48, 86, 70, 20, 59], ⟨678, true, (100551/1000000)⟩⟩, ⟨.polynomial 26, [30, 81, 75, 45, 51, 82, 42], ⟨346, true, (206849/1000000)⟩⟩, ⟨.polynomial 89, [53, 80, 74, 28, 95, 81, 56], ⟨67, true, (100287/1000000)⟩⟩, ⟨.polynomial 90, [25, 82, 90, 22, 92, 21, 40], ⟨239, true, (391281/1000000)⟩⟩, ⟨.polynomial 91, [33, 82, 78, 0, 54, 21, 60], ⟨127, true, (244331/1000000)⟩⟩, ⟨.polynomial 92, [94, 83, 90, 24, 55, 84, 69], ⟨467, true, (101691/1000000)⟩⟩, ⟨.polynomial 93, [28, 76, 93, 45, 95, 38, 43], ⟨279, true, (24729/125000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (24729/125000)⟩, ⟨467, true, (101691/1000000)⟩, ⟨127, true, (244331/1000000)⟩, ⟨239, true, (391281/1000000)⟩, ⟨67, true, (100287/1000000)⟩, ⟨346, true, (206849/1000000)⟩, ⟨678, true, (100551/1000000)⟩, ⟨167, true, (10129/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 36, [11, 100, 93], ⟨25, true, (178133/500000)⟩⟩, ⟨.polynomial 37, [9, 5, 88], ⟨37, true, (61563/200000)⟩⟩, ⟨.polynomial 39, [102, 6, 81], ⟨56, true, (286287/1000000)⟩⟩, ⟨.polynomial 94, [54, 15, 89], ⟨239, true, (84737/200000)⟩⟩, ⟨.polynomial 46, [100, 96, 5], ⟨247, true, (287691/1000000)⟩⟩, ⟨.polynomial 95, [97, 18, 11], ⟨278, true, (321407/1000000)⟩⟩, ⟨.polynomial 49, [94, 93, 13], ⟨137, true, (28729/100000)⟩⟩, ⟨.polynomial 52, [88, 8, 14], ⟨146, true, (295981/1000000)⟩⟩]
def state16 : List Endpoint := [⟨146, true, (295981/1000000)⟩, ⟨137, true, (28729/100000)⟩, ⟨278, true, (321407/1000000)⟩, ⟨247, true, (287691/1000000)⟩, ⟨239, true, (84737/200000)⟩, ⟨56, true, (286287/1000000)⟩, ⟨37, true, (61563/200000)⟩, ⟨25, true, (178133/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 96, [9, 54, 85], ⟨469, true, (152617/500000)⟩⟩, ⟨.polynomial 54, [15, 86, 85], ⟨689, true, (286551/1000000)⟩⟩, ⟨.polynomial 55, [41, 57], ⟨123, true, (81351/500000)⟩⟩, ⟨.polynomial 56, [31, 61], ⟨59, true, (20219/125000)⟩⟩, ⟨.polynomial 57, [43, 55], ⟨234, true, (80823/500000)⟩⟩, ⟨.polynomial 59, [48], ⟨145, false, (37469/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [89, 55, 11, 22, 113, 38, 94], ⟨169, true, (176459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [90, 32, 115, 13, 114, 39, 95], ⟨179, true, (120111/1000000)⟩⟩]
def state17 : List Endpoint := [⟨179, true, (120111/1000000)⟩, ⟨169, true, (176459/1000000)⟩, ⟨145, false, (37469/125000)⟩, ⟨234, true, (80823/500000)⟩, ⟨59, true, (20219/125000)⟩, ⟨123, true, (81351/500000)⟩, ⟨689, true, (286551/1000000)⟩, ⟨469, true, (152617/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨179, true, (120111/1000000)⟩, ⟨169, true, (176459/1000000)⟩, ⟨145, false, (37469/125000)⟩, ⟨234, true, (80823/500000)⟩, ⟨59, true, (20219/125000)⟩, ⟨123, true, (81351/500000)⟩, ⟨689, true, (286551/1000000)⟩, ⟨469, true, (152617/500000)⟩, ⟨146, true, (295981/1000000)⟩, ⟨137, true, (28729/100000)⟩, ⟨278, true, (321407/1000000)⟩, ⟨247, true, (287691/1000000)⟩, ⟨239, true, (84737/200000)⟩, ⟨56, true, (286287/1000000)⟩, ⟨25, true, (178133/500000)⟩, ⟨279, true, (24729/125000)⟩, ⟨467, true, (101691/1000000)⟩, ⟨127, true, (244331/1000000)⟩, ⟨67, true, (100287/1000000)⟩, ⟨346, true, (206849/1000000)⟩, ⟨678, true, (100551/1000000)⟩, ⟨167, true, (10129/100000)⟩, ⟨36, true, (3579/31250)⟩, ⟨568, true, (244983/1000000)⟩, ⟨38, true, (30051/250000)⟩, ⟨269, true, (26027/125000)⟩, ⟨268, true, (7991/62500)⟩, ⟨149, true, (7713/62500)⟩, ⟨589, true, (46439/250000)⟩, ⟨357, true, (10213/62500)⟩, ⟨569, true, (308469/1000000)⟩, ⟨148, true, (317943/1000000)⟩, ⟨389, true, (43711/125000)⟩, ⟨245, true, (69771/200000)⟩, ⟨48, true, (81043/250000)⟩, ⟨134, true, (87531/125000)⟩, ⟨124, true, (69677/100000)⟩, ⟨89, true, (347697/500000)⟩, ⟨58, true, (348549/500000)⟩, ⟨468, true, (34543/250000)⟩, ⟨56, false, (486567/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 31, 32, 33, 36, 38, 39, 45, 48, 51, 52, 53, 54, 56, 66, 69, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [40, 60, 18, 81, 34, 64, 39], ⟨478, true, (145819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [56, 24, 80, 14, 5, 38], ⟨69, true, (244297/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [56, 8, 0, 81, 57, 6], ⟨56, false, (479781/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [57, 9, 1, 82, 88, 81, 15], ⟨236, true, (128087/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [58, 10, 2, 83, 42, 32], ⟨568, true, (24761/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [56, 67, 22, 16, 56], ⟨127, false, (123951/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [57, 68, 23, 17, 9, 41], ⟨347, true, (246993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [58, 69, 24, 18, 12, 52], ⟨137, false, (23927/50000)⟩⟩]
def state18 : List Endpoint := [⟨137, false, (23927/50000)⟩, ⟨347, true, (246993/1000000)⟩, ⟨127, false, (123951/250000)⟩, ⟨568, true, (24761/100000)⟩, ⟨236, true, (128087/1000000)⟩, ⟨56, false, (479781/1000000)⟩, ⟨69, true, (244297/1000000)⟩, ⟨478, true, (145819/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [59, 70, 25, 19, 84, 35], ⟨479, true, (57071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [59, 16, 34, 86, 60, 36], ⟨146, false, (70273/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [60, 1, 25, 21, 88, 81, 42], ⟨378, true, (44313/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [57, 17, 36, 37, 44, 75, 74], ⟨456, true, (88323/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [58, 69, 27, 22, 45, 76, 75], ⟨457, true, (120147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [58, 21, 82, 32, 54, 15], ⟨456, false, (136029/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [59, 76, 23, 7, 17, 65], ⟨247, false, (479053/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [60, 77, 24, 8, 20, 51], ⟨127, true, (61411/250000)⟩⟩]
def state19 : List Endpoint := [⟨127, true, (61411/250000)⟩, ⟨247, false, (479053/1000000)⟩, ⟨456, false, (136029/500000)⟩, ⟨457, true, (120147/1000000)⟩, ⟨456, true, (88323/500000)⟩, ⟨378, true, (44313/250000)⟩, ⟨146, false, (70273/125000)⟩, ⟨479, true, (57071/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [61, 78, 25, 9, 86, 81], ⟨157, true, (57059/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [60, 0, 26, 46, 102, 31, 101], ⟨27, true, (179291/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [10, 39, 86, 87, 88, 47], ⟨356, true, (166629/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 40, 87, 88, 90, 50, 18], ⟨468, true, (7349/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [10, 41, 36, 82, 83, 81, 50], ⟨579, true, (32161/250000)⟩⟩, ⟨.polynomial 61, [81, 41], ⟨58, true, (700401/1000000)⟩⟩, ⟨.polynomial 62, [40, 80], ⟨89, true, (700137/1000000)⟩⟩, ⟨.polynomial 63, [96, 44], ⟨124, true, (35057/50000)⟩⟩]
def state20 : List Endpoint := [⟨124, true, (35057/50000)⟩, ⟨89, true, (700137/1000000)⟩, ⟨58, true, (700401/1000000)⟩, ⟨579, true, (32161/250000)⟩, ⟨468, true, (7349/50000)⟩, ⟨356, true, (166629/1000000)⟩, ⟨27, true, (179291/1000000)⟩, ⟨157, true, (57059/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 64, [92, 40], ⟨134, true, (701541/1000000)⟩⟩, ⟨.polynomial 65, [7, 106, 99], ⟨25, true, (365291/1000000)⟩⟩, ⟨.polynomial 66, [48, 24, 93], ⟨39, true, (18073/40000)⟩⟩, ⟨.polynomial 67, [109, 106, 7], ⟨48, true, (16649/50000)⟩⟩, ⟨.polynomial 97, [24, 103, 9], ⟨235, true, (96929/250000)⟩⟩, ⟨.polynomial 68, [25, 102, 97], ⟨237, true, (314087/1000000)⟩⟩, ⟨.polynomial 69, [26, 55, 97], ⟨239, true, (429303/1000000)⟩⟩, ⟨.polynomial 70, [108, 106, 19], ⟨245, true, (181323/500000)⟩⟩]
def state21 : List Endpoint := [⟨245, true, (181323/500000)⟩, ⟨239, true, (429303/1000000)⟩, ⟨237, true, (314087/1000000)⟩, ⟨235, true, (96929/250000)⟩, ⟨48, true, (16649/50000)⟩, ⟨39, true, (18073/40000)⟩, ⟨25, true, (365291/1000000)⟩, ⟨134, true, (701541/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨245, true, (181323/500000)⟩, ⟨239, true, (429303/1000000)⟩, ⟨237, true, (314087/1000000)⟩, ⟨235, true, (96929/250000)⟩, ⟨48, true, (16649/50000)⟩, ⟨39, true, (18073/40000)⟩, ⟨25, true, (365291/1000000)⟩, ⟨134, true, (701541/1000000)⟩, ⟨124, true, (35057/50000)⟩, ⟨89, true, (700137/1000000)⟩, ⟨58, true, (700401/1000000)⟩, ⟨579, true, (32161/250000)⟩, ⟨468, true, (7349/50000)⟩, ⟨356, true, (166629/1000000)⟩, ⟨157, true, (57059/500000)⟩, ⟨127, true, (61411/250000)⟩, ⟨247, false, (479053/1000000)⟩, ⟨456, false, (136029/500000)⟩, ⟨457, true, (120147/1000000)⟩, ⟨378, true, (44313/250000)⟩, ⟨479, true, (57071/500000)⟩, ⟨137, false, (23927/50000)⟩, ⟨347, true, (246993/1000000)⟩, ⟨127, false, (123951/250000)⟩, ⟨568, true, (24761/100000)⟩, ⟨236, true, (128087/1000000)⟩, ⟨56, false, (479781/1000000)⟩, ⟨478, true, (145819/1000000)⟩, ⟨179, true, (120111/1000000)⟩, ⟨169, true, (176459/1000000)⟩, ⟨145, false, (37469/125000)⟩, ⟨59, true, (20219/125000)⟩, ⟨689, true, (286551/1000000)⟩, ⟨137, true, (28729/100000)⟩, ⟨247, true, (287691/1000000)⟩, ⟨56, true, (286287/1000000)⟩, ⟨279, true, (24729/125000)⟩, ⟨467, true, (101691/1000000)⟩, ⟨38, true, (30051/250000)⟩, ⟨268, true, (7991/62500)⟩, ⟨149, true, (7713/62500)⟩, ⟨357, true, (10213/62500)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨125, false, (10365793997/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 38, 41, 43, 45, 47, 48, 56, 58, 59, 61, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 71, [73, 15, 14], ⟨125, true, (226381/500000)⟩⟩, ⟨.polynomial 72, [75, 40, 25], ⟨258, true, (234233/500000)⟩⟩, ⟨.polynomial 98, [75, 38, 13], ⟨259, true, (104869/250000)⟩⟩, ⟨.polynomial 73, [25, 68, 23], ⟨349, true, (90827/200000)⟩⟩, ⟨.polynomial 74, [45, 69, 15], ⟨359, true, (96263/250000)⟩⟩, ⟨.polynomial 75, [73, 71, 34], ⟨139, true, (362459/1000000)⟩⟩, ⟨.polynomial 76, [25, 71, 63], ⟨389, true, (90813/250000)⟩⟩, ⟨.polynomial 77, [69, 34, 66], ⟨148, true, (331819/1000000)⟩⟩]
def state22 : List Endpoint := [⟨148, true, (331819/1000000)⟩, ⟨389, true, (90813/250000)⟩, ⟨139, true, (362459/1000000)⟩, ⟨359, true, (96263/250000)⟩, ⟨349, true, (90827/200000)⟩, ⟨259, true, (104869/250000)⟩, ⟨258, true, (234233/500000)⟩, ⟨125, true, (226381/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 78, [45, 28, 66], ⟨469, true, (308833/1000000)⟩⟩, ⟨.polynomial 79, [69, 20, 67], ⟨569, true, (78661/250000)⟩⟩, ⟨.polynomial 4, [94, 20, 16, 48, 66], ⟨28, true, (31103/250000)⟩⟩, ⟨.polynomial 7, [46, 20, 42, 89, 66], ⟨69, true, (122923/500000)⟩⟩, ⟨.polynomial 99, [12, 52, 20, 75, 62], ⟨145, true, (125453/1000000)⟩⟩, ⟨.polynomial 80, [95, 73, 93, 26, 39], ⟨357, true, (83411/500000)⟩⟩, ⟨.polynomial 81, [78, 4, 77, 38, 31], ⟨589, true, (961/5000)⟩⟩, ⟨.polynomial 17, [22, 76, 9, 2, 59], ⟨149, true, (25263/200000)⟩⟩]
def state23 : List Endpoint := [⟨149, true, (25263/200000)⟩, ⟨589, true, (961/5000)⟩, ⟨357, true, (83411/500000)⟩, ⟨145, true, (125453/1000000)⟩, ⟨69, true, (122923/500000)⟩, ⟨28, true, (31103/250000)⟩, ⟨569, true, (78661/250000)⟩, ⟨469, true, (308833/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 82, [97, 90, 51, 92, 33], ⟨26, true, (25931/200000)⟩⟩, ⟨.polynomial 83, [93, 41, 91, 29, 34], ⟨268, true, (67443/500000)⟩⟩, ⟨.polynomial 84, [94, 8, 92, 9, 35], ⟨269, true, (26641/125000)⟩⟩, ⟨.polynomial 86, [96, 7, 12, 2, 20, 97, 65], ⟨36, true, (12537/100000)⟩⟩, ⟨.polynomial 100, [98, 17, 52, 26, 29, 94, 68], ⟨69, true, (253459/1000000)⟩⟩, ⟨.polynomial 101, [28, 94, 83, 24, 54, 21, 70], ⟨347, true, (249779/1000000)⟩⟩, ⟨.polynomial 87, [90, 95, 89, 21, 55, 96, 75], ⟨167, true, (12861/125000)⟩⟩, ⟨.polynomial 88, [80, 97, 55, 96, 81, 21, 70], ⟨678, true, (3273/31250)⟩⟩]
def state24 : List Endpoint := [⟨678, true, (3273/31250)⟩, ⟨167, true, (12861/125000)⟩, ⟨347, true, (249779/1000000)⟩, ⟨69, true, (253459/1000000)⟩, ⟨36, true, (12537/100000)⟩, ⟨269, true, (26641/125000)⟩, ⟨268, true, (67443/500000)⟩, ⟨26, true, (25931/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 26, [32, 91, 86, 49, 58, 92, 47], ⟨346, true, (6547/31250)⟩⟩, ⟨.polynomial 89, [60, 90, 85, 30, 105, 91, 68], ⟨67, true, (12831/125000)⟩⟩, ⟨.polynomial 91, [34, 91, 88, 27, 60, 20, 71], ⟨127, true, (127273/500000)⟩⟩, ⟨.polynomial 92, [103, 92, 99, 23, 61, 93, 79], ⟨467, true, (103107/1000000)⟩⟩, ⟨.polynomial 102, [89, 6, 22, 46, 23, 90, 72], ⟨479, true, (117043/1000000)⟩⟩, ⟨.polynomial 103, [29, 57, 92, 2, 26, 91, 79], ⟨157, true, (30303/250000)⟩⟩, ⟨.polynomial 93, [30, 88, 104, 1, 106, 41, 47], ⟨279, true, (207951/1000000)⟩⟩, ⟨.polynomial 37, [11, 5, 98], ⟨37, true, (160509/500000)⟩⟩]
def state25 : List Endpoint := [⟨37, true, (160509/500000)⟩, ⟨279, true, (207951/1000000)⟩, ⟨157, true, (30303/250000)⟩, ⟨479, true, (117043/1000000)⟩, ⟨467, true, (103107/1000000)⟩, ⟨127, true, (127273/500000)⟩, ⟨67, true, (12831/125000)⟩, ⟨346, true, (6547/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨37, true, (160509/500000)⟩, ⟨279, true, (207951/1000000)⟩, ⟨157, true, (30303/250000)⟩, ⟨479, true, (117043/1000000)⟩, ⟨467, true, (103107/1000000)⟩, ⟨127, true, (127273/500000)⟩, ⟨67, true, (12831/125000)⟩, ⟨346, true, (6547/31250)⟩, ⟨678, true, (3273/31250)⟩, ⟨167, true, (12861/125000)⟩, ⟨347, true, (249779/1000000)⟩, ⟨69, true, (253459/1000000)⟩, ⟨36, true, (12537/100000)⟩, ⟨269, true, (26641/125000)⟩, ⟨268, true, (67443/500000)⟩, ⟨149, true, (25263/200000)⟩, ⟨589, true, (961/5000)⟩, ⟨357, true, (83411/500000)⟩, ⟨145, true, (125453/1000000)⟩, ⟨28, true, (31103/250000)⟩, ⟨569, true, (78661/250000)⟩, ⟨148, true, (331819/1000000)⟩, ⟨389, true, (90813/250000)⟩, ⟨139, true, (362459/1000000)⟩, ⟨245, true, (181323/500000)⟩, ⟨237, true, (314087/1000000)⟩, ⟨48, true, (16649/50000)⟩, ⟨25, true, (365291/1000000)⟩, ⟨134, true, (701541/1000000)⟩, ⟨58, true, (700401/1000000)⟩, ⟨468, true, (7349/50000)⟩, ⟨356, true, (166629/1000000)⟩, ⟨247, false, (479053/1000000)⟩, ⟨137, false, (23927/50000)⟩, ⟨236, true, (128087/1000000)⟩, ⟨56, false, (479781/1000000)⟩, ⟨145, false, (37469/125000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 24, 25, 26, 32, 34, 36, 38, 39, 42, 44, 45, 48, 53, 57, 58, 62, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 104, [12, 11, 60], ⟨39, true, (471829/1000000)⟩⟩, ⟨.polynomial 39, [75, 7, 55], ⟨56, true, (36081/125000)⟩⟩, ⟨.polynomial 94, [36, 15, 62], ⟨239, true, (86843/200000)⟩⟩, ⟨.polynomial 105, [27, 48, 39], ⟨125, false, (813601/1000000)⟩⟩, ⟨.polynomial 46, [74, 70, 8], ⟨247, true, (289107/1000000)⟩⟩, ⟨.polynomial 106, [72, 10, 7], ⟨125, true, (234379/500000)⟩⟩, ⟨.polynomial 95, [72, 20, 14], ⟨278, true, (166311/500000)⟩⟩, ⟨.polynomial 107, [17, 66, 10], ⟨349, true, (229911/500000)⟩⟩]
def state26 : List Endpoint := [⟨349, true, (229911/500000)⟩, ⟨278, true, (166311/500000)⟩, ⟨125, true, (234379/500000)⟩, ⟨247, true, (289107/1000000)⟩, ⟨125, false, (813601/1000000)⟩, ⟨239, true, (86843/200000)⟩, ⟨56, true, (36081/125000)⟩, ⟨39, true, (471829/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 49, [70, 69, 17], ⟨137, true, (36111/125000)⟩⟩, ⟨.polynomial 52, [65, 13, 18], ⟨146, true, (59799/200000)⟩⟩, ⟨.polynomial 96, [14, 13, 62], ⟨469, true, (6263/20000)⟩⟩, ⟨.polynomial 54, [19, 63, 62], ⟨689, true, (18171/62500)⟩⟩, ⟨.polynomial 55, [37, 45], ⟨123, true, (167163/1000000)⟩⟩, ⟨.polynomial 56, [33, 48], ⟨59, true, (167077/1000000)⟩⟩, ⟨.polynomial 57, [39, 46], ⟨234, true, (33401/200000)⟩⟩, ⟨.polynomial 59, [33], ⟨134, false, (874547/1000000)⟩⟩]
def state27 : List Endpoint := [⟨134, false, (874547/1000000)⟩, ⟨234, true, (33401/200000)⟩, ⟨59, true, (167077/1000000)⟩, ⟨123, true, (167163/1000000)⟩, ⟨689, true, (18171/62500)⟩, ⟨469, true, (6263/20000)⟩, ⟨146, true, (59799/200000)⟩, ⟨137, true, (36111/125000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 59, [44], ⟨145, false, (298459/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [67, 48, 15, 29, 90, 40, 72], ⟨169, true, (90869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [68, 35, 92, 18, 91, 41, 73], ⟨179, true, (12159/100000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 73, 25, 93, 45, 77, 49], ⟨478, true, (7499/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [68, 8, 31, 92, 69, 6], ⟨56, false, (475031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [69, 9, 32, 93, 99, 92, 18], ⟨236, true, (32301/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [70, 10, 33, 94, 51, 38], ⟨568, true, (126359/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [68, 79, 28, 18, 68], ⟨127, false, (123597/250000)⟩⟩]
def state28 : List Endpoint := [⟨127, false, (123597/250000)⟩, ⟨568, true, (126359/500000)⟩, ⟨236, true, (32301/250000)⟩, ⟨56, false, (475031/1000000)⟩, ⟨478, true, (7499/50000)⟩, ⟨179, true, (12159/100000)⟩, ⟨169, true, (90869/500000)⟩, ⟨145, false, (298459/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [69, 80, 29, 19, 11, 8], ⟨137, false, (475553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [69, 14, 38, 95, 70, 40], ⟨146, false, (139241/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 29, 27, 21, 97, 90, 48], ⟨378, true, (182141/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [68, 15, 40, 41, 51, 85, 84], ⟨456, true, (91221/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [69, 79, 29, 21, 47, 76], ⟨78, false, (562343/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [70, 80, 30, 22, 53, 87, 86], ⟨457, true, (12161/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 20, 92, 37, 67, 13], ⟨456, false, (135827/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [15, 87, 22, 41, 16, 76], ⟨247, false, (475997/1000000)⟩⟩]
def state29 : List Endpoint := [⟨247, false, (475997/1000000)⟩, ⟨456, false, (135827/500000)⟩, ⟨457, true, (12161/100000)⟩, ⟨78, false, (562343/1000000)⟩, ⟨456, true, (91221/500000)⟩, ⟨378, true, (182141/1000000)⟩, ⟨146, false, (139241/250000)⟩, ⟨137, false, (475553/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [71, 34, 23, 49, 110, 59, 109], ⟨27, true, (36549/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [8, 42, 94, 95, 96, 50], ⟨356, true, (168343/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 43, 95, 96, 98, 55, 14], ⟨468, true, (75423/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 44, 39, 91, 92, 90, 55], ⟨579, true, (130009/1000000)⟩⟩, ⟨.polynomial 61, [90, 44], ⟨58, true, (352293/500000)⟩⟩, ⟨.polynomial 62, [43, 89], ⟨89, true, (351249/500000)⟩⟩, ⟨.polynomial 63, [104, 47], ⟨124, true, (351369/500000)⟩⟩, ⟨.polynomial 64, [100, 43], ⟨134, true, (702957/1000000)⟩⟩]
def state30 : List Endpoint := [⟨134, true, (702957/1000000)⟩, ⟨124, true, (351369/500000)⟩, ⟨89, true, (351249/500000)⟩, ⟨58, true, (352293/500000)⟩, ⟨579, true, (130009/1000000)⟩, ⟨468, true, (75423/500000)⟩, ⟨356, true, (168343/1000000)⟩, ⟨27, true, (36549/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨134, true, (702957/1000000)⟩, ⟨124, true, (351369/500000)⟩, ⟨89, true, (351249/500000)⟩, ⟨58, true, (352293/500000)⟩, ⟨579, true, (130009/1000000)⟩, ⟨468, true, (75423/500000)⟩, ⟨356, true, (168343/1000000)⟩, ⟨27, true, (36549/200000)⟩, ⟨247, false, (475997/1000000)⟩, ⟨456, false, (135827/500000)⟩, ⟨457, true, (12161/100000)⟩, ⟨78, false, (562343/1000000)⟩, ⟨456, true, (91221/500000)⟩, ⟨378, true, (182141/1000000)⟩, ⟨137, false, (475553/1000000)⟩, ⟨127, false, (123597/250000)⟩, ⟨568, true, (126359/500000)⟩, ⟨236, true, (32301/250000)⟩, ⟨56, false, (475031/1000000)⟩, ⟨478, true, (7499/50000)⟩, ⟨179, true, (12159/100000)⟩, ⟨169, true, (90869/500000)⟩, ⟨145, false, (298459/1000000)⟩, ⟨689, true, (18171/62500)⟩, ⟨469, true, (6263/20000)⟩, ⟨137, true, (36111/125000)⟩, ⟨349, true, (229911/500000)⟩, ⟨125, true, (234379/500000)⟩, ⟨247, true, (289107/1000000)⟩, ⟨125, false, (813601/1000000)⟩, ⟨56, true, (36081/125000)⟩, ⟨39, true, (471829/1000000)⟩, ⟨279, true, (207951/1000000)⟩, ⟨346, true, (6547/31250)⟩, ⟨69, true, (253459/1000000)⟩, ⟨269, true, (26641/125000)⟩, ⟨268, true, (67443/500000)⟩, ⟨149, true, (25263/200000)⟩, ⟨357, true, (83411/500000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 31, 32, 34, 35, 36, 38, 39, 41, 47, 51, 53, 54, 55, 57, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 65, [7, 76, 69], ⟨25, true, (73749/200000)⟩⟩, ⟨.polynomial 67, [78, 75, 6], ⟨48, true, (168423/500000)⟩⟩, ⟨.polynomial 97, [19, 72, 8], ⟨235, true, (390547/1000000)⟩⟩, ⟨.polynomial 69, [20, 38, 65], ⟨239, true, (108833/250000)⟩⟩, ⟨.polynomial 70, [76, 74, 16], ⟨245, true, (184221/500000)⟩⟩, ⟨.polynomial 72, [75, 41, 21], ⟨258, true, (120151/250000)⟩⟩, ⟨.polynomial 98, [75, 38, 10], ⟨259, true, (5387/12500)⟩⟩, ⟨.polynomial 74, [45, 68, 11], ⟨359, true, (389831/1000000)⟩⟩]
def state31 : List Endpoint := [⟨359, true, (389831/1000000)⟩, ⟨259, true, (5387/12500)⟩, ⟨258, true, (120151/250000)⟩, ⟨245, true, (184221/500000)⟩, ⟨239, true, (108833/250000)⟩, ⟨235, true, (390547/1000000)⟩, ⟨48, true, (168423/500000)⟩, ⟨25, true, (73749/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 75, [72, 70, 29], ⟨139, true, (183869/500000)⟩⟩, ⟨.polynomial 76, [22, 70, 62], ⟨389, true, (368141/1000000)⟩⟩, ⟨.polynomial 77, [68, 29, 65], ⟨148, true, (16799/50000)⟩⟩, ⟨.polynomial 79, [67, 15, 65], ⟨569, true, (316009/1000000)⟩⟩, ⟨.polynomial 99, [7, 49, 13, 71, 58], ⟨145, true, (127661/1000000)⟩⟩, ⟨.polynomial 80, [91, 69, 89, 19, 31], ⟨357, true, (84413/500000)⟩⟩, ⟨.polynomial 81, [74, 2, 73, 30, 23], ⟨589, true, (97351/500000)⟩⟩, ⟨.polynomial 17, [15, 72, 6, 2, 56], ⟨149, true, (128147/1000000)⟩⟩]
def state32 : List Endpoint := [⟨149, true, (128147/1000000)⟩, ⟨589, true, (97351/500000)⟩, ⟨357, true, (84413/500000)⟩, ⟨145, true, (127661/1000000)⟩, ⟨569, true, (316009/1000000)⟩, ⟨148, true, (16799/50000)⟩, ⟨389, true, (368141/1000000)⟩, ⟨139, true, (183869/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 82, [93, 86, 46, 88, 25], ⟨26, true, (4083/31250)⟩⟩, ⟨.polynomial 108, [89, 23, 87, 50, 26], ⟨236, true, (64677/500000)⟩⟩, ⟨.polynomial 83, [90, 34, 88, 23, 27], ⟨268, true, (138159/1000000)⟩⟩, ⟨.polynomial 84, [91, 7, 89, 43, 28], ⟨269, true, (21539/100000)⟩⟩, ⟨.polynomial 86, [93, 54, 10, 3, 16, 94, 63], ⟨36, true, (127961/1000000)⟩⟩, ⟨.polynomial 100, [95, 14, 44, 20, 23, 91, 66], ⟨69, true, (258097/1000000)⟩⟩, ⟨.polynomial 101, [22, 91, 80, 19, 47, 17, 51], ⟨347, true, (127909/500000)⟩⟩, ⟨.polynomial 87, [87, 92, 86, 50, 48, 93, 72], ⟨167, true, (105061/1000000)⟩⟩]
def state33 : List Endpoint := [⟨167, true, (105061/1000000)⟩, ⟨347, true, (127909/500000)⟩, ⟨69, true, (258097/1000000)⟩, ⟨36, true, (127961/1000000)⟩, ⟨269, true, (21539/100000)⟩, ⟨268, true, (138159/1000000)⟩, ⟨236, true, (64677/500000)⟩, ⟨26, true, (4083/31250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 88, [77, 94, 47, 93, 78, 18, 68], ⟨678, true, (1668/15625)⟩⟩, ⟨.polynomial 26, [26, 88, 83, 7, 53, 89, 40], ⟨346, true, (21091/100000)⟩⟩, ⟨.polynomial 89, [56, 87, 82, 57, 102, 88, 66], ⟨67, true, (105411/1000000)⟩⟩, ⟨.polynomial 91, [28, 88, 85, 23, 55, 18, 69], ⟨127, true, (257887/1000000)⟩⟩, ⟨.polynomial 92, [100, 89, 96, 54, 56, 90, 76], ⟨467, true, (6499/62500)⟩⟩, ⟨.polynomial 102, [86, 6, 20, 39, 21, 87, 70], ⟨479, true, (14941/125000)⟩⟩, ⟨.polynomial 103, [25, 50, 89, 2, 23, 88, 76], ⟨157, true, (124201/1000000)⟩⟩, ⟨.polynomial 93, [26, 85, 101, 1, 103, 35, 40], ⟨279, true, (211563/1000000)⟩⟩]
def state34 : List Endpoint := [⟨279, true, (211563/1000000)⟩, ⟨157, true, (124201/1000000)⟩, ⟨479, true, (14941/125000)⟩, ⟨467, true, (6499/62500)⟩, ⟨127, true, (257887/1000000)⟩, ⟨67, true, (105411/1000000)⟩, ⟨346, true, (21091/100000)⟩, ⟨678, true, (1668/15625)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨279, true, (211563/1000000)⟩, ⟨157, true, (124201/1000000)⟩, ⟨479, true, (14941/125000)⟩, ⟨467, true, (6499/62500)⟩, ⟨127, true, (257887/1000000)⟩, ⟨67, true, (105411/1000000)⟩, ⟨346, true, (21091/100000)⟩, ⟨678, true, (1668/15625)⟩, ⟨167, true, (105061/1000000)⟩, ⟨347, true, (127909/500000)⟩, ⟨69, true, (258097/1000000)⟩, ⟨36, true, (127961/1000000)⟩, ⟨269, true, (21539/100000)⟩, ⟨268, true, (138159/1000000)⟩, ⟨236, true, (64677/500000)⟩, ⟨149, true, (128147/1000000)⟩, ⟨589, true, (97351/500000)⟩, ⟨357, true, (84413/500000)⟩, ⟨145, true, (127661/1000000)⟩, ⟨569, true, (316009/1000000)⟩, ⟨148, true, (16799/50000)⟩, ⟨389, true, (368141/1000000)⟩, ⟨139, true, (183869/500000)⟩, ⟨245, true, (184221/500000)⟩, ⟨48, true, (168423/500000)⟩, ⟨25, true, (73749/200000)⟩, ⟨134, true, (702957/1000000)⟩, ⟨58, true, (352293/500000)⟩, ⟨468, true, (75423/500000)⟩, ⟨356, true, (168343/1000000)⟩, ⟨247, false, (475997/1000000)⟩, ⟨78, false, (562343/1000000)⟩, ⟨137, false, (475553/1000000)⟩, ⟨56, false, (475031/1000000)⟩, ⟨145, false, (298459/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 27, 30, 31, 32, 35, 37, 38, 40, 43, 46, 50, 54, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 37, [11, 5, 59], ⟨37, true, (81593/250000)⟩⟩, ⟨.polynomial 104, [12, 11, 59], ⟨39, true, (239529/500000)⟩⟩, ⟨.polynomial 39, [74, 7, 54], ⟨56, true, (291411/1000000)⟩⟩, ⟨.polynomial 109, [17, 67, 62], ⟨237, true, (157677/500000)⟩⟩, ⟨.polynomial 105, [27, 47, 38], ⟨125, false, (50407/62500)⟩⟩, ⟨.polynomial 46, [73, 69, 8], ⟨247, true, (4531/15625)⟩⟩, ⟨.polynomial 106, [71, 10, 7], ⟨125, true, (29693/62500)⟩⟩, ⟨.polynomial 107, [16, 64, 9], ⟨349, true, (234173/500000)⟩⟩]
def state35 : List Endpoint := [⟨349, true, (234173/500000)⟩, ⟨125, true, (29693/62500)⟩, ⟨247, true, (4531/15625)⟩, ⟨125, false, (50407/62500)⟩, ⟨237, true, (157677/500000)⟩, ⟨56, true, (291411/1000000)⟩, ⟨39, true, (239529/500000)⟩, ⟨37, true, (81593/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 49, [68, 67, 16], ⟨137, true, (291061/1000000)⟩⟩, ⟨.polynomial 52, [63, 12, 17], ⟨146, true, (60409/200000)⟩⟩, ⟨.polynomial 96, [13, 12, 60], ⟨469, true, (9891/31250)⟩⟩, ⟨.polynomial 54, [18, 61, 60], ⟨689, true, (18297/62500)⟩⟩, ⟨.polynomial 55, [8, 44], ⟨123, true, (84379/500000)⟩⟩, ⟨.polynomial 56, [32, 46], ⟨59, true, (169269/1000000)⟩⟩, ⟨.polynomial 57, [10, 44], ⟨234, true, (168621/1000000)⟩⟩, ⟨.polynomial 59, [33], ⟨134, false, (872339/1000000)⟩⟩]
def state36 : List Endpoint := [⟨134, false, (872339/1000000)⟩, ⟨234, true, (168621/1000000)⟩, ⟨59, true, (169269/1000000)⟩, ⟨123, true, (84379/500000)⟩, ⟨689, true, (18297/62500)⟩, ⟨469, true, (9891/31250)⟩, ⟨146, true, (60409/200000)⟩, ⟨137, true, (291061/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 59, [42], ⟨145, false, (297043/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 46, 14, 28, 88, 39, 70], ⟨169, true, (184343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 35, 90, 17, 89, 40, 71], ⟨179, true, (2443/20000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [52, 71, 24, 91, 43, 75, 47], ⟨478, true, (2376/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [51, 27, 90, 25, 96, 16, 89], ⟨236, true, (32443/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [67, 9, 31, 91, 68, 7], ⟨56, false, (236391/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [68, 10, 32, 92, 49, 38], ⟨568, true, (31999/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [66, 77, 27, 17, 66], ⟨127, false, (493511/1000000)⟩⟩]
def state37 : List Endpoint := [⟨127, false, (493511/1000000)⟩, ⟨568, true, (31999/125000)⟩, ⟨56, false, (236391/500000)⟩, ⟨236, true, (32443/250000)⟩, ⟨478, true, (2376/15625)⟩, ⟨179, true, (2443/20000)⟩, ⟨169, true, (184343/1000000)⟩, ⟨145, false, (297043/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [67, 78, 28, 18, 11, 8], ⟨137, false, (94653/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [67, 14, 37, 93, 68, 40], ⟨146, false, (138627/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 28, 26, 20, 95, 88, 47], ⟨378, true, (184029/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 15, 39, 40, 50, 83, 82], ⟨456, true, (92499/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 18, 88, 34, 63, 11], ⟨456, false, (67803/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [13, 83, 20, 38, 14, 72], ⟨247, false, (118157/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [67, 31, 21, 47, 106, 55, 105], ⟨27, true, (184567/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 39, 90, 91, 92, 48], ⟨356, true, (169551/1000000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (169551/1000000)⟩, ⟨27, true, (184567/1000000)⟩, ⟨247, false, (118157/250000)⟩, ⟨456, false, (67803/250000)⟩, ⟨456, true, (92499/500000)⟩, ⟨378, true, (184029/1000000)⟩, ⟨146, false, (138627/250000)⟩, ⟨137, false, (94653/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 40, 91, 92, 94, 52, 12], ⟨468, true, (152353/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 41, 36, 87, 88, 86, 52], ⟨579, true, (65201/500000)⟩⟩, ⟨.polynomial 61, [86, 41], ⟨58, true, (353301/500000)⟩⟩, ⟨.polynomial 62, [40, 85], ⟨89, true, (705261/1000000)⟩⟩, ⟨.polynomial 63, [100, 44], ⟨124, true, (704911/1000000)⟩⟩, ⟨.polynomial 64, [96, 40], ⟨134, true, (351917/500000)⟩⟩, ⟨.polynomial 65, [7, 110, 103], ⟨25, true, (370567/1000000)⟩⟩, ⟨.polynomial 67, [112, 109, 6], ⟨48, true, (338353/1000000)⟩⟩]
def state39 : List Endpoint := [⟨48, true, (338353/1000000)⟩, ⟨25, true, (370567/1000000)⟩, ⟨134, true, (351917/500000)⟩, ⟨124, true, (704911/1000000)⟩, ⟨89, true, (705261/1000000)⟩, ⟨58, true, (353301/500000)⟩, ⟨579, true, (65201/500000)⟩, ⟨468, true, (152353/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨48, true, (338353/1000000)⟩, ⟨25, true, (370567/1000000)⟩, ⟨134, true, (351917/500000)⟩, ⟨124, true, (704911/1000000)⟩, ⟨89, true, (705261/1000000)⟩, ⟨58, true, (353301/500000)⟩, ⟨579, true, (65201/500000)⟩, ⟨468, true, (152353/1000000)⟩, ⟨356, true, (169551/1000000)⟩, ⟨247, false, (118157/250000)⟩, ⟨456, false, (67803/250000)⟩, ⟨456, true, (92499/500000)⟩, ⟨378, true, (184029/1000000)⟩, ⟨127, false, (493511/1000000)⟩, ⟨568, true, (31999/125000)⟩, ⟨56, false, (236391/500000)⟩, ⟨236, true, (32443/250000)⟩, ⟨478, true, (2376/15625)⟩, ⟨179, true, (2443/20000)⟩, ⟨169, true, (184343/1000000)⟩, ⟨145, false, (297043/1000000)⟩, ⟨689, true, (18297/62500)⟩, ⟨469, true, (9891/31250)⟩, ⟨137, true, (291061/1000000)⟩, ⟨349, true, (234173/500000)⟩, ⟨125, true, (29693/62500)⟩, ⟨247, true, (4531/15625)⟩, ⟨125, false, (50407/62500)⟩, ⟨56, true, (291411/1000000)⟩, ⟨39, true, (239529/500000)⟩, ⟨279, true, (211563/1000000)⟩, ⟨346, true, (21091/100000)⟩, ⟨69, true, (258097/1000000)⟩, ⟨269, true, (21539/100000)⟩, ⟨268, true, (138159/1000000)⟩, ⟨149, true, (128147/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 28, 29, 31, 32, 33, 34, 35, 37, 38, 40, 46, 50, 52, 53, 55, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 97, [16, 67, 8], ⟨235, true, (392323/1000000)⟩⟩, ⟨.polynomial 69, [17, 34, 60], ⟨239, true, (219081/500000)⟩⟩, ⟨.polynomial 70, [71, 69, 13], ⟨245, true, (185499/500000)⟩⟩, ⟨.polynomial 72, [70, 37, 17], ⟨258, true, (487151/1000000)⟩⟩, ⟨.polynomial 98, [70, 34, 10], ⟨259, true, (86993/200000)⟩⟩, ⟨.polynomial 75, [66, 64, 24], ⟨139, true, (370343/1000000)⟩⟩, ⟨.polynomial 76, [18, 64, 56], ⟨389, true, (370029/1000000)⟩⟩, ⟨.polynomial 77, [62, 24, 59], ⟨148, true, (21129/62500)⟩⟩]
def state40 : List Endpoint := [⟨148, true, (21129/62500)⟩, ⟨389, true, (370029/1000000)⟩, ⟨139, true, (370343/1000000)⟩, ⟨259, true, (86993/200000)⟩, ⟨258, true, (487151/1000000)⟩, ⟨245, true, (185499/500000)⟩, ⟨239, true, (219081/500000)⟩, ⟨235, true, (392323/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 79, [61, 14, 59], ⟨569, true, (158201/500000)⟩⟩, ⟨.polynomial 99, [6, 44, 12, 65, 52], ⟨145, true, (25807/200000)⟩⟩, ⟨.polynomial 80, [85, 63, 83, 18, 25], ⟨357, true, (169867/1000000)⟩⟩, ⟨.polynomial 81, [68, 2, 67, 25, 21], ⟨589, true, (49069/250000)⟩⟩, ⟨.polynomial 17, [14, 66, 6, 2, 50], ⟨149, true, (323/2500)⟩⟩, ⟨.polynomial 82, [87, 80, 41, 82, 23], ⟨26, true, (16477/125000)⟩⟩, ⟨.polynomial 108, [83, 22, 81, 45, 24], ⟨236, true, (65231/500000)⟩⟩, ⟨.polynomial 83, [84, 29, 82, 22, 25], ⟨268, true, (140023/1000000)⟩⟩]
def state41 : List Endpoint := [⟨268, true, (140023/1000000)⟩, ⟨236, true, (65231/500000)⟩, ⟨26, true, (16477/125000)⟩, ⟨149, true, (323/2500)⟩, ⟨589, true, (49069/250000)⟩, ⟨357, true, (169867/1000000)⟩, ⟨145, true, (25807/200000)⟩, ⟨569, true, (158201/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 84, [85, 7, 83, 38, 26], ⟨269, true, (217029/1000000)⟩⟩, ⟨.polynomial 86, [87, 49, 10, 3, 15, 88, 57], ⟨36, true, (32381/250000)⟩⟩, ⟨.polynomial 100, [89, 13, 39, 19, 22, 85, 60], ⟨69, true, (260411/1000000)⟩⟩, ⟨.polynomial 101, [21, 85, 74, 18, 42, 16, 46], ⟨347, true, (4067/15625)⟩⟩, ⟨.polynomial 87, [81, 86, 80, 45, 43, 87, 66], ⟨167, true, (106111/1000000)⟩⟩, ⟨.polynomial 110, [76, 16, 39, 18, 8, 87, 48], ⟨479, true, (30311/250000)⟩⟩, ⟨.polynomial 88, [72, 89, 43, 88, 73, 18, 63], ⟨678, true, (10781/100000)⟩⟩, ⟨.polynomial 26, [26, 83, 78, 8, 49, 84, 36], ⟨346, true, (53017/250000)⟩⟩]
def state42 : List Endpoint := [⟨346, true, (53017/250000)⟩, ⟨678, true, (10781/100000)⟩, ⟨479, true, (30311/250000)⟩, ⟨167, true, (106111/1000000)⟩, ⟨347, true, (4067/15625)⟩, ⟨69, true, (260411/1000000)⟩, ⟨36, true, (32381/250000)⟩, ⟨269, true, (217029/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 89, [52, 82, 77, 53, 97, 83, 61], ⟨67, true, (21329/200000)⟩⟩, ⟨.polynomial 91, [28, 83, 80, 23, 51, 19, 64], ⟨127, true, (259763/1000000)⟩⟩, ⟨.polynomial 92, [95, 84, 91, 50, 52, 85, 71], ⟨467, true, (52573/500000)⟩⟩, ⟨.polynomial 103, [24, 45, 83, 1, 22, 82, 70], ⟨157, true, (15677/125000)⟩⟩, ⟨.polynomial 93, [25, 79, 95, 6, 97, 34, 38], ⟨279, true, (213507/1000000)⟩⟩, ⟨.polynomial 37, [11, 4, 89], ⟨37, true, (329169/1000000)⟩⟩, ⟨.polynomial 104, [12, 11, 89], ⟨39, true, (96587/200000)⟩⟩, ⟨.polynomial 39, [104, 6, 84], ⟨56, true, (58529/200000)⟩⟩]
def state43 : List Endpoint := [⟨56, true, (58529/200000)⟩, ⟨39, true, (96587/200000)⟩, ⟨37, true, (329169/1000000)⟩, ⟨279, true, (213507/1000000)⟩, ⟨157, true, (15677/125000)⟩, ⟨467, true, (52573/500000)⟩, ⟨127, true, (259763/1000000)⟩, ⟨67, true, (21329/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨56, true, (58529/200000)⟩, ⟨39, true, (96587/200000)⟩, ⟨37, true, (329169/1000000)⟩, ⟨279, true, (213507/1000000)⟩, ⟨157, true, (15677/125000)⟩, ⟨467, true, (52573/500000)⟩, ⟨127, true, (259763/1000000)⟩, ⟨67, true, (21329/200000)⟩, ⟨346, true, (53017/250000)⟩, ⟨678, true, (10781/100000)⟩, ⟨479, true, (30311/250000)⟩, ⟨167, true, (106111/1000000)⟩, ⟨347, true, (4067/15625)⟩, ⟨69, true, (260411/1000000)⟩, ⟨36, true, (32381/250000)⟩, ⟨269, true, (217029/1000000)⟩, ⟨268, true, (140023/1000000)⟩, ⟨236, true, (65231/500000)⟩, ⟨149, true, (323/2500)⟩, ⟨589, true, (49069/250000)⟩, ⟨357, true, (169867/1000000)⟩, ⟨145, true, (25807/200000)⟩, ⟨569, true, (158201/500000)⟩, ⟨148, true, (21129/62500)⟩, ⟨389, true, (370029/1000000)⟩, ⟨139, true, (370343/1000000)⟩, ⟨245, true, (185499/500000)⟩, ⟨48, true, (338353/1000000)⟩, ⟨25, true, (370567/1000000)⟩, ⟨134, true, (351917/500000)⟩, ⟨58, true, (353301/500000)⟩, ⟨468, true, (152353/1000000)⟩, ⟨356, true, (169551/1000000)⟩, ⟨247, false, (118157/250000)⟩, ⟨56, false, (236391/500000)⟩, ⟨145, false, (297043/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29, 32, 33, 34, 37, 39, 40, 41, 47, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 109, [17, 65, 60], ⟨237, true, (158231/500000)⟩⟩, ⟨.polynomial 94, [18, 16, 60], ⟨239, true, (440491/1000000)⟩⟩, ⟨.polynomial 105, [28, 46, 37], ⟨125, false, (40127/50000)⟩⟩, ⟨.polynomial 46, [72, 68, 8], ⟨247, true, (145573/500000)⟩⟩, ⟨.polynomial 106, [70, 10, 8], ⟨125, true, (478179/1000000)⟩⟩, ⟨.polynomial 107, [17, 63, 15], ⟨349, true, (118633/250000)⟩⟩, ⟨.polynomial 49, [67, 66, 17], ⟨137, true, (292111/1000000)⟩⟩, ⟨.polynomial 52, [62, 12, 18], ⟨146, true, (304257/1000000)⟩⟩]
def state44 : List Endpoint := [⟨146, true, (304257/1000000)⟩, ⟨137, true, (292111/1000000)⟩, ⟨349, true, (118633/250000)⟩, ⟨125, true, (478179/1000000)⟩, ⟨247, true, (145573/500000)⟩, ⟨125, false, (40127/50000)⟩, ⟨239, true, (440491/1000000)⟩, ⟨237, true, (158231/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 96, [13, 18, 59], ⟨469, true, (31939/100000)⟩⟩, ⟨.polynomial 54, [18, 60, 59], ⟨689, true, (29381/100000)⟩⟩, ⟨.polynomial 56, [32, 44], ⟨59, true, (2659/15625)⟩⟩, ⟨.polynomial 57, [10, 44], ⟨234, true, (34051/200000)⟩⟩, ⟨.polynomial 111, [0], ⟨123, true, (34051/200000)⟩⟩, ⟨.polynomial 59, [34], ⟨134, false, (174193/200000)⟩⟩, ⟨.polynomial 59, [43], ⟨145, false, (148083/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 47, 15, 29, 87, 40, 69], ⟨169, true, (185599/1000000)⟩⟩]
def state45 : List Endpoint := [⟨169, true, (185599/1000000)⟩, ⟨145, false, (148083/500000)⟩, ⟨134, false, (174193/200000)⟩, ⟨123, true, (34051/200000)⟩, ⟨234, true, (34051/200000)⟩, ⟨59, true, (2659/15625)⟩, ⟨689, true, (29381/100000)⟩, ⟨469, true, (31939/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 36, 89, 18, 88, 41, 70], ⟨179, true, (122427/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [51, 70, 24, 90, 44, 74, 48], ⟨478, true, (76469/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [65, 8, 31, 89, 66, 7], ⟨56, false, (117907/250000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [66, 9, 32, 90, 49, 38], ⟨568, true, (128843/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 75, 26, 16, 64], ⟨127, false, (492349/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [65, 76, 27, 17, 8, 7], ⟨137, false, (235589/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [65, 13, 37, 91, 66, 40], ⟨146, false, (552757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 33, 26, 19, 93, 86, 47], ⟨378, true, (185021/1000000)⟩⟩]
def state46 : List Endpoint := [⟨378, true, (185021/1000000)⟩, ⟨146, false, (552757/1000000)⟩, ⟨137, false, (235589/500000)⟩, ⟨127, false, (492349/1000000)⟩, ⟨568, true, (128843/500000)⟩, ⟨56, false, (117907/250000)⟩, ⟨478, true, (76469/500000)⟩, ⟨179, true, (122427/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [64, 14, 39, 40, 50, 81, 80], ⟨456, true, (186187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 17, 86, 33, 61, 10], ⟨456, false, (67733/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [12, 81, 19, 38, 14, 70], ⟨247, false, (470759/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [13, 82, 20, 39, 63, 12], ⟨457, false, (200433/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [66, 32, 21, 48, 105, 56, 104], ⟨27, true, (37101/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 40, 89, 90, 91, 49], ⟨356, true, (42627/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 41, 90, 91, 93, 53, 12], ⟨468, true, (383/2500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 42, 36, 86, 87, 85, 53], ⟨579, true, (65293/500000)⟩⟩]
def state47 : List Endpoint := [⟨579, true, (65293/500000)⟩, ⟨468, true, (383/2500)⟩, ⟨356, true, (42627/250000)⟩, ⟨27, true, (37101/200000)⟩, ⟨457, false, (200433/1000000)⟩, ⟨247, false, (470759/1000000)⟩, ⟨456, false, (67733/250000)⟩, ⟨456, true, (186187/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨579, true, (65293/500000)⟩, ⟨468, true, (383/2500)⟩, ⟨356, true, (42627/250000)⟩, ⟨27, true, (37101/200000)⟩, ⟨457, false, (200433/1000000)⟩, ⟨247, false, (470759/1000000)⟩, ⟨456, false, (67733/250000)⟩, ⟨456, true, (186187/1000000)⟩, ⟨378, true, (185021/1000000)⟩, ⟨127, false, (492349/1000000)⟩, ⟨568, true, (128843/500000)⟩, ⟨56, false, (117907/250000)⟩, ⟨478, true, (76469/500000)⟩, ⟨179, true, (122427/1000000)⟩, ⟨169, true, (185599/1000000)⟩, ⟨145, false, (148083/500000)⟩, ⟨689, true, (29381/100000)⟩, ⟨469, true, (31939/100000)⟩, ⟨137, true, (292111/1000000)⟩, ⟨349, true, (118633/250000)⟩, ⟨125, true, (478179/1000000)⟩, ⟨247, true, (145573/500000)⟩, ⟨125, false, (40127/50000)⟩, ⟨239, true, (440491/1000000)⟩, ⟨56, true, (58529/200000)⟩, ⟨39, true, (96587/200000)⟩, ⟨279, true, (213507/1000000)⟩, ⟨467, true, (52573/500000)⟩, ⟨67, true, (21329/200000)⟩, ⟨346, true, (53017/250000)⟩, ⟨678, true, (10781/100000)⟩, ⟨167, true, (106111/1000000)⟩, ⟨69, true, (260411/1000000)⟩, ⟨268, true, (140023/1000000)⟩, ⟨236, true, (65231/500000)⟩, ⟨149, true, (323/2500)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 22, 23, 25, 26, 27, 28, 29, 30, 32, 33, 35, 37, 39, 40, 41, 43, 45, 48, 49, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 61, [53, 30], ⟨58, true, (35383/50000)⟩⟩, ⟨.polynomial 62, [29, 52], ⟨89, true, (141299/200000)⟩⟩, ⟨.polynomial 63, [67, 33], ⟨124, true, (705961/1000000)⟩⟩, ⟨.polynomial 64, [63, 30], ⟨134, true, (176249/250000)⟩⟩, ⟨.polynomial 65, [7, 77, 70], ⟨25, true, (74301/200000)⟩⟩, ⟨.polynomial 67, [79, 76, 6], ⟨48, true, (212/625)⟩⟩, ⟨.polynomial 97, [40, 73, 8], ⟨235, true, (39397/100000)⟩⟩, ⟨.polynomial 70, [76, 74, 14], ⟨245, true, (372187/1000000)⟩⟩]
def state48 : List Endpoint := [⟨245, true, (372187/1000000)⟩, ⟨235, true, (39397/100000)⟩, ⟨48, true, (212/625)⟩, ⟨25, true, (74301/200000)⟩, ⟨134, true, (176249/250000)⟩, ⟨124, true, (705961/1000000)⟩, ⟨89, true, (141299/200000)⟩, ⟨58, true, (35383/50000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 72, [75, 41, 18], ⟨258, true, (490709/1000000)⟩⟩, ⟨.polynomial 98, [75, 35, 9], ⟨259, true, (437093/1000000)⟩⟩, ⟨.polynomial 75, [71, 69, 24], ⟨139, true, (371599/1000000)⟩⟩, ⟨.polynomial 76, [19, 69, 61], ⟨389, true, (371021/1000000)⟩⟩, ⟨.polynomial 77, [67, 24, 64], ⟨148, true, (169469/500000)⟩⟩, ⟨.polynomial 79, [66, 13, 64], ⟨569, true, (158293/500000)⟩⟩, ⟨.polynomial 99, [6, 49, 11, 70, 57], ⟨145, true, (16221/125000)⟩⟩, ⟨.polynomial 80, [90, 68, 88, 17, 26], ⟨357, true, (170471/1000000)⟩⟩]
def state49 : List Endpoint := [⟨357, true, (170471/1000000)⟩, ⟨145, true, (16221/125000)⟩, ⟨569, true, (158293/500000)⟩, ⟨148, true, (169469/500000)⟩, ⟨389, true, (371021/1000000)⟩, ⟨139, true, (371599/1000000)⟩, ⟨259, true, (437093/1000000)⟩, ⟨258, true, (490709/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 81, [73, 2, 72, 26, 22], ⟨589, true, (49281/250000)⟩⟩, ⟨.polynomial 17, [13, 71, 6, 2, 55], ⟨149, true, (129819/1000000)⟩⟩, ⟨.polynomial 82, [92, 85, 42, 87, 24], ⟨26, true, (16547/125000)⟩⟩, ⟨.polynomial 108, [88, 21, 86, 48, 25], ⟨236, true, (65661/500000)⟩⟩, ⟨.polynomial 83, [89, 30, 87, 21, 26], ⟨268, true, (1763/12500)⟩⟩, ⟨.polynomial 84, [90, 7, 88, 38, 27], ⟨269, true, (3411/15625)⟩⟩, ⟨.polynomial 86, [92, 54, 10, 3, 45, 93, 62], ⟨36, true, (130403/1000000)⟩⟩, ⟨.polynomial 100, [94, 13, 39, 18, 21, 90, 65], ⟨69, true, (261601/1000000)⟩⟩]
def state50 : List Endpoint := [⟨69, true, (261601/1000000)⟩, ⟨36, true, (130403/1000000)⟩, ⟨269, true, (3411/15625)⟩, ⟨268, true, (1763/12500)⟩, ⟨236, true, (65661/500000)⟩, ⟨26, true, (16547/125000)⟩, ⟨149, true, (129819/1000000)⟩, ⟨589, true, (49281/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 101, [20, 90, 79, 17, 42, 16, 46], ⟨347, true, (13141/50000)⟩⟩, ⟨.polynomial 87, [86, 91, 85, 45, 43, 92, 71], ⟨167, true, (106623/1000000)⟩⟩, ⟨.polynomial 110, [81, 16, 39, 18, 8, 92, 48], ⟨479, true, (122471/1000000)⟩⟩, ⟨.polynomial 88, [77, 94, 43, 93, 78, 18, 68], ⟨678, true, (5419/50000)⟩⟩, ⟨.polynomial 26, [25, 88, 83, 8, 49, 89, 37], ⟨346, true, (213149/1000000)⟩⟩, ⟨.polynomial 89, [53, 87, 82, 54, 102, 88, 66], ⟨67, true, (26819/250000)⟩⟩, ⟨.polynomial 91, [27, 88, 85, 53, 51, 19, 69], ⟨127, true, (261113/1000000)⟩⟩, ⟨.polynomial 92, [100, 89, 96, 50, 52, 90, 76], ⟨467, true, (106053/1000000)⟩⟩]
def state51 : List Endpoint := [⟨467, true, (106053/1000000)⟩, ⟨127, true, (261113/1000000)⟩, ⟨67, true, (26819/250000)⟩, ⟨346, true, (213149/1000000)⟩, ⟨678, true, (5419/50000)⟩, ⟨479, true, (122471/1000000)⟩, ⟨167, true, (106623/1000000)⟩, ⟨347, true, (13141/50000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨467, true, (106053/1000000)⟩, ⟨127, true, (261113/1000000)⟩, ⟨67, true, (26819/250000)⟩, ⟨346, true, (213149/1000000)⟩, ⟨678, true, (5419/50000)⟩, ⟨479, true, (122471/1000000)⟩, ⟨167, true, (106623/1000000)⟩, ⟨347, true, (13141/50000)⟩, ⟨69, true, (261601/1000000)⟩, ⟨36, true, (130403/1000000)⟩, ⟨269, true, (3411/15625)⟩, ⟨268, true, (1763/12500)⟩, ⟨236, true, (65661/500000)⟩, ⟨149, true, (129819/1000000)⟩, ⟨589, true, (49281/250000)⟩, ⟨357, true, (170471/1000000)⟩, ⟨145, true, (16221/125000)⟩, ⟨569, true, (158293/500000)⟩, ⟨148, true, (169469/500000)⟩, ⟨389, true, (371021/1000000)⟩, ⟨139, true, (371599/1000000)⟩, ⟨259, true, (437093/1000000)⟩, ⟨245, true, (372187/1000000)⟩, ⟨48, true, (212/625)⟩, ⟨25, true, (74301/200000)⟩, ⟨134, true, (176249/250000)⟩, ⟨58, true, (35383/50000)⟩, ⟨579, true, (65293/500000)⟩, ⟨468, true, (383/2500)⟩, ⟨356, true, (42627/250000)⟩, ⟨457, false, (200433/1000000)⟩, ⟨247, false, (470759/1000000)⟩, ⟨456, false, (67733/250000)⟩, ⟨56, false, (117907/250000)⟩, ⟨179, true, (122427/1000000)⟩, ⟨145, false, (148083/500000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 31, 32, 33, 34, 36, 37, 38, 43, 45, 47, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 103, [22, 34, 56, 1, 21, 55, 43], ⟨157, true, (126069/1000000)⟩⟩, ⟨.polynomial 93, [23, 52, 68, 6, 70, 28, 33], ⟨279, true, (10731/50000)⟩⟩, ⟨.polynomial 37, [11, 4, 62], ⟨37, true, (330679/1000000)⟩⟩, ⟨.polynomial 104, [12, 11, 62], ⟨39, true, (121251/250000)⟩⟩, ⟨.polynomial 39, [77, 6, 57], ⟨56, true, (73319/250000)⟩⟩, ⟨.polynomial 112, [17, 72, 34], ⟨235, true, (39483/100000)⟩⟩, ⟨.polynomial 94, [18, 16, 65], ⟨239, true, (221313/500000)⟩⟩, ⟨.polynomial 105, [29, 51, 42], ⟨125, false, (400237/500000)⟩⟩]
def state52 : List Endpoint := [⟨125, false, (400237/500000)⟩, ⟨239, true, (221313/500000)⟩, ⟨235, true, (39483/100000)⟩, ⟨56, true, (73319/250000)⟩, ⟨39, true, (121251/250000)⟩, ⟨37, true, (330679/1000000)⟩, ⟨279, true, (10731/50000)⟩, ⟨157, true, (126069/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 113, [39, 74, 38], ⟨245, false, (36137/62500)⟩⟩, ⟨.polynomial 46, [78, 74, 9], ⟨247, true, (292053/1000000)⟩⟩, ⟨.polynomial 106, [76, 11, 9], ⟨125, true, (240091/500000)⟩⟩, ⟨.polynomial 107, [18, 69, 16], ⟨349, true, (478291/1000000)⟩⟩, ⟨.polynomial 49, [73, 72, 18], ⟨137, true, (292623/1000000)⟩⟩, ⟨.polynomial 52, [68, 13, 19], ⟨146, true, (76419/250000)⟩⟩, ⟨.polynomial 96, [14, 19, 65], ⟨469, true, (80381/250000)⟩⟩, ⟨.polynomial 54, [19, 66, 65], ⟨689, true, (14719/50000)⟩⟩]
def state53 : List Endpoint := [⟨689, true, (14719/50000)⟩, ⟨469, true, (80381/250000)⟩, ⟨146, true, (76419/250000)⟩, ⟨137, true, (292623/1000000)⟩, ⟨349, true, (478291/1000000)⟩, ⟨125, true, (240091/500000)⟩, ⟨247, true, (292053/1000000)⟩, ⟨245, false, (36137/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 56, [33, 49], ⟨59, true, (21329/125000)⟩⟩, ⟨.polynomial 114, [11, 8], ⟨234, true, (6867/40000)⟩⟩, ⟨.polynomial 111, [0], ⟨123, true, (6867/40000)⟩⟩, ⟨.polynomial 59, [35], ⟨134, false, (108779/125000)⟩⟩, ⟨.polynomial 59, [45], ⟨145, false, (73751/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [70, 50, 16, 30, 93, 41, 75], ⟨169, true, (186219/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 37, 95, 19, 94, 42, 76], ⟨179, true, (383/3125)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [56, 76, 25, 96, 46, 80, 51], ⟨478, true, (76709/500000)⟩⟩]
def state54 : List Endpoint := [⟨478, true, (76709/500000)⟩, ⟨179, true, (383/3125)⟩, ⟨169, true, (186219/1000000)⟩, ⟨145, false, (73751/250000)⟩, ⟨134, false, (108779/125000)⟩, ⟨123, true, (6867/40000)⟩, ⟨234, true, (6867/40000)⟩, ⟨59, true, (21329/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [71, 8, 32, 95, 72, 7], ⟨56, false, (47101/100000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [72, 9, 33, 96, 51, 39], ⟨568, true, (258591/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [70, 81, 27, 16, 70], ⟨127, false, (245721/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [71, 82, 28, 17, 8, 7], ⟨137, false, (93943/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [71, 13, 38, 97, 72, 41], ⟨146, false, (68927/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [72, 34, 27, 19, 99, 92, 48], ⟨378, true, (92819/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [70, 14, 40, 41, 52, 87, 86], ⟨456, true, (186767/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 17, 92, 34, 67, 10], ⟨456, false, (135303/500000)⟩⟩]
def state55 : List Endpoint := [⟨456, false, (135303/500000)⟩, ⟨456, true, (186767/1000000)⟩, ⟨378, true, (92819/500000)⟩, ⟨146, false, (68927/125000)⟩, ⟨137, false, (93943/200000)⟩, ⟨127, false, (245721/500000)⟩, ⟨568, true, (258591/1000000)⟩, ⟨56, false, (47101/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [12, 87, 19, 39, 14, 76], ⟨247, false, (1879/4000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [13, 88, 20, 40, 69, 12], ⟨457, false, (24973/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [72, 33, 21, 49, 111, 58, 110], ⟨27, true, (9299/50000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 41, 95, 96, 97, 50], ⟨356, true, (85579/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 42, 96, 97, 99, 54, 12], ⟨468, true, (19207/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 43, 37, 92, 93, 91, 54], ⟨579, true, (130709/1000000)⟩⟩, ⟨.polynomial 61, [91, 42], ⟨58, true, (70823/100000)⟩⟩, ⟨.polynomial 62, [41, 90], ⟨89, true, (353563/500000)⟩⟩]
def state56 : List Endpoint := [⟨89, true, (353563/500000)⟩, ⟨58, true, (70823/100000)⟩, ⟨579, true, (130709/1000000)⟩, ⟨468, true, (19207/125000)⟩, ⟨356, true, (85579/500000)⟩, ⟨27, true, (9299/50000)⟩, ⟨457, false, (24973/125000)⟩, ⟨247, false, (1879/4000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨89, true, (353563/500000)⟩, ⟨58, true, (70823/100000)⟩, ⟨579, true, (130709/1000000)⟩, ⟨468, true, (19207/125000)⟩, ⟨356, true, (85579/500000)⟩, ⟨27, true, (9299/50000)⟩, ⟨457, false, (24973/125000)⟩, ⟨247, false, (1879/4000)⟩, ⟨456, false, (135303/500000)⟩, ⟨456, true, (186767/1000000)⟩, ⟨378, true, (92819/500000)⟩, ⟨127, false, (245721/500000)⟩, ⟨568, true, (258591/1000000)⟩, ⟨56, false, (47101/100000)⟩, ⟨478, true, (76709/500000)⟩, ⟨179, true, (383/3125)⟩, ⟨169, true, (186219/1000000)⟩, ⟨145, false, (73751/250000)⟩, ⟨689, true, (14719/50000)⟩, ⟨469, true, (80381/250000)⟩, ⟨137, true, (292623/1000000)⟩, ⟨349, true, (478291/1000000)⟩, ⟨125, true, (240091/500000)⟩, ⟨247, true, (292053/1000000)⟩, ⟨125, false, (400237/500000)⟩, ⟨239, true, (221313/500000)⟩, ⟨56, true, (73319/250000)⟩, ⟨39, true, (121251/250000)⟩, ⟨279, true, (10731/50000)⟩, ⟨467, true, (106053/1000000)⟩, ⟨346, true, (213149/1000000)⟩, ⟨167, true, (106623/1000000)⟩, ⟨69, true, (261601/1000000)⟩, ⟨268, true, (1763/12500)⟩, ⟨236, true, (65661/500000)⟩, ⟨149, true, (129819/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 24, 25, 27, 28, 29, 30, 32, 33, 35, 36, 38, 40, 43, 46, 48, 51, 52, 53, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 63, [65, 31], ⟨124, true, (706473/1000000)⟩⟩, ⟨.polynomial 64, [61, 30], ⟨134, true, (705903/1000000)⟩⟩, ⟨.polynomial 65, [7, 75, 68], ⟨25, true, (18599/50000)⟩⟩, ⟨.polynomial 67, [77, 74, 6], ⟨48, true, (42457/125000)⟩⟩, ⟨.polynomial 97, [38, 71, 8], ⟨235, true, (9887/25000)⟩⟩, ⟨.polynomial 70, [74, 72, 14], ⟨245, true, (372767/1000000)⟩⟩, ⟨.polynomial 72, [73, 39, 18], ⟨258, true, (492631/1000000)⟩⟩, ⟨.polynomial 98, [73, 35, 9], ⟨259, true, (438329/1000000)⟩⟩]
def state57 : List Endpoint := [⟨259, true, (438329/1000000)⟩, ⟨258, true, (492631/1000000)⟩, ⟨245, true, (372767/1000000)⟩, ⟨235, true, (9887/25000)⟩, ⟨48, true, (42457/125000)⟩, ⟨25, true, (18599/50000)⟩, ⟨134, true, (705903/1000000)⟩, ⟨124, true, (706473/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 75, [69, 67, 24], ⟨139, true, (372219/1000000)⟩⟩, ⟨.polynomial 76, [19, 67, 59], ⟨389, true, (185819/500000)⟩⟩, ⟨.polynomial 77, [65, 24, 62], ⟨148, true, (169709/500000)⟩⟩, ⟨.polynomial 79, [64, 13, 62], ⟨569, true, (316709/1000000)⟩⟩, ⟨.polynomial 99, [6, 47, 11, 68, 55], ⟨145, true, (130171/1000000)⟩⟩, ⟨.polynomial 80, [88, 66, 86, 17, 26], ⟨357, true, (170823/1000000)⟩⟩, ⟨.polynomial 81, [71, 2, 70, 26, 22], ⟨589, true, (39543/200000)⟩⟩, ⟨.polynomial 17, [13, 69, 6, 2, 53], ⟨149, true, (65089/500000)⟩⟩]
def state58 : List Endpoint := [⟨149, true, (65089/500000)⟩, ⟨589, true, (39543/200000)⟩, ⟨357, true, (170823/1000000)⟩, ⟨145, true, (130171/1000000)⟩, ⟨569, true, (316709/1000000)⟩, ⟨148, true, (169709/500000)⟩, ⟨389, true, (185819/500000)⟩, ⟨139, true, (372219/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 82, [90, 83, 42, 85, 24], ⟨26, true, (8297/62500)⟩⟩, ⟨.polynomial 108, [86, 21, 84, 47, 25], ⟨236, true, (5283/40000)⟩⟩, ⟨.polynomial 83, [87, 30, 85, 21, 26], ⟨268, true, (70839/500000)⟩⟩, ⟨.polynomial 84, [88, 7, 86, 38, 27], ⟨269, true, (219343/1000000)⟩⟩, ⟨.polynomial 86, [90, 52, 10, 3, 45, 91, 60], ⟨36, true, (131009/1000000)⟩⟩, ⟨.polynomial 100, [92, 13, 39, 18, 21, 88, 63], ⟨69, true, (262239/1000000)⟩⟩, ⟨.polynomial 101, [20, 88, 77, 17, 42, 16, 46], ⟨347, true, (264229/1000000)⟩⟩, ⟨.polynomial 87, [84, 89, 83, 45, 43, 90, 69], ⟨167, true, (106933/1000000)⟩⟩]
def state59 : List Endpoint := [⟨167, true, (106933/1000000)⟩, ⟨347, true, (264229/1000000)⟩, ⟨69, true, (262239/1000000)⟩, ⟨36, true, (131009/1000000)⟩, ⟨269, true, (219343/1000000)⟩, ⟨268, true, (70839/500000)⟩, ⟨236, true, (5283/40000)⟩, ⟨26, true, (8297/62500)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 110, [79, 16, 39, 18, 8, 90, 48], ⟨479, true, (123123/1000000)⟩⟩, ⟨.polynomial 88, [75, 92, 43, 91, 76, 18, 66], ⟨678, true, (6793/62500)⟩⟩, ⟨.polynomial 26, [25, 86, 81, 8, 49, 87, 37], ⟨346, true, (213953/1000000)⟩⟩, ⟨.polynomial 89, [53, 85, 80, 54, 100, 86, 64], ⟨67, true, (107609/1000000)⟩⟩, ⟨.polynomial 91, [27, 86, 83, 53, 51, 19, 67], ⟨127, true, (131021/500000)⟩⟩, ⟨.polynomial 92, [98, 87, 94, 50, 52, 88, 74], ⟨467, true, (106629/1000000)⟩⟩, ⟨.polynomial 103, [24, 45, 86, 1, 22, 85, 73], ⟨157, true, (31609/250000)⟩⟩, ⟨.polynomial 93, [25, 82, 98, 6, 100, 33, 39], ⟨279, true, (43069/200000)⟩⟩]
def state60 : List Endpoint := [⟨279, true, (43069/200000)⟩, ⟨157, true, (31609/250000)⟩, ⟨467, true, (106629/1000000)⟩, ⟨127, true, (131021/500000)⟩, ⟨67, true, (107609/1000000)⟩, ⟨346, true, (213953/1000000)⟩, ⟨678, true, (6793/62500)⟩, ⟨479, true, (123123/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨279, true, (43069/200000)⟩, ⟨157, true, (31609/250000)⟩, ⟨467, true, (106629/1000000)⟩, ⟨127, true, (131021/500000)⟩, ⟨67, true, (107609/1000000)⟩, ⟨346, true, (213953/1000000)⟩, ⟨678, true, (6793/62500)⟩, ⟨479, true, (123123/1000000)⟩, ⟨167, true, (106933/1000000)⟩, ⟨347, true, (264229/1000000)⟩, ⟨69, true, (262239/1000000)⟩, ⟨36, true, (131009/1000000)⟩, ⟨269, true, (219343/1000000)⟩, ⟨268, true, (70839/500000)⟩, ⟨236, true, (5283/40000)⟩, ⟨149, true, (65089/500000)⟩, ⟨589, true, (39543/200000)⟩, ⟨357, true, (170823/1000000)⟩, ⟨145, true, (130171/1000000)⟩, ⟨569, true, (316709/1000000)⟩, ⟨148, true, (169709/500000)⟩, ⟨389, true, (185819/500000)⟩, ⟨139, true, (372219/1000000)⟩, ⟨245, true, (372767/1000000)⟩, ⟨48, true, (42457/125000)⟩, ⟨25, true, (18599/50000)⟩, ⟨134, true, (705903/1000000)⟩, ⟨58, true, (70823/100000)⟩, ⟨468, true, (19207/125000)⟩, ⟨356, true, (85579/500000)⟩, ⟨457, false, (24973/125000)⟩, ⟨247, false, (1879/4000)⟩, ⟨56, false, (47101/100000)⟩, ⟨145, false, (73751/250000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28, 29, 30, 33, 35, 36, 38, 39, 45, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 37, [11, 4, 58], ⟨37, true, (165809/500000)⟩⟩, ⟨.polynomial 104, [12, 11, 58], ⟨39, true, (60781/125000)⟩⟩, ⟨.polynomial 39, [73, 6, 53], ⟨56, true, (293609/1000000)⟩⟩, ⟨.polynomial 112, [17, 68, 32], ⟨235, true, (396233/1000000)⟩⟩, ⟨.polynomial 94, [18, 16, 61], ⟨239, true, (222209/500000)⟩⟩, ⟨.polynomial 105, [28, 47, 38], ⟨125, false, (199683/250000)⟩⟩, ⟨.polynomial 113, [37, 70, 36], ⟨245, false, (288267/500000)⟩⟩, ⟨.polynomial 46, [74, 70, 9], ⟨247, true, (292629/1000000)⟩⟩]
def state61 : List Endpoint := [⟨247, true, (292629/1000000)⟩, ⟨245, false, (288267/500000)⟩, ⟨125, false, (199683/250000)⟩, ⟨239, true, (222209/500000)⟩, ⟨235, true, (396233/1000000)⟩, ⟨56, true, (293609/1000000)⟩, ⟨39, true, (60781/125000)⟩, ⟨37, true, (165809/500000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 106, [72, 11, 9], ⟨125, true, (240739/500000)⟩⟩, ⟨.polynomial 107, [18, 65, 16], ⟨349, true, (15011/31250)⟩⟩, ⟨.polynomial 49, [69, 68, 18], ⟨137, true, (292933/1000000)⟩⟩, ⟨.polynomial 52, [64, 13, 19], ⟨146, true, (153281/500000)⟩⟩, ⟨.polynomial 96, [14, 19, 61], ⟨469, true, (5043/15625)⟩⟩, ⟨.polynomial 54, [19, 62, 61], ⟨689, true, (9209/31250)⟩⟩, ⟨.polynomial 56, [33, 46], ⟨59, true, (170889/1000000)⟩⟩, ⟨.polynomial 114, [11, 8], ⟨234, true, (172927/1000000)⟩⟩]
def state62 : List Endpoint := [⟨234, true, (172927/1000000)⟩, ⟨59, true, (170889/1000000)⟩, ⟨689, true, (9209/31250)⟩, ⟨469, true, (5043/15625)⟩, ⟨146, true, (153281/500000)⟩, ⟨137, true, (292933/1000000)⟩, ⟨349, true, (15011/31250)⟩, ⟨125, true, (240739/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 111, [0], ⟨123, true, (172927/1000000)⟩⟩, ⟨.polynomial 59, [35], ⟨134, false, (869829/1000000)⟩⟩, ⟨.polynomial 59, [44], ⟨145, false, (294097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [66, 48, 16, 30, 89, 41, 71], ⟨169, true, (186533/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 37, 91, 19, 90, 42, 72], ⟨179, true, (61313/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [53, 72, 25, 92, 45, 76, 49], ⟨478, true, (76839/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [67, 8, 32, 91, 68, 7], ⟨56, false, (235337/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [68, 9, 33, 92, 50, 39], ⟨568, true, (129547/500000)⟩⟩]
def state63 : List Endpoint := [⟨568, true, (129547/500000)⟩, ⟨56, false, (235337/500000)⟩, ⟨478, true, (76839/500000)⟩, ⟨179, true, (61313/500000)⟩, ⟨169, true, (186533/1000000)⟩, ⟨145, false, (294097/1000000)⟩, ⟨134, false, (869829/1000000)⟩, ⟨123, true, (172927/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [66, 77, 27, 16, 66], ⟨127, false, (245433/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [67, 78, 28, 17, 8, 7], ⟨137, false, (93757/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [67, 13, 38, 93, 68, 41], ⟨146, false, (550339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [68, 34, 27, 19, 95, 88, 48], ⟨378, true, (93013/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [66, 14, 40, 41, 51, 83, 82], ⟨456, true, (187061/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 17, 88, 34, 63, 10], ⟨456, false, (67589/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [12, 83, 19, 39, 14, 72], ⟨247, false, (93823/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [13, 84, 20, 40, 65, 12], ⟨457, false, (199333/1000000)⟩⟩]
def state64 : List Endpoint := [⟨457, false, (199333/1000000)⟩, ⟨247, false, (93823/200000)⟩, ⟨456, false, (67589/250000)⟩, ⟨456, true, (187061/1000000)⟩, ⟨378, true, (93013/500000)⟩, ⟨146, false, (550339/1000000)⟩, ⟨137, false, (93757/200000)⟩, ⟨127, false, (245433/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [68, 33, 21, 49, 107, 57, 106], ⟨27, true, (186237/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 41, 91, 92, 93, 50], ⟨356, true, (10723/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 42, 92, 93, 95, 54, 12], ⟨468, true, (153923/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 43, 37, 88, 89, 87, 54], ⟨579, true, (130803/1000000)⟩⟩, ⟨.polynomial 61, [87, 42], ⟨58, true, (354269/500000)⟩⟩, ⟨.polynomial 62, [41, 86], ⟨89, true, (707459/1000000)⟩⟩, ⟨.polynomial 63, [101, 46], ⟨124, true, (706783/1000000)⟩⟩, ⟨.polynomial 64, [97, 41], ⟨134, true, (706479/1000000)⟩⟩]
def state65 : List Endpoint := [⟨134, true, (706479/1000000)⟩, ⟨124, true, (706783/1000000)⟩, ⟨89, true, (707459/1000000)⟩, ⟨58, true, (354269/500000)⟩, ⟨579, true, (130803/1000000)⟩, ⟨468, true, (153923/1000000)⟩, ⟨356, true, (10723/62500)⟩, ⟨27, true, (186237/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨134, true, (706479/1000000)⟩, ⟨124, true, (706783/1000000)⟩, ⟨89, true, (707459/1000000)⟩, ⟨58, true, (354269/500000)⟩, ⟨579, true, (130803/1000000)⟩, ⟨468, true, (153923/1000000)⟩, ⟨356, true, (10723/62500)⟩, ⟨27, true, (186237/1000000)⟩, ⟨457, false, (199333/1000000)⟩, ⟨247, false, (93823/200000)⟩, ⟨456, false, (67589/250000)⟩, ⟨456, true, (187061/1000000)⟩, ⟨378, true, (93013/500000)⟩, ⟨127, false, (245433/500000)⟩, ⟨568, true, (129547/500000)⟩, ⟨56, false, (235337/500000)⟩, ⟨478, true, (76839/500000)⟩, ⟨179, true, (61313/500000)⟩, ⟨169, true, (186533/1000000)⟩, ⟨145, false, (294097/1000000)⟩, ⟨689, true, (9209/31250)⟩, ⟨469, true, (5043/15625)⟩, ⟨137, true, (292933/1000000)⟩, ⟨349, true, (15011/31250)⟩, ⟨125, true, (240739/500000)⟩, ⟨247, true, (292629/1000000)⟩, ⟨125, false, (199683/250000)⟩, ⟨239, true, (222209/500000)⟩, ⟨56, true, (293609/1000000)⟩, ⟨39, true, (60781/125000)⟩, ⟨279, true, (43069/200000)⟩, ⟨346, true, (213953/1000000)⟩, ⟨69, true, (262239/1000000)⟩, ⟨268, true, (70839/500000)⟩, ⟨236, true, (5283/40000)⟩, ⟨149, true, (65089/500000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 26, 27, 29, 30, 31, 32, 34, 35, 37, 38, 40, 45, 50, 53, 54, 55, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 65, [7, 73, 66], ⟨25, true, (372237/1000000)⟩⟩, ⟨.polynomial 67, [75, 72, 6], ⟨48, true, (339923/1000000)⟩⟩, ⟨.polynomial 97, [36, 69, 8], ⟨235, true, (396643/1000000)⟩⟩, ⟨.polynomial 70, [72, 70, 14], ⟨245, true, (373061/1000000)⟩⟩, ⟨.polynomial 72, [71, 37, 18], ⟨258, true, (123443/250000)⟩⟩, ⟨.polynomial 98, [71, 35, 9], ⟨259, true, (109787/250000)⟩⟩, ⟨.polynomial 75, [67, 65, 24], ⟨139, true, (372533/1000000)⟩⟩, ⟨.polynomial 76, [19, 65, 57], ⟨389, true, (186013/500000)⟩⟩]
def state66 : List Endpoint := [⟨389, true, (186013/500000)⟩, ⟨139, true, (372533/1000000)⟩, ⟨259, true, (109787/250000)⟩, ⟨258, true, (123443/250000)⟩, ⟨245, true, (373061/1000000)⟩, ⟨235, true, (396643/1000000)⟩, ⟨48, true, (339923/1000000)⟩, ⟨25, true, (372237/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 77, [63, 24, 60], ⟨148, true, (169839/500000)⟩⟩, ⟨.polynomial 79, [62, 13, 60], ⟨569, true, (316803/1000000)⟩⟩, ⟨.polynomial 99, [6, 45, 11, 66, 53], ⟨145, true, (163/1250)⟩⟩, ⟨.polynomial 80, [86, 64, 84, 17, 26], ⟨357, true, (85513/500000)⟩⟩, ⟨.polynomial 81, [69, 2, 68, 26, 22], ⟨589, true, (198103/1000000)⟩⟩, ⟨.polynomial 17, [13, 67, 6, 2, 51], ⟨149, true, (8149/62500)⟩⟩, ⟨.polynomial 82, [88, 81, 42, 83, 24], ⟨26, true, (132989/1000000)⟩⟩, ⟨.polynomial 108, [84, 21, 82, 46, 25], ⟨236, true, (26523/200000)⟩⟩]
def state67 : List Endpoint := [⟨236, true, (26523/200000)⟩, ⟨26, true, (132989/1000000)⟩, ⟨149, true, (8149/62500)⟩, ⟨589, true, (198103/1000000)⟩, ⟨357, true, (85513/500000)⟩, ⟨145, true, (163/1250)⟩, ⟨569, true, (316803/1000000)⟩, ⟨148, true, (169839/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 83, [85, 30, 83, 21, 26], ⟨268, true, (71037/500000)⟩⟩, ⟨.polynomial 84, [86, 7, 84, 38, 27], ⟨269, true, (220001/1000000)⟩⟩, ⟨.polynomial 86, [88, 50, 10, 3, 45, 89, 58], ⟨36, true, (65713/500000)⟩⟩, ⟨.polynomial 100, [90, 13, 39, 18, 21, 86, 61], ⟨69, true, (1313/5000)⟩⟩, ⟨.polynomial 101, [20, 86, 75, 17, 42, 16, 46], ⟨347, true, (13263/50000)⟩⟩, ⟨.polynomial 87, [82, 87, 81, 45, 43, 88, 67], ⟨167, true, (26783/250000)⟩⟩, ⟨.polynomial 110, [77, 16, 39, 18, 8, 88, 48], ⟨479, true, (123587/1000000)⟩⟩, ⟨.polynomial 88, [73, 90, 43, 89, 74, 18, 64], ⟨678, true, (108867/1000000)⟩⟩]
def state68 : List Endpoint := [⟨678, true, (108867/1000000)⟩, ⟨479, true, (123587/1000000)⟩, ⟨167, true, (26783/250000)⟩, ⟨347, true, (13263/50000)⟩, ⟨69, true, (1313/5000)⟩, ⟨36, true, (65713/500000)⟩, ⟨269, true, (220001/1000000)⟩, ⟨268, true, (71037/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 26, [25, 84, 79, 8, 49, 85, 37], ⟨346, true, (8579/40000)⟩⟩, ⟨.polynomial 89, [53, 83, 78, 54, 98, 84, 62], ⟨67, true, (26951/250000)⟩⟩, ⟨.polynomial 91, [27, 84, 81, 53, 51, 19, 65], ⟨127, true, (262651/1000000)⟩⟩, ⟨.polynomial 92, [96, 85, 92, 50, 52, 86, 72], ⟨467, true, (21391/200000)⟩⟩, ⟨.polynomial 103, [24, 45, 84, 1, 22, 83, 71], ⟨157, true, (126657/1000000)⟩⟩, ⟨.polynomial 93, [25, 80, 96, 6, 98, 33, 39], ⟨279, true, (215837/1000000)⟩⟩, ⟨.polynomial 37, [11, 4, 90], ⟨37, true, (33223/100000)⟩⟩, ⟨.polynomial 104, [12, 11, 90], ⟨39, true, (243513/500000)⟩⟩]
def state69 : List Endpoint := [⟨39, true, (243513/500000)⟩, ⟨37, true, (33223/100000)⟩, ⟨279, true, (215837/1000000)⟩, ⟨157, true, (126657/1000000)⟩, ⟨467, true, (21391/200000)⟩, ⟨127, true, (262651/1000000)⟩, ⟨67, true, (26951/250000)⟩, ⟨346, true, (8579/40000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨39, true, (243513/500000)⟩, ⟨37, true, (33223/100000)⟩, ⟨279, true, (215837/1000000)⟩, ⟨157, true, (126657/1000000)⟩, ⟨467, true, (21391/200000)⟩, ⟨127, true, (262651/1000000)⟩, ⟨67, true, (26951/250000)⟩, ⟨346, true, (8579/40000)⟩, ⟨678, true, (108867/1000000)⟩, ⟨479, true, (123587/1000000)⟩, ⟨167, true, (26783/250000)⟩, ⟨347, true, (13263/50000)⟩, ⟨69, true, (1313/5000)⟩, ⟨36, true, (65713/500000)⟩, ⟨269, true, (220001/1000000)⟩, ⟨268, true, (71037/500000)⟩, ⟨236, true, (26523/200000)⟩, ⟨149, true, (8149/62500)⟩, ⟨589, true, (198103/1000000)⟩, ⟨357, true, (85513/500000)⟩, ⟨145, true, (163/1250)⟩, ⟨569, true, (316803/1000000)⟩, ⟨148, true, (169839/500000)⟩, ⟨389, true, (186013/500000)⟩, ⟨139, true, (372533/1000000)⟩, ⟨245, true, (373061/1000000)⟩, ⟨48, true, (339923/1000000)⟩, ⟨134, true, (706479/1000000)⟩, ⟨58, true, (354269/500000)⟩, ⟨468, true, (153923/1000000)⟩, ⟨356, true, (10723/62500)⟩, ⟨457, false, (199333/1000000)⟩, ⟨247, false, (93823/200000)⟩, ⟨56, false, (235337/500000)⟩, ⟨145, false, (294097/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 28, 30, 32, 35, 37, 38, 40, 41, 47, 51, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 39, [70, 6, 50], ⟨56, true, (73451/250000)⟩⟩, ⟨.polynomial 112, [17, 65, 31], ⟨235, true, (397183/1000000)⟩⟩, ⟨.polynomial 94, [18, 16, 58], ⟨239, true, (27851/62500)⟩⟩, ⟨.polynomial 105, [28, 45, 37], ⟨125, false, (797531/1000000)⟩⟩, ⟨.polynomial 113, [36, 67, 35], ⟨245, false, (71931/125000)⟩⟩, ⟨.polynomial 46, [71, 67, 9], ⟨247, true, (58591/200000)⟩⟩, ⟨.polynomial 106, [69, 11, 9], ⟨125, true, (120577/250000)⟩⟩, ⟨.polynomial 107, [18, 62, 16], ⟨349, true, (481847/1000000)⟩⟩]
def state70 : List Endpoint := [⟨349, true, (481847/1000000)⟩, ⟨125, true, (120577/250000)⟩, ⟨247, true, (58591/200000)⟩, ⟨245, false, (71931/125000)⟩, ⟨125, false, (797531/1000000)⟩, ⟨239, true, (27851/62500)⟩, ⟨235, true, (397183/1000000)⟩, ⟨56, true, (73451/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 49, [66, 65, 18], ⟨137, true, (73283/250000)⟩⟩, ⟨.polynomial 52, [61, 13, 19], ⟨146, true, (307087/1000000)⟩⟩, ⟨.polynomial 96, [14, 19, 59], ⟨469, true, (161771/500000)⟩⟩, ⟨.polynomial 54, [19, 60, 59], ⟨689, true, (294867/1000000)⟩⟩, ⟨.polynomial 56, [33, 45], ⟨59, true, (42761/250000)⟩⟩, ⟨.polynomial 114, [11, 8], ⟨234, true, (173763/1000000)⟩⟩, ⟨.polynomial 111, [0], ⟨123, true, (173763/1000000)⟩⟩, ⟨.polynomial 59, [35], ⟨134, false, (1087/1250)⟩⟩]
def state71 : List Endpoint := [⟨134, false, (1087/1250)⟩, ⟨123, true, (173763/1000000)⟩, ⟨234, true, (173763/1000000)⟩, ⟨59, true, (42761/250000)⟩, ⟨689, true, (294867/1000000)⟩, ⟨469, true, (161771/500000)⟩, ⟨146, true, (307087/1000000)⟩, ⟨137, true, (73283/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 59, [43], ⟨145, false, (293521/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 47, 16, 30, 86, 41, 68], ⟨169, true, (1867/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 37, 88, 19, 87, 42, 69], ⟨179, true, (122659/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [52, 69, 25, 89, 45, 73, 48], ⟨478, true, (76913/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [65, 8, 32, 88, 66, 7], ⟨56, false, (470479/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [66, 9, 33, 89, 49, 39], ⟨568, true, (259383/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [64, 74, 27, 16, 64], ⟨127, false, (24527/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [65, 75, 28, 17, 8, 7], ⟨137, false, (117061/250000)⟩⟩]
def state72 : List Endpoint := [⟨137, false, (117061/250000)⟩, ⟨127, false, (24527/50000)⟩, ⟨568, true, (259383/1000000)⟩, ⟨56, false, (470479/1000000)⟩, ⟨478, true, (76913/500000)⟩, ⟨179, true, (122659/1000000)⟩, ⟨169, true, (1867/10000)⟩, ⟨145, false, (293521/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [65, 13, 38, 90, 66, 41], ⟨146, false, (549659/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [66, 34, 27, 19, 92, 85, 48], ⟨378, true, (9313/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [65, 14, 40, 41, 51, 80, 79], ⟨456, true, (187217/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 17, 85, 34, 62, 10], ⟨456, false, (270197/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [12, 80, 19, 39, 14, 70], ⟨247, false, (234359/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [13, 81, 20, 40, 64, 12], ⟨457, false, (39809/200000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 40, 87, 88, 89, 49], ⟨356, true, (85903/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 41, 88, 89, 91, 53, 11], ⟨468, true, (77037/500000)⟩⟩]
def state73 : List Endpoint := [⟨468, true, (77037/500000)⟩, ⟨356, true, (85903/500000)⟩, ⟨457, false, (39809/200000)⟩, ⟨247, false, (234359/500000)⟩, ⟨456, false, (270197/1000000)⟩, ⟨456, true, (187217/1000000)⟩, ⟨378, true, (9313/50000)⟩, ⟨146, false, (549659/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨468, true, (77037/500000)⟩, ⟨356, true, (85903/500000)⟩, ⟨457, false, (39809/200000)⟩, ⟨247, false, (234359/500000)⟩, ⟨456, false, (270197/1000000)⟩, ⟨456, true, (187217/1000000)⟩, ⟨378, true, (9313/50000)⟩, ⟨146, false, (549659/1000000)⟩, ⟨127, false, (24527/50000)⟩, ⟨568, true, (259383/1000000)⟩, ⟨56, false, (470479/1000000)⟩, ⟨179, true, (122659/1000000)⟩, ⟨169, true, (1867/10000)⟩, ⟨145, false, (293521/1000000)⟩, ⟨689, true, (294867/1000000)⟩, ⟨469, true, (161771/500000)⟩, ⟨137, true, (73283/250000)⟩, ⟨349, true, (481847/1000000)⟩, ⟨125, true, (120577/250000)⟩, ⟨247, true, (58591/200000)⟩, ⟨125, false, (797531/1000000)⟩, ⟨239, true, (27851/62500)⟩, ⟨56, true, (73451/250000)⟩, ⟨39, true, (243513/500000)⟩, ⟨279, true, (215837/1000000)⟩, ⟨467, true, (21391/200000)⟩, ⟨346, true, (8579/40000)⟩, ⟨167, true, (26783/250000)⟩, ⟨69, true, (1313/5000)⟩, ⟨268, true, (71037/500000)⟩, ⟨149, true, (8149/62500)⟩, ⟨569, true, (316803/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 20, 21, 23, 24, 25, 26, 28, 29, 31, 32, 34, 36, 39, 42, 44, 47, 49, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 27, 25, 47, 48, 46, 31], ⟨579, true, (65433/500000)⟩⟩, ⟨.polynomial 63, [57, 28], ⟨124, true, (353491/500000)⟩⟩, ⟨.polynomial 64, [54, 27], ⟨134, true, (141361/200000)⟩⟩, ⟨.polynomial 70, [63, 61, 8], ⟨245, true, (373217/1000000)⟩⟩, ⟨.polynomial 72, [62, 33, 13], ⟨258, true, (494457/1000000)⟩⟩, ⟨.polynomial 98, [62, 29, 4], ⟨259, true, (439703/1000000)⟩⟩, ⟨.polynomial 75, [59, 57, 18], ⟨139, true, (3727/10000)⟩⟩, ⟨.polynomial 76, [13, 57, 50], ⟨389, true, (18613/50000)⟩⟩]
def state74 : List Endpoint := [⟨389, true, (18613/50000)⟩, ⟨139, true, (3727/10000)⟩, ⟨259, true, (439703/1000000)⟩, ⟨258, true, (494457/1000000)⟩, ⟨245, true, (373217/1000000)⟩, ⟨134, true, (141361/200000)⟩, ⟨124, true, (353491/500000)⟩, ⟨579, true, (65433/500000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 79, [53, 7, 52], ⟨569, true, (158433/500000)⟩⟩, ⟨.polynomial 99, [5, 39, 7, 57, 47], ⟨145, true, (32633/250000)⟩⟩, ⟨.polynomial 80, [76, 55, 74, 11, 20], ⟨357, true, (21393/125000)⟩⟩, ⟨.polynomial 17, [8, 57, 4, 1, 45], ⟨149, true, (130499/1000000)⟩⟩, ⟨.polynomial 82, [77, 70, 34, 72, 16], ⟨26, true, (26627/200000)⟩⟩, ⟨.polynomial 108, [73, 14, 71, 39, 17], ⟨236, true, (26591/200000)⟩⟩, ⟨.polynomial 83, [74, 23, 72, 14, 18], ⟨268, true, (142309/1000000)⟩⟩, ⟨.polynomial 84, [75, 6, 73, 30, 19], ⟨269, true, (27553/125000)⟩⟩]
def state75 : List Endpoint := [⟨269, true, (27553/125000)⟩, ⟨268, true, (142309/1000000)⟩, ⟨236, true, (26591/200000)⟩, ⟨26, true, (26627/200000)⟩, ⟨149, true, (130499/1000000)⟩, ⟨357, true, (21393/125000)⟩, ⟨145, true, (32633/250000)⟩, ⟨569, true, (158433/500000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 86, [77, 44, 8, 3, 37, 78, 52], ⟨36, true, (131689/1000000)⟩⟩, ⟨.polynomial 87, [70, 74, 69, 35, 33, 75, 58], ⟨167, true, (107259/1000000)⟩⟩, ⟨.polynomial 110, [65, 12, 29, 14, 6, 75, 38], ⟨479, true, (123891/1000000)⟩⟩, ⟨.polynomial 88, [62, 77, 33, 76, 63, 14, 56], ⟨678, true, (54487/500000)⟩⟩, ⟨.polynomial 26, [18, 72, 67, 6, 39, 73, 28], ⟨346, true, (214781/1000000)⟩⟩, ⟨.polynomial 89, [43, 71, 66, 44, 85, 72, 54], ⟨67, true, (26981/250000)⟩⟩, ⟨.polynomial 91, [20, 72, 69, 43, 41, 15, 57], ⟨127, true, (263017/1000000)⟩⟩, ⟨.polynomial 92, [83, 73, 79, 40, 42, 74, 63], ⟨467, true, (5359/50000)⟩⟩]
def state76 : List Endpoint := [⟨467, true, (5359/50000)⟩, ⟨127, true, (263017/1000000)⟩, ⟨67, true, (26981/250000)⟩, ⟨346, true, (214781/1000000)⟩, ⟨678, true, (54487/500000)⟩, ⟨479, true, (123891/1000000)⟩, ⟨167, true, (107259/1000000)⟩, ⟨36, true, (131689/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨467, true, (5359/50000)⟩, ⟨127, true, (263017/1000000)⟩, ⟨67, true, (26981/250000)⟩, ⟨346, true, (214781/1000000)⟩, ⟨678, true, (54487/500000)⟩, ⟨479, true, (123891/1000000)⟩, ⟨167, true, (107259/1000000)⟩, ⟨36, true, (131689/1000000)⟩, ⟨269, true, (27553/125000)⟩, ⟨268, true, (142309/1000000)⟩, ⟨236, true, (26591/200000)⟩, ⟨149, true, (130499/1000000)⟩, ⟨357, true, (21393/125000)⟩, ⟨145, true, (32633/250000)⟩, ⟨569, true, (158433/500000)⟩, ⟨139, true, (3727/10000)⟩, ⟨245, true, (373217/1000000)⟩, ⟨134, true, (141361/200000)⟩, ⟨579, true, (65433/500000)⟩, ⟨356, true, (85903/500000)⟩, ⟨457, false, (39809/200000)⟩, ⟨247, false, (234359/500000)⟩, ⟨456, false, (270197/1000000)⟩, ⟨145, false, (293521/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 20, 21, 23, 25, 26, 27, 28, 37, 56, 58, 60, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87, 88] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 93, [16, 31, 44, 5, 46, 18, 22], ⟨279, true, (13509/62500)⟩⟩, ⟨.polynomial 37, [8, 3, 39], ⟨37, true, (332613/1000000)⟩⟩, ⟨.polynomial 39, [50, 4, 34], ⟨56, true, (73481/250000)⟩⟩, ⟨.polynomial 112, [13, 47, 22], ⟨235, true, (397761/1000000)⟩⟩, ⟨.polynomial 105, [20, 32, 27], ⟨125, false, (796799/1000000)⟩⟩, ⟨.polynomial 113, [26, 48, 25], ⟨245, false, (574763/1000000)⟩⟩, ⟨.polynomial 46, [52, 48, 6], ⟨247, true, (14659/50000)⟩⟩, ⟨.polynomial 49, [46, 45, 13], ⟨137, true, (293259/1000000)⟩⟩]
def state77 : List Endpoint := [⟨137, true, (293259/1000000)⟩, ⟨247, true, (14659/50000)⟩, ⟨245, false, (574763/1000000)⟩, ⟨125, false, (796799/1000000)⟩, ⟨235, true, (397761/1000000)⟩, ⟨56, true, (73481/250000)⟩, ⟨37, true, (332613/1000000)⟩, ⟨279, true, (13509/62500)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 52, [42, 8, 14], ⟨146, true, (307439/1000000)⟩⟩, ⟨.polynomial 96, [9, 14, 40], ⟨469, true, (324071/1000000)⟩⟩, ⟨.polynomial 54, [14, 41, 40], ⟨689, true, (147487/500000)⟩⟩, ⟨.polynomial 114, [7, 5], ⟨234, true, (87141/500000)⟩⟩, ⟨.polynomial 111, [0], ⟨123, true, (87141/500000)⟩⟩, ⟨.polynomial 59, [26], ⟨134, false, (217367/250000)⟩⟩, ⟨.polynomial 59, [31], ⟨145, false, (58639/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [44, 34, 12, 22, 62, 30, 48], ⟨169, true, (93397/500000)⟩⟩]
def state78 : List Endpoint := [⟨169, true, (93397/500000)⟩, ⟨145, false, (58639/200000)⟩, ⟨134, false, (217367/250000)⟩, ⟨123, true, (87141/500000)⟩, ⟨234, true, (87141/500000)⟩, ⟨689, true, (147487/500000)⟩, ⟨469, true, (324071/1000000)⟩, ⟨146, true, (307439/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [45, 28, 64, 14, 63, 31, 49], ⟨179, true, (122677/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [45, 51, 18, 10, 4, 3], ⟨137, false, (116973/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [45, 8, 26, 64, 46, 29], ⟨146, false, (68653/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [45, 8, 27, 28, 35, 55, 54], ⟨456, true, (187303/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [6, 11, 59, 23, 44, 5], ⟨456, false, (270107/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [3, 27, 59, 60, 61, 33], ⟨356, true, (171959/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 28, 22, 56, 57, 55, 36], ⟨579, true, (130907/1000000)⟩⟩, ⟨.polynomial 61, [55, 27], ⟨58, true, (88603/125000)⟩⟩]
def state79 : List Endpoint := [⟨58, true, (88603/125000)⟩, ⟨579, true, (130907/1000000)⟩, ⟨356, true, (171959/1000000)⟩, ⟨456, false, (270107/1000000)⟩, ⟨456, true, (187303/1000000)⟩, ⟨146, false, (68653/125000)⟩, ⟨137, false, (116973/250000)⟩, ⟨179, true, (122677/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def kept80 : List Endpoint := [⟨58, true, (88603/125000)⟩, ⟨579, true, (130907/1000000)⟩, ⟨356, true, (171959/1000000)⟩, ⟨456, false, (270107/1000000)⟩, ⟨456, true, (187303/1000000)⟩, ⟨179, true, (122677/1000000)⟩, ⟨169, true, (93397/500000)⟩, ⟨469, true, (324071/1000000)⟩, ⟨137, true, (293259/1000000)⟩, ⟨125, false, (796799/1000000)⟩, ⟨279, true, (13509/62500)⟩, ⟨467, true, (5359/50000)⟩, ⟨67, true, (26981/250000)⟩, ⟨346, true, (214781/1000000)⟩, ⟨167, true, (107259/1000000)⟩, ⟨236, true, (26591/200000)⟩, ⟨149, true, (130499/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked80 : references state79 [0, 1, 2, 3, 4, 7, 8, 14, 16, 19, 23, 24, 26, 27, 30, 34, 35, 49, 51, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70] = some kept80 := by decide +kernel

def steps80 : List Step := [⟨.polynomial 62, [12, 19], ⟨89, true, (353887/500000)⟩⟩, ⟨.polynomial 63, [29, 15], ⟨124, true, (707109/1000000)⟩⟩, ⟨.polynomial 64, [27, 13], ⟨134, true, (70703/100000)⟩⟩, ⟨.polynomial 97, [18, 33, 5], ⟨235, true, (198957/500000)⟩⟩, ⟨.polynomial 70, [36, 34, 8], ⟨245, true, (373303/1000000)⟩⟩, ⟨.polynomial 98, [34, 15, 6], ⟨259, true, (440051/1000000)⟩⟩, ⟨.polynomial 75, [32, 30, 12], ⟨139, true, (186397/500000)⟩⟩, ⟨.polynomial 79, [27, 8, 26], ⟨569, true, (316907/1000000)⟩⟩]
def state80 : List Endpoint := [⟨569, true, (316907/1000000)⟩, ⟨139, true, (186397/500000)⟩, ⟨259, true, (440051/1000000)⟩, ⟨245, true, (373303/1000000)⟩, ⟨235, true, (198957/500000)⟩, ⟨134, true, (70703/100000)⟩, ⟨124, true, (707109/1000000)⟩, ⟨89, true, (353887/500000)⟩] ++ kept80
theorem checked80 : replayWithCorners facts clauses kept80 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 99, [3, 24, 6, 31, 26], ⟨145, true, (130607/1000000)⟩⟩, ⟨.polynomial 17, [6, 30, 2, 0, 26], ⟨149, true, (130569/1000000)⟩⟩, ⟨.polynomial 108, [42, 12, 40, 23, 13], ⟨236, true, (133157/1000000)⟩⟩, ⟨.polynomial 84, [43, 3, 41, 18, 14], ⟨269, true, (220693/1000000)⟩⟩, ⟨.polynomial 101, [9, 41, 34, 8, 20, 7, 21], ⟨347, true, (133179/500000)⟩⟩, ⟨.polynomial 110, [35, 7, 18, 8, 3, 42, 22], ⟨479, true, (4963/40000)⟩⟩, ⟨.polynomial 93, [9, 33, 44, 0, 46, 15, 17], ⟨279, true, (216323/1000000)⟩⟩, ⟨.polynomial 94, [4, 3, 39], ⟨239, true, (8937/20000)⟩⟩]
def state81 : List Endpoint := [⟨239, true, (8937/20000)⟩, ⟨279, true, (216323/1000000)⟩, ⟨479, true, (4963/40000)⟩, ⟨347, true, (133179/500000)⟩, ⟨269, true, (220693/1000000)⟩, ⟨236, true, (133157/1000000)⟩, ⟨149, true, (130569/1000000)⟩, ⟨145, true, (130607/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨239, true, (8937/20000)⟩, ⟨279, true, (216323/1000000)⟩, ⟨347, true, (133179/500000)⟩, ⟨269, true, (220693/1000000)⟩, ⟨134, true, (70703/100000)⟩, ⟨124, true, (707109/1000000)⟩, ⟨89, true, (353887/500000)⟩, ⟨58, true, (88603/125000)⟩, ⟨579, true, (130907/1000000)⟩, ⟨369, true, (93/1000)⟩, ⟨289, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩]
theorem retainChecked82 : references state81 [0, 1, 3, 4, 13, 14, 15, 16, 17, 40, 43, 45, 47] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 47, [11, 1, 8], ⟨259, true, (44023/100000)⟩⟩]
def state82 : List Endpoint := [⟨259, true, (44023/100000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-88603/125000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-353887/500000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-8937/20000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-707109/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-44023/100000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-70703/100000),[])]
def factor7 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-220693/1000000),[])]
def factor8 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-216323/1000000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation12
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation12
def factor12 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-133179/500000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (88603/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((88603/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (353887/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((353887/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (8937/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((8937/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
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
  · have he := hb (⟨124, true, (707109/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((707109/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (44023/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((44023/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (70703/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((70703/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (220693/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((220693/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (216323/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((216323/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation12.terms (by simpa [CoordinateRelation12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation12.terms) hs (by decide +kernel) hr
    unfold factor12
    norm_num [CoordinateRelation12.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (133179/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((133179/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(105699/250000)), ((31/251),(85929/200000)), ((293157/500000),(220/251)), ((293157/500000),(220/251)), ((293157/500000),(220/251)), ((293157/500000),(220/251)), ((172099/500000),(1101/1600)), ((43301/200000),(134121/250000)), ((84957/250000),(171403/250000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(205307/500000)), ((31/251),(435997/1000000)), ((831279/1000000),1)]

def box0 : Box := [((31/251),(43319/100000)), ((31/251),(85929/200000)), ((114071/200000),(220/251)), ((137553/250000),(220/251)), ((137553/250000),(220/251)), ((137553/250000),(220/251)), ((168471/500000),(692279/1000000)), ((43301/200000),(134121/250000)), ((39931/125000),(34457/50000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(107061/250000)), ((31/251),(227593/500000)), ((831279/1000000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(186997/250000)⟩, ⟨0,11,false,(107061/250000)⟩, ⟨1,0,false,(43319/100000)⟩, ⟨1,10,true,(161501/200000)⟩, ⟨1,13,true,(831279/1000000)⟩, ⟨2,1,false,(85929/200000)⟩, ⟨2,2,true,(114071/200000)⟩, ⟨3,10,true,(163501/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmpmmp.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(43319/100000)), ((31/251),(85929/200000)), ((114071/200000),(220/251)), ((579373/1000000),(220/251)), ((112747/200000),(220/251)), ((72439/125000),(220/251)), ((172099/500000),(688183/1000000)), ((43301/200000),(134121/250000)), ((84957/250000),(686749/1000000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(107061/250000)), ((31/251),(87253/200000)), ((831279/1000000),1)]
def cutGroup1 : List Cut := [⟨4,5,true,(72439/125000)⟩, ⟨5,4,true,(112747/200000)⟩, ⟨5,12,false,(87253/200000)⟩, ⟨6,3,true,(579373/1000000)⟩, ⟨7,6,true,(172099/500000)⟩, ⟨8,8,true,(84957/250000)⟩, ⟨9,6,false,(688183/1000000)⟩, ⟨10,8,false,(686749/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(105699/250000)), ((31/251),(85929/200000)), ((291999/500000),(220/251)), ((291999/500000),(220/251)), ((291999/500000),(220/251)), ((291999/500000),(220/251)), ((172099/500000),(688183/1000000)), ((43301/200000),(134121/250000)), ((84957/250000),(686749/1000000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(206453/500000)), ((31/251),(87253/200000)), ((831279/1000000),1)]
def cutGroup2 : List Cut := [⟨11,4,true,(579373/1000000)⟩, ⟨12,2,true,(579373/1000000)⟩, ⟨0,11,false,(206453/500000)⟩, ⟨1,0,false,(105699/250000)⟩, ⟨6,3,true,(291999/500000)⟩, ⟨13,5,true,(291999/500000)⟩, ⟨11,4,true,(291999/500000)⟩, ⟨12,2,true,(291999/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨0,11,false,(205307/500000)⟩, ⟨14,12,false,(435997/1000000)⟩, ⟨6,3,true,(293157/500000)⟩, ⟨15,8,false,(171403/250000)⟩, ⟨9,6,false,(1101/1600)⟩, ⟨13,5,true,(293157/500000)⟩, ⟨11,4,true,(293157/500000)⟩, ⟨12,2,true,(293157/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmpmmp.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state82, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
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
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hkept80 := retain_endpoints hstate79 retainChecked80
  have hstate80 := replayWithCorners_sound hs hx hr hkept80 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  exact coordinate_bounds p hbox hs hstate82


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (5,2,7) false, Bracket.fact (4,7,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true, Bracket.fact (7,8,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (1,6,8) true :: Bracket.fact (7,8,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) true hQRS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((1107138757549/31375000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-10472039073/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-7976388414097/125500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-4678573537/125000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((11855267965253/251000000000000))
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
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((17012941/196878125))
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
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-181990118879/10040000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1511312014341/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((819125620799/10040000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-37337841011/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-20900545773/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1124730654139/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1856400825759/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb15 := (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,8,9) true) :: tb13
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨6, .hull 6, .central true, .hull 5, false, false⟩]) ht13 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb15
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht15⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((37972735811101/62750000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb16 := (Bracket.fact (5,2,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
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
          [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((37859713233949/62750000000000))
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
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((77587168704779/125500000000000))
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

def seeds : List Endpoint := [⟨389, false, (37883521233949/62750000000000)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨138, false, (37859713233949/62750000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (206843/500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨125, false, (10348613549/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (37972735811101/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (37972735811101/62750000000000)⟩, ⟨39, false, (51792492657/63001000000)⟩, ⟨38, false, (103913380713/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨24, false, (7752449847879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (279/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (45297655795221/125500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨278, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,8,9) true (37883521233949/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((37883521233949/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (77587168704779/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((77587168704779/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (37859713233949/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((37859713233949/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (206843/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((206843/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (25809445383/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((25809445383/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (25809445383/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((25809445383/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10348613549/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10348613549/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (37972735811101/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((37972735811101/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (37972735811101/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((37972735811101/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (51792492657/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((51792492657/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (103913380713/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((103913380713/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (7763065797879/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((7763065797879/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (7752449847879/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((7752449847879/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,9) true (45297655795221/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-45297655795221/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (1,[58, 69]), (-1,[59, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(-1,[28, 689]), (-1,[68, 289]), (1,[89, 268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (-1,[68, 589]), (1,[89, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,2,3,7,8⟩
def clause : Clause := [[(-1,[239, 789]), (1,[279, 389]), (-1,[289, 379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 2 3 4 1 7
def clause : Clause := [[(1,[134, 27]), (-1,[147, 23]), (-1,[137, 24]), (-1,[347, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 8 2 4 1 7
def clause : Clause := [[(1,[124, 378]), (-1,[147, 238]), (-1,[127, 348]), (-1,[247, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 9 0 4 6 8
def clause : Clause := [[(-1,[46, 389]), (1,[468, 39]), (-1,[68, 349]), (-1,[48, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 5 0 6 8 9
def clause : Clause := [[(-1,[68, 459]), (-1,[689, 45]), (1,[89, 456]), (-1,[69, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 5 7 0 6 8 9
def clause : Clause := [[(-1,[68, 579]), (-1,[689, 57]), (-1,[89, 567]), (1,[69, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 9 0 5 6 8
def clause : Clause := [[(-1,[56, 189]), (-1,[568, 19]), (-1,[68, 159]), (1,[58, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 7 0 2 8 9
def clause : Clause := [[(-1,[28, 679]), (1,[289, 67]), (-1,[89, 267]), (-1,[29, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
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
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,7,8)
def clause : Clause := [[(-1,[267]), (1,[278]), (-1,[268]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (6,7,8,9)
def clause : Clause := [[(-1,[678]), (1,[689]), (-1,[679]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C56

namespace C57
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C57

namespace C58
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C59

namespace C60
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C60

namespace C61
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,9,0)]), (-1,[(9,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C61

namespace C62
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,1,2)]), (-1,[(1,6,7)]), (-1,[(2,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (3,8,9) 7
def clause : Clause := [[(1,[389]), (-1,[378]), (-1,[789]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (1,[56, 357]), (-1,[57, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨5,4,6,8,9⟩
def clause : Clause := [[(1,[456, 589]), (-1,[458, 569]), (-1,[459, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨6,0,2,4,5⟩
def clause : Clause := [[(1,[26, 456]), (-1,[46, 256]), (-1,[56, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 0 6 2 3 8 9
def clause : Clause := [[(-1,[238, 69]), (-1,[389, 26]), (1,[289, 36]), (-1,[239, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 2 5 6 7 8 9
def clause : Clause := [[(1,[678, 259]), (-1,[789, 256]), (-1,[689, 257]), (-1,[679, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 3 9 0 5 6 7
def clause : Clause := [[(-1,[56, 379]), (-1,[567, 39]), (1,[67, 359]), (-1,[57, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.supportPent (3,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C97

namespace C98
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C98

namespace C99
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 2 5 0 6 8 9
def clause : Clause := [[(-1,[68, 259]), (-1,[689, 25]), (-1,[89, 256]), (1,[69, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,4,5,1)
def clause : Clause := [[(-1,[245]), (-1,[125]), (1,[124]), (1,[145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (-1,[179, 245]), (1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C57.terms (by simpa [C57.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C58.terms (by
      have h := p.upper_area.1
      norm_num [C58.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C59.terms (by
      have h := p.upper_area.2
      norm_num [C59.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C60.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C60.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C61.terms (by
      have hS := p.triangle_spread (i := 3) (j := 6) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 9) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 9)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 9) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 9) := Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C61.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 9) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C62.terms (by
      have hS := p.triangle_spread (i := 4) (j := 7) (k := 1) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 1) (c := 2) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 1)|+|sarea (W 6) (W 7) (W 2)| ≤ sarea (W 4) (W 1) (W 2) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 2) := Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 1) (W 6) (W 7),sarea_cycle (W 2) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have hS := p.triangle_spread (i := 7) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 71, 26], ⟨69, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [14, 62, 37], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [9, 48, 38], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 3, [91, 78, 89, 85, 25], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [87, 75, 86, 81, 22], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [80, 77, 79, 78, 22], ⟨15, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [83, 76, 80, 77, 24], ⟨69, true, (230777/1000000)⟩⟩, ⟨.polynomial 7, [95, 70, 92, 76, 31], ⟨123, true, (29621/250000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (29621/250000)⟩, ⟨69, true, (230777/1000000)⟩, ⟨15, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨347, false, (100899/200000)⟩, ⟨127, false, (100899/200000)⟩, ⟨69, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [95, 65, 93, 68, 21], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 9, [1, 60, 74, 61, 11], ⟨234, true, (125237/1000000)⟩⟩, ⟨.polynomial 10, [63, 55, 61, 59, 17], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 11, [60, 53, 59, 58, 12], ⟨356, true, (146369/1000000)⟩⟩, ⟨.polynomial 12, [2, 48, 73, 64, 25], ⟨347, true, (234197/1000000)⟩⟩, ⟨.polynomial 13, [96, 71, 89, 81, 36], ⟨357, true, (146287/1000000)⟩⟩, ⟨.polynomial 14, [97, 48, 8, 62, 19], ⟨59, true, (53249/500000)⟩⟩, ⟨.polynomial 15, [90, 52, 0, 53, 34], ⟨589, true, (61511/500000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (61511/500000)⟩, ⟨59, true, (53249/500000)⟩, ⟨357, true, (146287/1000000)⟩, ⟨347, true, (234197/1000000)⟩, ⟨356, true, (146369/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨234, true, (125237/1000000)⟩, ⟨29, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [8, 52, 79, 62, 23], ⟨127, true, (233481/1000000)⟩⟩, ⟨.polynomial 17, [69, 51, 61, 56, 22], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 18, [79, 48, 73, 54, 16], ⟨478, true, (102863/1000000)⟩⟩, ⟨.polynomial 19, [15, 59, 89, 84, 27], ⟨38, true, (53249/500000)⟩⟩, ⟨.polynomial 20, [16, 46, 91, 74, 37], ⟨268, true, (53249/500000)⟩⟩, ⟨.polynomial 21, [96, 47, 92, 5, 38], ⟨568, true, (116981/500000)⟩⟩, ⟨.polynomial 22, [13, 51, 94, 76, 39], ⟨129, true, (53249/500000)⟩⟩, ⟨.polynomial 23, [87, 48, 77, 64, 23], ⟨279, true, (29977/200000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (29977/200000)⟩, ⟨129, true, (53249/500000)⟩, ⟨568, true, (116981/500000)⟩, ⟨268, true, (53249/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨478, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (233481/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [60, 112, 70, 111, 11, 109, 31], ⟨27, true, (61763/500000)⟩⟩, ⟨.polynomial 25, [77, 81, 61, 92, 71, 87, 22], ⟨126, true, (196509/1000000)⟩⟩, ⟨.polynomial 26, [89, 69, 62, 93, 87, 73, 24], ⟨346, true, (196509/1000000)⟩⟩, ⟨.polynomial 27, [63, 92, 10, 78, 88, 72, 40], ⟨378, true, (2469/20000)⟩⟩, ⟨.polynomial 28, [108, 68, 99, 78, 106, 70, 48], ⟨468, true, (20791/200000)⟩⟩, ⟨.polynomial 29, [100, 66, 55, 110, 22, 67, 46], ⟨456, true, (123163/1000000)⟩⟩, ⟨.polynomial 30, [101, 61, 56, 106, 100, 63, 29], ⟨578, true, (196509/1000000)⟩⟩, ⟨.polynomial 31, [108, 60, 9, 103, 102, 65, 49], ⟨169, true, (123501/1000000)⟩⟩]
def state3 : List Endpoint := [⟨169, true, (123501/1000000)⟩, ⟨578, true, (196509/1000000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨468, true, (20791/200000)⟩, ⟨378, true, (2469/20000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨27, true, (61763/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨169, true, (123501/1000000)⟩, ⟨578, true, (196509/1000000)⟩, ⟨456, true, (123163/1000000)⟩, ⟨468, true, (20791/200000)⟩, ⟨378, true, (2469/20000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨27, true, (61763/500000)⟩, ⟨279, true, (29977/200000)⟩, ⟨129, true, (53249/500000)⟩, ⟨568, true, (116981/500000)⟩, ⟨268, true, (53249/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨478, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (233481/1000000)⟩, ⟨357, true, (146287/1000000)⟩, ⟨356, true, (146369/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨389, false, (37883521233949/62750000000000)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨358, false, (206843/500000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨125, false, (10348613549/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (37972735811101/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (37972735811101/62750000000000)⟩, ⟨38, false, (103913380713/250000000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨24, false, (7752449847879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨89, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 20, 21, 23, 27, 28, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 79, 81, 83, 84, 85, 86, 88, 90, 91, 92, 94, 95, 97, 98, 99, 102, 103, 104, 107, 108, 111, 112, 113, 115, 116, 117, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [21, 46, 76, 67, 19, 47, 29], ⟨67, true, (11943/125000)⟩⟩, ⟨.polynomial 33, [19, 0, 80, 61, 13, 52, 43], ⟨678, true, (3039/31250)⟩⟩, ⟨.polynomial 34, [74, 48, 16, 69, 11, 55, 35], ⟨167, true, (2423/25000)⟩⟩, ⟨.polynomial 35, [68, 0, 60, 63, 67, 54, 29], ⟨467, true, (50199/500000)⟩⟩, ⟨.polynomial 36, [11, 84, 72], ⟨25, true, (154763/500000)⟩⟩, ⟨.polynomial 37, [25, 4, 65], ⟨37, true, (291783/1000000)⟩⟩, ⟨.polynomial 38, [88, 83, 9], ⟨48, true, (57991/200000)⟩⟩, ⟨.polynomial 39, [87, 6, 58], ⟨56, true, (35193/125000)⟩⟩]
def state4 : List Endpoint := [⟨56, true, (35193/125000)⟩, ⟨48, true, (57991/200000)⟩, ⟨37, true, (291783/1000000)⟩, ⟨25, true, (154763/500000)⟩, ⟨467, true, (50199/500000)⟩, ⟨167, true, (2423/25000)⟩, ⟨678, true, (3039/31250)⟩, ⟨67, true, (11943/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [88, 47, 9], ⟨78, false, (293493/500000)⟩⟩, ⟨.polynomial 41, [84, 78, 26], ⟨235, true, (332369/1000000)⟩⟩, ⟨.polynomial 42, [81, 79, 12], ⟨245, true, (309163/1000000)⟩⟩, ⟨.polynomial 43, [45, 82, 17], ⟨146, false, (293493/500000)⟩⟩, ⟨.polynomial 44, [83, 79, 8], ⟨247, true, (143199/500000)⟩⟩, ⟨.polynomial 45, [81, 21, 62], ⟨259, true, (67177/200000)⟩⟩, ⟨.polynomial 46, [81, 25, 12], ⟨278, true, (148373/500000)⟩⟩, ⟨.polynomial 47, [31, 73, 64], ⟨359, true, (332287/1000000)⟩⟩]
def state5 : List Endpoint := [⟨359, true, (332287/1000000)⟩, ⟨278, true, (148373/500000)⟩, ⟨259, true, (67177/200000)⟩, ⟨247, true, (143199/500000)⟩, ⟨146, false, (293493/500000)⟩, ⟨245, true, (309163/1000000)⟩, ⟨235, true, (332369/1000000)⟩, ⟨78, false, (293493/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [77, 76, 13], ⟨137, true, (7073/25000)⟩⟩, ⟨.polynomial 49, [78, 76, 17], ⟨139, true, (309501/1000000)⟩⟩, ⟨.polynomial 50, [22, 76, 63], ⟨389, true, (6189/20000)⟩⟩, ⟨.polynomial 51, [73, 15, 16], ⟨146, true, (145159/500000)⟩⟩, ⟨.polynomial 52, [74, 33, 68], ⟨148, true, (288863/1000000)⟩⟩, ⟨.polynomial 53, [19, 67, 66], ⟨689, true, (17703/62500)⟩⟩, ⟨.polynomial 54, [8, 65], ⟨59, true, (132787/1000000)⟩⟩, ⟨.polynomial 55, [13, 58], ⟨234, true, (1697/12500)⟩⟩]
def state6 : List Endpoint := [⟨234, true, (1697/12500)⟩, ⟨59, true, (132787/1000000)⟩, ⟨689, true, (17703/62500)⟩, ⟨148, true, (288863/1000000)⟩, ⟨146, true, (145159/500000)⟩, ⟨389, true, (6189/20000)⟩, ⟨139, true, (309501/1000000)⟩, ⟨137, true, (7073/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [8, 46], ⟨589, true, (34047/250000)⟩⟩, ⟨.polynomial 57, [1], ⟨123, true, (1697/12500)⟩⟩, ⟨.polynomial 58, [90], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 59, [89], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [72, 99, 110, 113, 71, 68], ⟨56, false, (523423/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [72, 97, 109, 36, 116, 71], ⟨37, false, (598957/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,5, false⟩, [73, 98, 110, 37, 114, 20], ⟨357, true, (154311/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 48, 23, 51, 109, 13, 83], ⟨169, true, (162543/1000000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (162543/1000000)⟩, ⟨357, true, (154311/1000000)⟩, ⟨37, false, (598957/1000000)⟩, ⟨56, false, (523423/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (1697/12500)⟩, ⟨589, true, (34047/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,8, true⟩, [74, 1, 112, 26, 73, 57], ⟨378, false, (23181/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [75, 2, 113, 27, 26, 96, 89], ⟨478, true, (63837/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 94, 33, 54, 27, 97, 0], ⟨468, true, (129557/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [6, 86, 34, 115, 28, 91, 0], ⟨478, true, (134489/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [75, 46, 113, 28, 120, 48], ⟨36, true, (21569/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [76, 47, 114, 29, 14, 113], ⟨69, true, (237013/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [29, 36, 115, 37, 125, 112, 111], ⟨236, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [77, 17, 1, 116, 78, 16], ⟨56, false, (486157/1000000)⟩⟩]
def state8 : List Endpoint := [⟨56, false, (486157/1000000)⟩, ⟨236, true, (122469/1000000)⟩, ⟨69, true, (237013/1000000)⟩, ⟨36, true, (21569/200000)⟩, ⟨478, true, (134489/1000000)⟩, ⟨468, true, (129557/1000000)⟩, ⟨478, true, (63837/500000)⟩, ⟨378, false, (23181/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨56, false, (486157/1000000)⟩, ⟨236, true, (122469/1000000)⟩, ⟨69, true, (237013/1000000)⟩, ⟨36, true, (21569/200000)⟩, ⟨478, true, (134489/1000000)⟩, ⟨378, false, (23181/62500)⟩, ⟨169, true, (162543/1000000)⟩, ⟨357, true, (154311/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (1697/12500)⟩, ⟨589, true, (34047/250000)⟩, ⟨234, true, (1697/12500)⟩, ⟨59, true, (132787/1000000)⟩, ⟨689, true, (17703/62500)⟩, ⟨148, true, (288863/1000000)⟩, ⟨146, true, (145159/500000)⟩, ⟨389, true, (6189/20000)⟩, ⟨137, true, (7073/25000)⟩, ⟨278, true, (148373/500000)⟩, ⟨259, true, (67177/200000)⟩, ⟨247, true, (143199/500000)⟩, ⟨146, false, (293493/500000)⟩, ⟨245, true, (309163/1000000)⟩, ⟨56, true, (35193/125000)⟩, ⟨25, true, (154763/500000)⟩, ⟨467, true, (50199/500000)⟩, ⟨167, true, (2423/25000)⟩, ⟨678, true, (3039/31250)⟩, ⟨67, true, (11943/125000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨279, true, (29977/200000)⟩, ⟨38, true, (53249/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (233481/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨125, false, (10348613549/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (37972735811101/62750000000000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 32, 35, 36, 37, 38, 39, 45, 48, 52, 54, 55, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 85, 86, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 117, 118, 119, 120, 121, 122, 123, 124, 126, 127] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,8, false⟩, [50, 14, 2, 79, 35, 71], ⟨268, true, (106999/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [51, 15, 3, 80, 86, 63, 62], ⟨456, true, (153107/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [52, 16, 4, 81, 83, 13], ⟨568, true, (238723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [50, 1, 77, 79, 78, 23], ⟨269, true, (6331/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [50, 64, 38, 25, 50], ⟨127, false, (497097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [51, 65, 39, 26, 17, 75], ⟨347, true, (60293/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [52, 66, 40, 27, 16, 46], ⟨137, false, (120673/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [53, 67, 41, 28, 82, 40], ⟨479, true, (110543/1000000)⟩⟩]
def state9 : List Endpoint := [⟨479, true, (110543/1000000)⟩, ⟨137, false, (120673/250000)⟩, ⟨347, true, (60293/250000)⟩, ⟨127, false, (497097/1000000)⟩, ⟨269, true, (6331/40000)⟩, ⟨568, true, (238723/1000000)⟩, ⟨456, true, (153107/1000000)⟩, ⟨268, true, (106999/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [53, 0, 39, 29, 86, 77, 25], ⟨378, true, (6549/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [50, 23, 5, 8, 32, 71, 70], ⟨456, true, (32571/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [51, 64, 41, 29, 33, 72, 71], ⟨457, true, (23187/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [51, 27, 78, 41, 19, 20], ⟨456, false, (273533/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [52, 72, 30, 6, 24, 58], ⟨247, false, (48617/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [53, 73, 31, 7, 23, 90], ⟨127, true, (119209/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [54, 74, 32, 8, 22, 23], ⟨457, false, (51807/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [55, 75, 33, 9, 83, 78], ⟨157, true, (56751/500000)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (56751/500000)⟩, ⟨457, false, (51807/250000)⟩, ⟨127, true, (119209/500000)⟩, ⟨247, false, (48617/100000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨457, true, (23187/200000)⟩, ⟨456, true, (32571/200000)⟩, ⟨378, true, (6549/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [54, 0, 34, 23, 104, 41, 103], ⟨27, true, (162891/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [10, 44, 83, 84, 85, 24], ⟨356, true, (163443/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [11, 45, 84, 85, 87, 33, 22], ⟨468, true, (13873/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [41, 46, 45, 79, 80, 78, 76], ⟨579, true, (122469/1000000)⟩⟩, ⟨.polynomial 60, [78, 48], ⟨58, true, (348549/500000)⟩⟩, ⟨.polynomial 61, [50, 76], ⟨89, true, (347697/500000)⟩⟩, ⟨.polynomial 62, [94, 49], ⟨124, true, (69677/100000)⟩⟩, ⟨.polynomial 63, [89, 49], ⟨134, true, (87531/125000)⟩⟩]
def state11 : List Endpoint := [⟨134, true, (87531/125000)⟩, ⟨124, true, (69677/100000)⟩, ⟨89, true, (347697/500000)⟩, ⟨58, true, (348549/500000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨468, true, (13873/100000)⟩, ⟨356, true, (163443/1000000)⟩, ⟨27, true, (162891/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [7, 106, 97], ⟨25, true, (348891/1000000)⟩⟩, ⟨.polynomial 65, [28, 27, 90], ⟨39, true, (218929/500000)⟩⟩, ⟨.polynomial 66, [110, 105, 7], ⟨48, true, (32473/100000)⟩⟩, ⟨.polynomial 67, [28, 99, 93], ⟨237, true, (308469/1000000)⟩⟩, ⟨.polynomial 68, [29, 24, 93], ⟨239, true, (23359/62500)⟩⟩, ⟨.polynomial 69, [105, 103, 19], ⟨245, true, (69771/200000)⟩⟩, ⟨.polynomial 70, [103, 16, 14], ⟨125, true, (11123/25000)⟩⟩, ⟨.polynomial 71, [105, 30, 28], ⟨258, true, (219361/500000)⟩⟩]
def state12 : List Endpoint := [⟨258, true, (219361/500000)⟩, ⟨125, true, (11123/25000)⟩, ⟨245, true, (69771/200000)⟩, ⟨239, true, (23359/62500)⟩, ⟨237, true, (308469/1000000)⟩, ⟨48, true, (32473/100000)⟩, ⟨39, true, (218929/500000)⟩, ⟨25, true, (348891/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨258, true, (219361/500000)⟩, ⟨125, true, (11123/25000)⟩, ⟨245, true, (69771/200000)⟩, ⟨239, true, (23359/62500)⟩, ⟨237, true, (308469/1000000)⟩, ⟨48, true, (32473/100000)⟩, ⟨39, true, (218929/500000)⟩, ⟨25, true, (348891/1000000)⟩, ⟨134, true, (87531/125000)⟩, ⟨124, true, (69677/100000)⟩, ⟨89, true, (347697/500000)⟩, ⟨58, true, (348549/500000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨468, true, (13873/100000)⟩, ⟨356, true, (163443/1000000)⟩, ⟨457, false, (51807/250000)⟩, ⟨247, false, (48617/100000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨457, true, (23187/200000)⟩, ⟨378, true, (6549/40000)⟩, ⟨479, true, (110543/1000000)⟩, ⟨347, true, (60293/250000)⟩, ⟨127, false, (497097/1000000)⟩, ⟨568, true, (238723/1000000)⟩, ⟨56, false, (486157/1000000)⟩, ⟨236, true, (122469/1000000)⟩, ⟨478, true, (134489/1000000)⟩, ⟨378, false, (23181/62500)⟩, ⟨169, true, (162543/1000000)⟩, ⟨357, true, (154311/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨59, true, (132787/1000000)⟩, ⟨689, true, (17703/62500)⟩, ⟨137, true, (7073/25000)⟩, ⟨247, true, (143199/500000)⟩, ⟨56, true, (35193/125000)⟩, ⟨467, true, (50199/500000)⟩, ⟨38, true, (53249/500000)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨125, false, (10348613549/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 23, 24, 26, 27, 29, 32, 33, 36, 37, 38, 39, 40, 45, 46, 50, 53, 56, 58, 64, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 105, 106, 107, 108, 110, 111, 112, 114, 115, 116, 118, 119, 120] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 72, [21, 64, 20], ⟨349, true, (88943/200000)⟩⟩, ⟨.polynomial 73, [30, 65, 13], ⟨359, true, (18489/50000)⟩⟩, ⟨.polynomial 74, [69, 67, 30], ⟨139, true, (348543/1000000)⟩⟩, ⟨.polynomial 75, [22, 67, 58], ⟨389, true, (13989/40000)⟩⟩, ⟨.polynomial 76, [64, 30, 61], ⟨148, true, (320489/1000000)⟩⟩, ⟨.polynomial 77, [41, 25, 61], ⟨469, true, (303941/1000000)⟩⟩, ⟨.polynomial 78, [64, 18, 62], ⟨569, true, (308469/1000000)⟩⟩, ⟨.polynomial 3, [90, 18, 14, 44, 60], ⟨28, true, (116357/1000000)⟩⟩]
def state13 : List Endpoint := [⟨28, true, (116357/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨469, true, (303941/1000000)⟩, ⟨148, true, (320489/1000000)⟩, ⟨389, true, (13989/40000)⟩, ⟨139, true, (348543/1000000)⟩, ⟨359, true, (18489/50000)⟩, ⟨349, true, (88943/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 6, [43, 18, 39, 84, 60], ⟨69, true, (237461/1000000)⟩⟩, ⟨.polynomial 79, [13, 78, 84, 30, 36], ⟨234, true, (137819/1000000)⟩⟩, ⟨.polynomial 12, [0, 70, 44, 18, 58], ⟨347, true, (30429/125000)⟩⟩, ⟨.polynomial 80, [92, 69, 89, 25, 35], ⟨357, true, (6561/40000)⟩⟩, ⟨.polynomial 81, [74, 5, 73, 35, 29], ⟨589, true, (93021/500000)⟩⟩, ⟨.polynomial 17, [21, 72, 10, 76, 53], ⟨149, true, (30853/250000)⟩⟩, ⟨.polynomial 82, [94, 86, 49, 88, 31], ⟨26, true, (127343/1000000)⟩⟩, ⟨.polynomial 83, [89, 38, 87, 28, 32], ⟨268, true, (32083/250000)⟩⟩]
def state14 : List Endpoint := [⟨268, true, (32083/250000)⟩, ⟨26, true, (127343/1000000)⟩, ⟨149, true, (30853/250000)⟩, ⟨589, true, (93021/500000)⟩, ⟨357, true, (6561/40000)⟩, ⟨347, true, (30429/125000)⟩, ⟨234, true, (137819/1000000)⟩, ⟨69, true, (237461/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 84, [90, 9, 88, 10, 33], ⟨269, true, (26027/125000)⟩⟩, ⟨.polynomial 85, [96, 88, 95, 51, 32], ⟨27, true, (85133/500000)⟩⟩, ⟨.polynomial 19, [10, 14, 28, 93, 61], ⟨38, true, (120211/1000000)⟩⟩, ⟨.polynomial 21, [30, 51, 95, 6, 70], ⟨568, true, (122507/500000)⟩⟩, ⟨.polynomial 86, [95, 11, 16, 5, 23, 96, 63], ⟨36, true, (57831/500000)⟩⟩, ⟨.polynomial 87, [88, 92, 87, 22, 54, 93, 71], ⟨167, true, (5069/50000)⟩⟩, ⟨.polynomial 88, [77, 94, 54, 93, 78, 22, 66], ⟨678, true, (20131/200000)⟩⟩, ⟨.polynomial 26, [32, 89, 83, 48, 57, 90, 45], ⟨346, true, (206849/1000000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (206849/1000000)⟩, ⟨678, true, (20131/200000)⟩, ⟨167, true, (5069/50000)⟩, ⟨36, true, (57831/500000)⟩, ⟨568, true, (122507/500000)⟩, ⟨38, true, (120211/1000000)⟩, ⟨27, true, (85133/500000)⟩, ⟨269, true, (26027/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 89, [59, 88, 82, 30, 102, 89, 63], ⟨67, true, (50169/500000)⟩⟩, ⟨.polynomial 90, [27, 90, 97, 24, 99, 23, 42], ⟨239, true, (395533/1000000)⟩⟩, ⟨.polynomial 91, [35, 90, 86, 0, 60, 23, 67], ⟨127, true, (30727/125000)⟩⟩, ⟨.polynomial 92, [101, 91, 97, 26, 61, 92, 76], ⟨467, true, (12723/125000)⟩⟩, ⟨.polynomial 93, [87, 17, 25, 46, 26, 88, 68], ⟨479, true, (55583/500000)⟩⟩, ⟨.polynomial 94, [31, 85, 101, 0, 103, 41, 46], ⟨279, true, (49511/250000)⟩⟩, ⟨.polynomial 36, [12, 108, 101], ⟨25, true, (178133/500000)⟩⟩, ⟨.polynomial 37, [10, 6, 97], ⟨37, true, (309/1000)⟩⟩]
def state16 : List Endpoint := [⟨37, true, (309/1000)⟩, ⟨25, true, (178133/500000)⟩, ⟨279, true, (49511/250000)⟩, ⟨479, true, (55583/500000)⟩, ⟨467, true, (12723/125000)⟩, ⟨127, true, (30727/125000)⟩, ⟨239, true, (395533/1000000)⟩, ⟨67, true, (50169/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨37, true, (309/1000)⟩, ⟨25, true, (178133/500000)⟩, ⟨279, true, (49511/250000)⟩, ⟨479, true, (55583/500000)⟩, ⟨467, true, (12723/125000)⟩, ⟨127, true, (30727/125000)⟩, ⟨67, true, (50169/500000)⟩, ⟨346, true, (206849/1000000)⟩, ⟨678, true, (20131/200000)⟩, ⟨167, true, (5069/50000)⟩, ⟨36, true, (57831/500000)⟩, ⟨568, true, (122507/500000)⟩, ⟨38, true, (120211/1000000)⟩, ⟨269, true, (26027/125000)⟩, ⟨268, true, (32083/250000)⟩, ⟨149, true, (30853/250000)⟩, ⟨589, true, (93021/500000)⟩, ⟨357, true, (6561/40000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨148, true, (320489/1000000)⟩, ⟨389, true, (13989/40000)⟩, ⟨139, true, (348543/1000000)⟩, ⟨245, true, (69771/200000)⟩, ⟨237, true, (308469/1000000)⟩, ⟨48, true, (32473/100000)⟩, ⟨134, true, (87531/125000)⟩, ⟨124, true, (69677/100000)⟩, ⟨89, true, (347697/500000)⟩, ⟨58, true, (348549/500000)⟩, ⟨579, true, (122469/1000000)⟩, ⟨468, true, (13873/100000)⟩, ⟨356, true, (163443/1000000)⟩, ⟨247, false, (48617/100000)⟩, ⟨56, false, (486157/1000000)⟩, ⟨236, true, (122469/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨125, false, (10348613549/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 25, 27, 28, 29, 34, 36, 37, 40, 41, 42, 43, 44, 45, 46, 48, 56, 57, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 39, [76, 6, 56], ⟨56, true, (143169/500000)⟩⟩, ⟨.polynomial 95, [35, 14, 64], ⟨239, true, (84737/200000)⟩⟩, ⟨.polynomial 44, [74, 70, 6], ⟨247, true, (35973/125000)⟩⟩, ⟨.polynomial 45, [72, 5, 32], ⟨259, true, (413513/1000000)⟩⟩, ⟨.polynomial 46, [72, 18, 12], ⟨278, true, (321987/1000000)⟩⟩, ⟨.polynomial 48, [70, 69, 14], ⟨137, true, (14369/50000)⟩⟩, ⟨.polynomial 51, [64, 10, 15], ⟨146, true, (74041/250000)⟩⟩, ⟨.polynomial 96, [11, 10, 61], ⟨469, true, (6119/20000)⟩⟩]
def state17 : List Endpoint := [⟨469, true, (6119/20000)⟩, ⟨146, true, (74041/250000)⟩, ⟨137, true, (14369/50000)⟩, ⟨278, true, (321987/1000000)⟩, ⟨259, true, (413513/1000000)⟩, ⟨247, true, (35973/125000)⟩, ⟨239, true, (84737/200000)⟩, ⟨56, true, (143169/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [16, 62, 61], ⟨689, true, (57331/200000)⟩⟩, ⟨.polynomial 97, [7, 45], ⟨123, true, (167641/1000000)⟩⟩, ⟨.polynomial 54, [6, 62], ⟨59, true, (40869/250000)⟩⟩, ⟨.polynomial 98, [34, 43], ⟨234, true, (10117/62500)⟩⟩, ⟨.polynomial 58, [37], ⟨145, false, (37469/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [64, 44, 12, 23, 88, 34, 70], ⟨169, true, (88241/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [65, 31, 90, 14, 89, 35, 71], ⟨179, true, (60057/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 71, 21, 91, 39, 75, 45], ⟨478, true, (146077/1000000)⟩⟩]
def state18 : List Endpoint := [⟨478, true, (146077/1000000)⟩, ⟨179, true, (60057/500000)⟩, ⟨169, true, (88241/500000)⟩, ⟨145, false, (37469/125000)⟩, ⟨234, true, (10117/62500)⟩, ⟨59, true, (40869/250000)⟩, ⟨123, true, (167641/1000000)⟩, ⟨689, true, (57331/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,9, true⟩, [66, 27, 90, 15, 5, 43], ⟨69, true, (6113/25000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [66, 8, 0, 91, 67, 6], ⟨56, false, (239747/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [67, 9, 1, 92, 98, 91, 16], ⟨236, true, (128087/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [68, 10, 2, 93, 47, 35], ⟨568, true, (247723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [66, 78, 25, 17, 66], ⟨127, false, (495711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [67, 79, 26, 18, 9, 46], ⟨347, true, (247091/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [68, 80, 27, 19, 12, 62], ⟨137, false, (477923/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [69, 81, 28, 20, 94, 38], ⟨479, true, (114157/1000000)⟩⟩]
def state19 : List Endpoint := [⟨479, true, (114157/1000000)⟩, ⟨137, false, (477923/1000000)⟩, ⟨347, true, (247091/1000000)⟩, ⟨127, false, (495711/1000000)⟩, ⟨568, true, (247723/1000000)⟩, ⟨236, true, (128087/1000000)⟩, ⟨56, false, (239747/500000)⟩, ⟨69, true, (6113/25000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [69, 16, 37, 96, 70, 39], ⟨146, false, (70273/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [70, 1, 27, 22, 98, 92, 45], ⟨378, true, (177291/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [67, 17, 39, 40, 48, 86, 85], ⟨456, true, (44169/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [68, 80, 29, 22, 49, 87, 86], ⟨457, true, (120147/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [68, 21, 93, 35, 63, 15], ⟨456, false, (136029/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [69, 87, 23, 7, 19, 55], ⟨127, true, (1539/6250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [70, 88, 24, 8, 96, 91], ⟨157, true, (114131/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [69, 0, 25, 48, 111, 32, 110], ⟨27, true, (89659/500000)⟩⟩]
def state20 : List Endpoint := [⟨27, true, (89659/500000)⟩, ⟨157, true, (114131/1000000)⟩, ⟨127, true, (1539/6250)⟩, ⟨456, false, (136029/500000)⟩, ⟨457, true, (120147/1000000)⟩, ⟨456, true, (44169/250000)⟩, ⟨378, true, (177291/1000000)⟩, ⟨146, false, (70273/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 41, 96, 97, 98, 49], ⟨356, true, (41741/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 42, 97, 98, 100, 52, 17], ⟨468, true, (29519/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [9, 43, 38, 92, 93, 91, 52], ⟨579, true, (32161/250000)⟩⟩, ⟨.polynomial 60, [91, 43], ⟨58, true, (140101/200000)⟩⟩, ⟨.polynomial 61, [42, 90], ⟨89, true, (175047/250000)⟩⟩, ⟨.polynomial 62, [105, 46], ⟨124, true, (70123/100000)⟩⟩, ⟨.polynomial 63, [102, 42], ⟨134, true, (350817/500000)⟩⟩, ⟨.polynomial 64, [7, 115, 108], ⟨25, true, (182659/500000)⟩⟩]
def state21 : List Endpoint := [⟨25, true, (182659/500000)⟩, ⟨134, true, (350817/500000)⟩, ⟨124, true, (70123/100000)⟩, ⟨89, true, (175047/250000)⟩, ⟨58, true, (140101/200000)⟩, ⟨579, true, (32161/250000)⟩, ⟨468, true, (29519/200000)⟩, ⟨356, true, (41741/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨25, true, (182659/500000)⟩, ⟨134, true, (350817/500000)⟩, ⟨124, true, (70123/100000)⟩, ⟨89, true, (175047/250000)⟩, ⟨58, true, (140101/200000)⟩, ⟨579, true, (32161/250000)⟩, ⟨468, true, (29519/200000)⟩, ⟨356, true, (41741/250000)⟩, ⟨157, true, (114131/1000000)⟩, ⟨127, true, (1539/6250)⟩, ⟨456, false, (136029/500000)⟩, ⟨457, true, (120147/1000000)⟩, ⟨456, true, (44169/250000)⟩, ⟨378, true, (177291/1000000)⟩, ⟨479, true, (114157/1000000)⟩, ⟨347, true, (247091/1000000)⟩, ⟨127, false, (495711/1000000)⟩, ⟨568, true, (247723/1000000)⟩, ⟨236, true, (128087/1000000)⟩, ⟨56, false, (239747/500000)⟩, ⟨69, true, (6113/25000)⟩, ⟨478, true, (146077/1000000)⟩, ⟨179, true, (60057/500000)⟩, ⟨169, true, (88241/500000)⟩, ⟨145, false, (37469/125000)⟩, ⟨59, true, (40869/250000)⟩, ⟨689, true, (57331/200000)⟩, ⟨137, true, (14369/50000)⟩, ⟨247, true, (35973/125000)⟩, ⟨56, true, (143169/500000)⟩, ⟨279, true, (49511/250000)⟩, ⟨467, true, (12723/125000)⟩, ⟨36, true, (57831/500000)⟩, ⟨38, true, (120211/1000000)⟩, ⟨269, true, (26027/125000)⟩, ⟨268, true, (32083/250000)⟩, ⟨149, true, (30853/250000)⟩, ⟨357, true, (6561/40000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨125, false, (10348613549/12600200000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 34, 37, 39, 42, 44, 50, 52, 53, 54, 55, 57, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 65, [32, 20, 64], ⟨39, true, (226591/500000)⟩⟩, ⟨.polynomial 66, [79, 76, 7], ⟨48, true, (66719/200000)⟩⟩, ⟨.polynomial 99, [20, 73, 9], ⟨235, true, (388051/1000000)⟩⟩, ⟨.polynomial 68, [21, 37, 67], ⟨239, true, (429303/1000000)⟩⟩, ⟨.polynomial 69, [77, 75, 16], ⟨245, true, (90669/250000)⟩⟩, ⟨.polynomial 70, [75, 14, 13], ⟨125, true, (453371/1000000)⟩⟩, ⟨.polynomial 71, [77, 41, 23], ⟨258, true, (93811/200000)⟩⟩, ⟨.polynomial 100, [77, 37, 12], ⟨259, true, (52461/125000)⟩⟩]
def state22 : List Endpoint := [⟨259, true, (52461/125000)⟩, ⟨258, true, (93811/200000)⟩, ⟨125, true, (453371/1000000)⟩, ⟨245, true, (90669/250000)⟩, ⟨239, true, (429303/1000000)⟩, ⟨235, true, (388051/1000000)⟩, ⟨48, true, (66719/200000)⟩, ⟨39, true, (226591/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 72, [23, 71, 22], ⟨349, true, (56781/125000)⟩⟩, ⟨.polynomial 73, [46, 72, 14], ⟨359, true, (385669/1000000)⟩⟩, ⟨.polynomial 74, [76, 74, 33], ⟨139, true, (181241/500000)⟩⟩, ⟨.polynomial 75, [24, 74, 66], ⟨389, true, (363291/1000000)⟩⟩, ⟨.polynomial 76, [72, 33, 69], ⟨148, true, (332077/1000000)⟩⟩, ⟨.polynomial 77, [44, 27, 69], ⟨469, true, (308941/1000000)⟩⟩, ⟨.polynomial 78, [72, 19, 70], ⟨569, true, (78661/250000)⟩⟩, ⟨.polynomial 3, [96, 19, 15, 48, 68], ⟨28, true, (12443/100000)⟩⟩]
def state23 : List Endpoint := [⟨28, true, (12443/100000)⟩, ⟨569, true, (78661/250000)⟩, ⟨469, true, (308941/1000000)⟩, ⟨148, true, (332077/1000000)⟩, ⟨389, true, (363291/1000000)⟩, ⟨139, true, (181241/500000)⟩, ⟨359, true, (385669/1000000)⟩, ⟨349, true, (56781/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 6, [45, 19, 41, 91, 68], ⟨69, true, (123043/500000)⟩⟩, ⟨.polynomial 101, [12, 53, 19, 78, 64], ⟨145, true, (125469/1000000)⟩⟩, ⟨.polynomial 80, [97, 76, 95, 25, 37], ⟨357, true, (166987/1000000)⟩⟩, ⟨.polynomial 81, [81, 4, 80, 36, 29], ⟨589, true, (96119/500000)⟩⟩, ⟨.polynomial 17, [21, 79, 9, 2, 61], ⟨149, true, (25267/200000)⟩⟩, ⟨.polynomial 82, [99, 92, 50, 94, 31], ⟨26, true, (16209/125000)⟩⟩, ⟨.polynomial 83, [95, 39, 93, 28, 32], ⟨268, true, (27027/200000)⟩⟩, ⟨.polynomial 84, [96, 8, 94, 9, 33], ⟨269, true, (42633/200000)⟩⟩]
def state24 : List Endpoint := [⟨269, true, (42633/200000)⟩, ⟨268, true, (27027/200000)⟩, ⟨26, true, (16209/125000)⟩, ⟨149, true, (25267/200000)⟩, ⟨589, true, (96119/500000)⟩, ⟨357, true, (166987/1000000)⟩, ⟨145, true, (125469/1000000)⟩, ⟨69, true, (123043/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 86, [98, 7, 12, 2, 20, 99, 67], ⟨36, true, (3919/31250)⟩⟩, ⟨.polynomial 102, [100, 17, 51, 25, 28, 96, 70], ⟨69, true, (63731/250000)⟩⟩, ⟨.polynomial 103, [27, 96, 86, 23, 53, 21, 72], ⟨347, true, (62573/250000)⟩⟩, ⟨.polynomial 87, [93, 97, 92, 21, 54, 98, 77], ⟨167, true, (51487/500000)⟩⟩, ⟨.polynomial 88, [83, 99, 54, 98, 84, 21, 72], ⟨678, true, (52411/500000)⟩⟩, ⟨.polynomial 26, [31, 94, 89, 47, 57, 95, 45], ⟨346, true, (104789/500000)⟩⟩, ⟨.polynomial 89, [59, 93, 88, 29, 107, 94, 70], ⟨67, true, (51411/500000)⟩⟩, ⟨.polynomial 91, [33, 94, 91, 27, 59, 20, 73], ⟨127, true, (255641/1000000)⟩⟩]
def state25 : List Endpoint := [⟨127, true, (255641/1000000)⟩, ⟨67, true, (51411/500000)⟩, ⟨346, true, (104789/500000)⟩, ⟨678, true, (52411/500000)⟩, ⟨167, true, (51487/500000)⟩, ⟨347, true, (62573/250000)⟩, ⟨69, true, (63731/250000)⟩, ⟨36, true, (3919/31250)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨127, true, (255641/1000000)⟩, ⟨67, true, (51411/500000)⟩, ⟨346, true, (104789/500000)⟩, ⟨678, true, (52411/500000)⟩, ⟨167, true, (51487/500000)⟩, ⟨347, true, (62573/250000)⟩, ⟨69, true, (63731/250000)⟩, ⟨36, true, (3919/31250)⟩, ⟨269, true, (42633/200000)⟩, ⟨268, true, (27027/200000)⟩, ⟨149, true, (25267/200000)⟩, ⟨589, true, (96119/500000)⟩, ⟨357, true, (166987/1000000)⟩, ⟨145, true, (125469/1000000)⟩, ⟨28, true, (12443/100000)⟩, ⟨569, true, (78661/250000)⟩, ⟨148, true, (332077/1000000)⟩, ⟨389, true, (363291/1000000)⟩, ⟨139, true, (181241/500000)⟩, ⟨359, true, (385669/1000000)⟩, ⟨349, true, (56781/125000)⟩, ⟨259, true, (52461/125000)⟩, ⟨245, true, (90669/250000)⟩, ⟨48, true, (66719/200000)⟩, ⟨25, true, (182659/500000)⟩, ⟨134, true, (350817/500000)⟩, ⟨58, true, (140101/200000)⟩, ⟨579, true, (32161/250000)⟩, ⟨468, true, (29519/200000)⟩, ⟨356, true, (41741/250000)⟩, ⟨456, false, (136029/500000)⟩, ⟨457, true, (120147/1000000)⟩, ⟨236, true, (128087/1000000)⟩, ⟨56, false, (239747/500000)⟩, ⟨179, true, (60057/500000)⟩, ⟨145, false, (37469/125000)⟩, ⟨247, true, (35973/125000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 27, 30, 32, 33, 36, 37, 38, 39, 42, 43, 50, 51, 54, 56, 60, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 92, [71, 61, 67, 20, 36, 62, 47], ⟨467, true, (103133/1000000)⟩⟩, ⟨.polynomial 93, [58, 6, 19, 32, 20, 59, 41], ⟨479, true, (58583/500000)⟩⟩, ⟨.polynomial 104, [24, 36, 61, 2, 23, 60, 47], ⟨157, true, (30339/250000)⟩⟩, ⟨.polynomial 94, [25, 57, 72, 1, 74, 30, 33], ⟨279, true, (52001/250000)⟩⟩, ⟨.polynomial 37, [11, 5, 67], ⟨37, true, (32123/100000)⟩⟩, ⟨.polynomial 105, [12, 11, 67], ⟨39, true, (118333/250000)⟩⟩, ⟨.polynomial 39, [81, 7, 62], ⟨56, true, (144411/500000)⟩⟩, ⟨.polynomial 95, [39, 15, 69], ⟨239, true, (108563/250000)⟩⟩]
def state26 : List Endpoint := [⟨239, true, (108563/250000)⟩, ⟨56, true, (144411/500000)⟩, ⟨39, true, (118333/250000)⟩, ⟨37, true, (32123/100000)⟩, ⟨279, true, (52001/250000)⟩, ⟨157, true, (30339/250000)⟩, ⟨479, true, (58583/500000)⟩, ⟨467, true, (103133/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 106, [30, 54, 43], ⟨125, false, (813571/1000000)⟩⟩, ⟨.polynomial 44, [80, 76, 8], ⟨247, true, (289133/1000000)⟩⟩, ⟨.polynomial 107, [78, 10, 7], ⟨125, true, (469997/1000000)⟩⟩, ⟨.polynomial 45, [79, 7, 38], ⟨259, true, (26853/62500)⟩⟩, ⟨.polynomial 46, [79, 21, 15], ⟨278, true, (332957/1000000)⟩⟩, ⟨.polynomial 108, [18, 74, 11], ⟨349, true, (230229/500000)⟩⟩, ⟨.polynomial 48, [78, 77, 18], ⟨137, true, (144487/500000)⟩⟩, ⟨.polynomial 51, [73, 14, 19], ⟨146, true, (299107/1000000)⟩⟩]
def state27 : List Endpoint := [⟨146, true, (299107/1000000)⟩, ⟨137, true, (144487/500000)⟩, ⟨349, true, (230229/500000)⟩, ⟨278, true, (332957/1000000)⟩, ⟨259, true, (26853/62500)⟩, ⟨125, true, (469997/1000000)⟩, ⟨247, true, (289133/1000000)⟩, ⟨125, false, (813571/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 96, [15, 14, 70], ⟨469, true, (313299/1000000)⟩⟩, ⟨.polynomial 53, [20, 71, 70], ⟨689, true, (145411/500000)⟩⟩, ⟨.polynomial 97, [10, 56], ⟨123, true, (85911/500000)⟩⟩, ⟨.polynomial 54, [7, 71], ⟨59, true, (33971/200000)⟩⟩, ⟨.polynomial 58, [33], ⟨134, false, (874531/1000000)⟩⟩, ⟨.polynomial 58, [46], ⟨145, false, (149183/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 51, 15, 29, 96, 40, 79], ⟨169, true, (181799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 35, 98, 18, 97, 41, 80], ⟨179, true, (121593/1000000)⟩⟩]
def state28 : List Endpoint := [⟨179, true, (121593/1000000)⟩, ⟨169, true, (181799/1000000)⟩, ⟨145, false, (149183/500000)⟩, ⟨134, false, (874531/1000000)⟩, ⟨59, true, (33971/200000)⟩, ⟨123, true, (85911/500000)⟩, ⟨689, true, (145411/500000)⟩, ⟨469, true, (313299/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [57, 80, 25, 99, 47, 84, 52], ⟨478, true, (150253/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [74, 7, 31, 98, 75, 5], ⟨56, false, (9493/20000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [75, 8, 32, 99, 105, 98, 18], ⟨236, true, (16151/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [76, 9, 33, 100, 53, 38], ⟨568, true, (10113/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [74, 86, 28, 18, 74], ⟨127, false, (247181/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [75, 87, 29, 19, 10, 8], ⟨137, false, (475023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [75, 13, 38, 101, 76, 40], ⟨146, false, (22277/40000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 29, 27, 21, 103, 97, 48], ⟨378, true, (91081/500000)⟩⟩]
def state29 : List Endpoint := [⟨378, true, (91081/500000)⟩, ⟨146, false, (22277/40000)⟩, ⟨137, false, (475023/1000000)⟩, ⟨127, false, (247181/500000)⟩, ⟨568, true, (10113/40000)⟩, ⟨236, true, (16151/125000)⟩, ⟨56, false, (9493/20000)⟩, ⟨478, true, (150253/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [74, 14, 40, 41, 54, 92, 91], ⟨456, true, (91239/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,8, true⟩, [75, 86, 29, 20, 47, 82], ⟨78, false, (35143/62500)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 4,5, false⟩, [76, 87, 30, 21, 56, 94, 93], ⟨457, true, (121613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [14, 19, 99, 37, 72, 13], ⟨456, false, (27163/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [76, 33, 21, 48, 115, 60, 114], ⟨27, true, (182781/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 41, 100, 101, 102, 49], ⟨356, true, (42141/250000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 42, 101, 102, 104, 54, 13], ⟨468, true, (30203/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 43, 38, 97, 98, 96, 54], ⟨579, true, (130011/1000000)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (130011/1000000)⟩, ⟨468, true, (30203/200000)⟩, ⟨356, true, (42141/250000)⟩, ⟨27, true, (182781/1000000)⟩, ⟨456, false, (27163/100000)⟩, ⟨457, true, (121613/1000000)⟩, ⟨78, false, (35143/62500)⟩, ⟨456, true, (91239/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨579, true, (130011/1000000)⟩, ⟨468, true, (30203/200000)⟩, ⟨356, true, (42141/250000)⟩, ⟨27, true, (182781/1000000)⟩, ⟨456, false, (27163/100000)⟩, ⟨457, true, (121613/1000000)⟩, ⟨78, false, (35143/62500)⟩, ⟨456, true, (91239/500000)⟩, ⟨378, true, (91081/500000)⟩, ⟨127, false, (247181/500000)⟩, ⟨568, true, (10113/40000)⟩, ⟨236, true, (16151/125000)⟩, ⟨56, false, (9493/20000)⟩, ⟨478, true, (150253/1000000)⟩, ⟨179, true, (121593/1000000)⟩, ⟨169, true, (181799/1000000)⟩, ⟨145, false, (149183/500000)⟩, ⟨689, true, (145411/500000)⟩, ⟨469, true, (313299/1000000)⟩, ⟨137, true, (144487/500000)⟩, ⟨349, true, (230229/500000)⟩, ⟨125, true, (469997/1000000)⟩, ⟨247, true, (289133/1000000)⟩, ⟨125, false, (813571/1000000)⟩, ⟨56, true, (144411/500000)⟩, ⟨39, true, (118333/250000)⟩, ⟨279, true, (52001/250000)⟩, ⟨467, true, (103133/1000000)⟩, ⟨67, true, (51411/500000)⟩, ⟨346, true, (104789/500000)⟩, ⟨678, true, (52411/500000)⟩, ⟨167, true, (51487/500000)⟩, ⟨69, true, (63731/250000)⟩, ⟨269, true, (42633/200000)⟩, ⟨268, true, (27027/200000)⟩, ⟨149, true, (25267/200000)⟩, ⟨357, true, (166987/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 26, 29, 30, 31, 33, 34, 36, 39, 41, 42, 43, 44, 46, 48, 49, 50, 52, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 60, [56, 30], ⟨58, true, (22021/31250)⟩⟩, ⟨.polynomial 61, [29, 55], ⟨89, true, (43917/62500)⟩⟩, ⟨.polynomial 62, [69, 33], ⟨124, true, (87853/125000)⟩⟩, ⟨.polynomial 63, [66, 30], ⟨134, true, (702983/1000000)⟩⟩, ⟨.polynomial 64, [7, 79, 72], ⟨25, true, (368781/1000000)⟩⟩, ⟨.polynomial 66, [81, 78, 6], ⟨48, true, (67403/200000)⟩⟩, ⟨.polynomial 99, [17, 75, 8], ⟨235, true, (97693/250000)⟩⟩, ⟨.polynomial 68, [18, 40, 69], ⟨239, true, (435373/1000000)⟩⟩]
def state31 : List Endpoint := [⟨239, true, (435373/1000000)⟩, ⟨235, true, (97693/250000)⟩, ⟨48, true, (67403/200000)⟩, ⟨25, true, (368781/1000000)⟩, ⟨134, true, (702983/1000000)⟩, ⟨124, true, (87853/125000)⟩, ⟨89, true, (43917/62500)⟩, ⟨58, true, (22021/31250)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 69, [79, 77, 15], ⟨245, true, (184239/500000)⟩⟩, ⟨.polynomial 71, [78, 43, 19], ⟨258, true, (1503/3125)⟩⟩, ⟨.polynomial 100, [78, 36, 10], ⟨259, true, (86203/200000)⟩⟩, ⟨.polynomial 73, [47, 72, 11], ⟨359, true, (194999/500000)⟩⟩, ⟨.polynomial 74, [76, 74, 27], ⟨139, true, (367799/1000000)⟩⟩, ⟨.polynomial 75, [21, 74, 66], ⟨389, true, (184081/500000)⟩⟩, ⟨.polynomial 76, [72, 27, 69], ⟨148, true, (336253/1000000)⟩⟩, ⟨.polynomial 78, [71, 15, 69], ⟨569, true, (316011/1000000)⟩⟩]
def state32 : List Endpoint := [⟨569, true, (316011/1000000)⟩, ⟨148, true, (336253/1000000)⟩, ⟨389, true, (184081/500000)⟩, ⟨139, true, (367799/1000000)⟩, ⟨359, true, (194999/500000)⟩, ⟨259, true, (86203/200000)⟩, ⟨258, true, (1503/3125)⟩, ⟨245, true, (184239/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 101, [7, 51, 13, 75, 61], ⟨145, true, (31921/250000)⟩⟩, ⟨.polynomial 80, [94, 73, 92, 19, 29], ⟨357, true, (33801/200000)⟩⟩, ⟨.polynomial 81, [78, 2, 77, 28, 22], ⟨589, true, (48689/250000)⟩⟩, ⟨.polynomial 17, [15, 76, 6, 2, 59], ⟨149, true, (128169/1000000)⟩⟩, ⟨.polynomial 82, [96, 89, 44, 91, 24], ⟨26, true, (130727/1000000)⟩⟩, ⟨.polynomial 109, [92, 23, 90, 50, 25], ⟨236, true, (129467/1000000)⟩⟩, ⟨.polynomial 83, [93, 32, 91, 23, 26], ⟨268, true, (27653/200000)⟩⟩, ⟨.polynomial 84, [94, 7, 92, 41, 27], ⟨269, true, (215461/1000000)⟩⟩]
def state33 : List Endpoint := [⟨269, true, (215461/1000000)⟩, ⟨268, true, (27653/200000)⟩, ⟨236, true, (129467/1000000)⟩, ⟨26, true, (130727/1000000)⟩, ⟨149, true, (128169/1000000)⟩, ⟨589, true, (48689/250000)⟩, ⟨357, true, (33801/200000)⟩, ⟨145, true, (31921/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 86, [96, 56, 10, 3, 16, 97, 66], ⟨36, true, (64077/500000)⟩⟩, ⟨.polynomial 102, [98, 14, 42, 20, 23, 94, 69], ⟨69, true, (259579/1000000)⟩⟩, ⟨.polynomial 103, [22, 94, 84, 19, 45, 17, 49], ⟨347, true, (63977/250000)⟩⟩, ⟨.polynomial 87, [91, 95, 90, 48, 46, 96, 75], ⟨167, true, (4209/40000)⟩⟩, ⟨.polynomial 88, [81, 97, 45, 96, 82, 18, 71], ⟨678, true, (106807/1000000)⟩⟩, ⟨.polynomial 26, [26, 92, 87, 7, 51, 93, 38], ⟨346, true, (210963/1000000)⟩⟩, ⟨.polynomial 89, [54, 91, 86, 55, 105, 92, 69], ⟨67, true, (52809/500000)⟩⟩, ⟨.polynomial 91, [28, 92, 89, 23, 53, 18, 72], ⟨127, true, (32373/125000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (32373/125000)⟩, ⟨67, true, (52809/500000)⟩, ⟨346, true, (210963/1000000)⟩, ⟨678, true, (106807/1000000)⟩, ⟨167, true, (4209/40000)⟩, ⟨347, true, (63977/250000)⟩, ⟨69, true, (259579/1000000)⟩, ⟨36, true, (64077/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨127, true, (32373/125000)⟩, ⟨67, true, (52809/500000)⟩, ⟨346, true, (210963/1000000)⟩, ⟨678, true, (106807/1000000)⟩, ⟨167, true, (4209/40000)⟩, ⟨347, true, (63977/250000)⟩, ⟨69, true, (259579/1000000)⟩, ⟨36, true, (64077/500000)⟩, ⟨269, true, (215461/1000000)⟩, ⟨268, true, (27653/200000)⟩, ⟨236, true, (129467/1000000)⟩, ⟨149, true, (128169/1000000)⟩, ⟨589, true, (48689/250000)⟩, ⟨357, true, (33801/200000)⟩, ⟨145, true, (31921/250000)⟩, ⟨569, true, (316011/1000000)⟩, ⟨148, true, (336253/1000000)⟩, ⟨389, true, (184081/500000)⟩, ⟨139, true, (367799/1000000)⟩, ⟨359, true, (194999/500000)⟩, ⟨259, true, (86203/200000)⟩, ⟨245, true, (184239/500000)⟩, ⟨48, true, (67403/200000)⟩, ⟨25, true, (368781/1000000)⟩, ⟨134, true, (702983/1000000)⟩, ⟨58, true, (22021/31250)⟩, ⟨579, true, (130011/1000000)⟩, ⟨468, true, (30203/200000)⟩, ⟨356, true, (42141/250000)⟩, ⟨456, false, (27163/100000)⟩, ⟨457, true, (121613/1000000)⟩, ⟨78, false, (35143/62500)⟩, ⟨56, false, (9493/20000)⟩, ⟨179, true, (121593/1000000)⟩, ⟨145, false, (149183/500000)⟩, ⟨349, true, (230229/500000)⟩, ⟨247, true, (289133/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 28, 31, 32, 33, 34, 36, 37, 38, 44, 46, 48, 52, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 92, [71, 61, 67, 35, 36, 62, 47], ⟨467, true, (52033/500000)⟩⟩, ⟨.polynomial 93, [58, 6, 19, 31, 20, 59, 41], ⟨479, true, (23913/200000)⟩⟩, ⟨.polynomial 104, [23, 35, 61, 2, 22, 60, 47], ⟨157, true, (124329/1000000)⟩⟩, ⟨.polynomial 94, [24, 57, 72, 1, 74, 29, 32], ⟨279, true, (211607/1000000)⟩⟩, ⟨.polynomial 37, [11, 5, 67], ⟨37, true, (81693/250000)⟩⟩, ⟨.polynomial 105, [12, 11, 67], ⟨39, true, (480733/1000000)⟩⟩, ⟨.polynomial 39, [81, 7, 62], ⟨56, true, (145809/500000)⟩⟩, ⟨.polynomial 110, [17, 74, 70], ⟨237, true, (315467/1000000)⟩⟩]
def state35 : List Endpoint := [⟨237, true, (315467/1000000)⟩, ⟨56, true, (145809/500000)⟩, ⟨39, true, (480733/1000000)⟩, ⟨37, true, (81693/250000)⟩, ⟨279, true, (211607/1000000)⟩, ⟨157, true, (124329/1000000)⟩, ⟨479, true, (23913/200000)⟩, ⟨467, true, (52033/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 95, [18, 16, 70], ⟨239, true, (54741/125000)⟩⟩, ⟨.polynomial 106, [30, 55, 43], ⟨125, false, (806383/1000000)⟩⟩, ⟨.polynomial 44, [81, 77, 9], ⟨247, true, (145033/500000)⟩⟩, ⟨.polynomial 107, [79, 11, 8], ⟨125, true, (476313/1000000)⟩⟩, ⟨.polynomial 45, [80, 8, 38], ⟨259, true, (217309/500000)⟩⟩, ⟨.polynomial 108, [18, 74, 11], ⟨349, true, (468473/1000000)⟩⟩, ⟨.polynomial 48, [78, 77, 18], ⟨137, true, (11649/40000)⟩⟩, ⟨.polynomial 51, [73, 14, 19], ⟨146, true, (302291/1000000)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (302291/1000000)⟩, ⟨137, true, (11649/40000)⟩, ⟨349, true, (468473/1000000)⟩, ⟨259, true, (217309/500000)⟩, ⟨125, true, (476313/1000000)⟩, ⟨247, true, (145033/500000)⟩, ⟨125, false, (806383/1000000)⟩, ⟨239, true, (54741/125000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 96, [15, 14, 70], ⟨469, true, (316631/1000000)⟩⟩, ⟨.polynomial 53, [20, 71, 70], ⟨689, true, (292807/1000000)⟩⟩, ⟨.polynomial 97, [9, 56], ⟨123, true, (173277/1000000)⟩⟩, ⟨.polynomial 54, [6, 71], ⟨59, true, (8591/50000)⟩⟩, ⟨.polynomial 58, [34], ⟨134, false, (218079/250000)⟩⟩, ⟨.polynomial 58, [45], ⟨145, false, (297017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [73, 50, 15, 29, 96, 40, 79], ⟨169, true, (46107/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [74, 36, 98, 18, 97, 41, 80], ⟨179, true, (122157/1000000)⟩⟩]
def state37 : List Endpoint := [⟨179, true, (122157/1000000)⟩, ⟨169, true, (46107/250000)⟩, ⟨145, false, (297017/1000000)⟩, ⟨134, false, (218079/250000)⟩, ⟨59, true, (8591/50000)⟩, ⟨123, true, (173277/1000000)⟩, ⟨689, true, (292807/1000000)⟩, ⟨469, true, (316631/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [56, 80, 25, 99, 46, 84, 51], ⟨478, true, (152177/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [56, 28, 98, 26, 104, 17, 97], ⟨236, true, (25959/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [75, 8, 32, 99, 76, 6], ⟨56, false, (472457/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [76, 9, 33, 100, 52, 39], ⟨568, true, (256071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [74, 86, 28, 17, 74], ⟨127, false, (493429/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [75, 87, 29, 18, 10, 8], ⟨137, false, (472691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [75, 13, 38, 101, 76, 41], ⟨146, false, (277217/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [76, 29, 27, 20, 103, 97, 48], ⟨378, true, (184061/1000000)⟩⟩]
def state38 : List Endpoint := [⟨378, true, (184061/1000000)⟩, ⟨146, false, (277217/500000)⟩, ⟨137, false, (472691/1000000)⟩, ⟨127, false, (493429/1000000)⟩, ⟨568, true, (256071/1000000)⟩, ⟨56, false, (472457/1000000)⟩, ⟨236, true, (25959/200000)⟩, ⟨478, true, (152177/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [74, 14, 40, 41, 53, 92, 91], ⟨456, true, (185027/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [12, 17, 97, 35, 70, 11], ⟨456, false, (54241/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [74, 31, 19, 47, 113, 57, 112], ⟨27, true, (184631/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 39, 98, 99, 100, 48], ⟨356, true, (2653/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 40, 99, 100, 102, 52, 11], ⟨468, true, (152501/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 41, 36, 95, 96, 94, 52], ⟨579, true, (130407/1000000)⟩⟩, ⟨.polynomial 60, [94, 41], ⟨58, true, (706657/1000000)⟩⟩, ⟨.polynomial 61, [40, 93], ⟨89, true, (176367/250000)⟩⟩]
def state39 : List Endpoint := [⟨89, true, (176367/250000)⟩, ⟨58, true, (706657/1000000)⟩, ⟨579, true, (130407/1000000)⟩, ⟨468, true, (152501/1000000)⟩, ⟨356, true, (2653/15625)⟩, ⟨27, true, (184631/1000000)⟩, ⟨456, false, (54241/200000)⟩, ⟨456, true, (185027/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨89, true, (176367/250000)⟩, ⟨58, true, (706657/1000000)⟩, ⟨579, true, (130407/1000000)⟩, ⟨468, true, (152501/1000000)⟩, ⟨356, true, (2653/15625)⟩, ⟨27, true, (184631/1000000)⟩, ⟨456, false, (54241/200000)⟩, ⟨456, true, (185027/1000000)⟩, ⟨378, true, (184061/1000000)⟩, ⟨127, false, (493429/1000000)⟩, ⟨568, true, (256071/1000000)⟩, ⟨56, false, (472457/1000000)⟩, ⟨236, true, (25959/200000)⟩, ⟨478, true, (152177/1000000)⟩, ⟨179, true, (122157/1000000)⟩, ⟨169, true, (46107/250000)⟩, ⟨145, false, (297017/1000000)⟩, ⟨689, true, (292807/1000000)⟩, ⟨469, true, (316631/1000000)⟩, ⟨137, true, (11649/40000)⟩, ⟨349, true, (468473/1000000)⟩, ⟨125, true, (476313/1000000)⟩, ⟨247, true, (145033/500000)⟩, ⟨125, false, (806383/1000000)⟩, ⟨56, true, (145809/500000)⟩, ⟨39, true, (480733/1000000)⟩, ⟨279, true, (211607/1000000)⟩, ⟨467, true, (52033/500000)⟩, ⟨346, true, (210963/1000000)⟩, ⟨167, true, (4209/40000)⟩, ⟨69, true, (259579/1000000)⟩, ⟨269, true, (215461/1000000)⟩, ⟨268, true, (27653/200000)⟩, ⟨149, true, (128169/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 26, 28, 29, 30, 33, 34, 36, 39, 42, 44, 46, 48, 49, 51, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 62, [64, 29], ⟨124, true, (28203/40000)⟩⟩, ⟨.polynomial 63, [61, 28], ⟨134, true, (175979/250000)⟩⟩, ⟨.polynomial 64, [7, 74, 67], ⟨25, true, (370631/1000000)⟩⟩, ⟨.polynomial 66, [76, 73, 6], ⟨48, true, (338501/1000000)⟩⟩, ⟨.polynomial 99, [16, 70, 8], ⟨235, true, (392587/1000000)⟩⟩, ⟨.polynomial 68, [17, 36, 64], ⟨239, true, (27391/62500)⟩⟩, ⟨.polynomial 69, [74, 72, 13], ⟨245, true, (371027/1000000)⟩⟩, ⟨.polynomial 71, [73, 39, 17], ⟨258, true, (60917/125000)⟩⟩]
def state40 : List Endpoint := [⟨258, true, (60917/125000)⟩, ⟨245, true, (371027/1000000)⟩, ⟨239, true, (27391/62500)⟩, ⟨235, true, (392587/1000000)⟩, ⟨48, true, (338501/1000000)⟩, ⟨25, true, (370631/1000000)⟩, ⟨134, true, (175979/250000)⟩, ⟨124, true, (28203/40000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 100, [73, 34, 10], ⟨259, true, (217507/500000)⟩⟩, ⟨.polynomial 74, [70, 68, 24], ⟨139, true, (92607/250000)⟩⟩, ⟨.polynomial 75, [18, 68, 60], ⟨389, true, (370061/1000000)⟩⟩, ⟨.polynomial 76, [66, 24, 63], ⟨148, true, (338177/1000000)⟩⟩, ⟨.polynomial 78, [65, 14, 63], ⟨569, true, (316407/1000000)⟩⟩, ⟨.polynomial 101, [6, 46, 12, 69, 55], ⟨145, true, (64533/500000)⟩⟩, ⟨.polynomial 80, [88, 67, 86, 18, 25], ⟨357, true, (170031/1000000)⟩⟩, ⟨.polynomial 81, [72, 2, 71, 25, 21], ⟨589, true, (19631/100000)⟩⟩]
def state41 : List Endpoint := [⟨589, true, (19631/100000)⟩, ⟨357, true, (170031/1000000)⟩, ⟨145, true, (64533/500000)⟩, ⟨569, true, (316407/1000000)⟩, ⟨148, true, (338177/1000000)⟩, ⟨389, true, (370061/1000000)⟩, ⟨139, true, (92607/250000)⟩, ⟨259, true, (217507/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 17, [14, 70, 6, 2, 53], ⟨149, true, (25847/200000)⟩⟩, ⟨.polynomial 82, [90, 83, 41, 85, 23], ⟨26, true, (13189/100000)⟩⟩, ⟨.polynomial 109, [86, 22, 84, 46, 24], ⟨236, true, (65283/500000)⟩⟩, ⟨.polynomial 83, [87, 29, 85, 22, 25], ⟨268, true, (28021/200000)⟩⟩, ⟨.polynomial 84, [88, 7, 86, 38, 26], ⟨269, true, (217077/1000000)⟩⟩, ⟨.polynomial 86, [90, 51, 10, 3, 15, 91, 60], ⟨36, true, (2027/15625)⟩⟩, ⟨.polynomial 102, [92, 13, 39, 19, 22, 88, 63], ⟨69, true, (52381/200000)⟩⟩, ⟨.polynomial 103, [21, 88, 78, 18, 42, 16, 46], ⟨347, true, (52091/200000)⟩⟩]
def state42 : List Endpoint := [⟨347, true, (52091/200000)⟩, ⟨69, true, (52381/200000)⟩, ⟨36, true, (2027/15625)⟩, ⟨269, true, (217077/1000000)⟩, ⟨268, true, (28021/200000)⟩, ⟨236, true, (65283/500000)⟩, ⟨26, true, (13189/100000)⟩, ⟨149, true, (25847/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 87, [85, 89, 84, 45, 43, 90, 69], ⟨167, true, (106283/1000000)⟩⟩, ⟨.polynomial 111, [80, 16, 39, 18, 8, 90, 48], ⟨479, true, (379/3125)⟩⟩, ⟨.polynomial 88, [76, 92, 43, 91, 77, 18, 66], ⟨678, true, (337/3125)⟩⟩, ⟨.polynomial 26, [26, 87, 82, 8, 49, 88, 36], ⟨346, true, (212169/1000000)⟩⟩, ⟨.polynomial 89, [52, 86, 81, 53, 100, 87, 64], ⟨67, true, (106877/1000000)⟩⟩, ⟨.polynomial 91, [28, 87, 84, 23, 51, 19, 67], ⟨127, true, (260917/1000000)⟩⟩, ⟨.polynomial 92, [98, 88, 94, 50, 52, 89, 74], ⟨467, true, (105171/1000000)⟩⟩, ⟨.polynomial 104, [24, 45, 87, 1, 22, 86, 73], ⟨157, true, (125551/1000000)⟩⟩]
def state43 : List Endpoint := [⟨157, true, (125551/1000000)⟩, ⟨467, true, (105171/1000000)⟩, ⟨127, true, (260917/1000000)⟩, ⟨67, true, (106877/1000000)⟩, ⟨346, true, (212169/1000000)⟩, ⟨678, true, (337/3125)⟩, ⟨479, true, (379/3125)⟩, ⟨167, true, (106283/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨157, true, (125551/1000000)⟩, ⟨467, true, (105171/1000000)⟩, ⟨127, true, (260917/1000000)⟩, ⟨67, true, (106877/1000000)⟩, ⟨346, true, (212169/1000000)⟩, ⟨678, true, (337/3125)⟩, ⟨479, true, (379/3125)⟩, ⟨167, true, (106283/1000000)⟩, ⟨347, true, (52091/200000)⟩, ⟨69, true, (52381/200000)⟩, ⟨36, true, (2027/15625)⟩, ⟨269, true, (217077/1000000)⟩, ⟨268, true, (28021/200000)⟩, ⟨236, true, (65283/500000)⟩, ⟨149, true, (25847/200000)⟩, ⟨589, true, (19631/100000)⟩, ⟨357, true, (170031/1000000)⟩, ⟨145, true, (64533/500000)⟩, ⟨569, true, (316407/1000000)⟩, ⟨148, true, (338177/1000000)⟩, ⟨389, true, (370061/1000000)⟩, ⟨139, true, (92607/250000)⟩, ⟨245, true, (371027/1000000)⟩, ⟨48, true, (338501/1000000)⟩, ⟨25, true, (370631/1000000)⟩, ⟨134, true, (175979/250000)⟩, ⟨58, true, (706657/1000000)⟩, ⟨579, true, (130407/1000000)⟩, ⟨468, true, (152501/1000000)⟩, ⟨356, true, (2653/15625)⟩, ⟨456, false, (54241/200000)⟩, ⟨56, false, (472457/1000000)⟩, ⟨145, false, (297017/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 28, 29, 30, 33, 34, 35, 36, 38, 43, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 94, [22, 50, 65, 6, 67, 27, 30], ⟨279, true, (213537/1000000)⟩⟩, ⟨.polynomial 37, [11, 4, 60], ⟨37, true, (65921/200000)⟩⟩, ⟨.polynomial 105, [12, 11, 60], ⟨39, true, (484633/1000000)⟩⟩, ⟨.polynomial 39, [74, 6, 55], ⟨56, true, (292877/1000000)⟩⟩, ⟨.polynomial 95, [17, 15, 62], ⟨239, true, (440643/1000000)⟩⟩, ⟨.polynomial 106, [27, 47, 37], ⟨125, false, (160497/200000)⟩⟩, ⟨.polynomial 44, [73, 69, 7], ⟨247, true, (291171/1000000)⟩⟩, ⟨.polynomial 107, [71, 9, 7], ⟨125, true, (119867/250000)⟩⟩]
def state44 : List Endpoint := [⟨125, true, (119867/250000)⟩, ⟨247, true, (291171/1000000)⟩, ⟨125, false, (160497/200000)⟩, ⟨239, true, (440643/1000000)⟩, ⟨56, true, (292877/1000000)⟩, ⟨39, true, (484633/1000000)⟩, ⟨37, true, (65921/200000)⟩, ⟨279, true, (213537/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 45, [72, 7, 35], ⟨259, true, (27309/62500)⟩⟩, ⟨.polynomial 108, [17, 66, 15], ⟨349, true, (94947/200000)⟩⟩, ⟨.polynomial 48, [70, 69, 17], ⟨137, true, (292283/1000000)⟩⟩, ⟨.polynomial 51, [65, 12, 18], ⟨146, true, (152227/500000)⟩⟩, ⟨.polynomial 96, [13, 18, 62], ⟨469, true, (319451/1000000)⟩⟩, ⟨.polynomial 53, [18, 63, 62], ⟨689, true, (3673/12500)⟩⟩, ⟨.polynomial 97, [9, 48], ⟨123, true, (174351/1000000)⟩⟩, ⟨.polynomial 54, [6, 63], ⟨59, true, (172739/1000000)⟩⟩]
def state45 : List Endpoint := [⟨59, true, (172739/1000000)⟩, ⟨123, true, (174351/1000000)⟩, ⟨689, true, (3673/12500)⟩, ⟨469, true, (319451/1000000)⟩, ⟨146, true, (152227/500000)⟩, ⟨137, true, (292283/1000000)⟩, ⟨349, true, (94947/200000)⟩, ⟨259, true, (27309/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 58, [33], ⟨134, false, (435467/500000)⟩⟩, ⟨.polynomial 58, [42], ⟨145, false, (74021/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [65, 47, 14, 28, 88, 39, 71], ⟨169, true, (185701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [66, 35, 90, 17, 89, 40, 72], ⟨179, true, (30609/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [51, 72, 23, 91, 43, 76, 48], ⟨478, true, (153037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [66, 7, 30, 90, 67, 5], ⟨56, false, (235663/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [67, 8, 31, 91, 48, 37], ⟨568, true, (64433/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [65, 77, 25, 16, 65], ⟨127, false, (123081/250000)⟩⟩]
def state46 : List Endpoint := [⟨127, false, (123081/250000)⟩, ⟨568, true, (64433/250000)⟩, ⟨56, false, (235663/500000)⟩, ⟨478, true, (153037/1000000)⟩, ⟨179, true, (30609/250000)⟩, ⟨169, true, (185701/1000000)⟩, ⟨145, false, (74021/250000)⟩, ⟨134, false, (435467/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [66, 78, 26, 17, 9, 7], ⟨137, false, (470701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [66, 12, 36, 92, 67, 39], ⟨146, false, (110541/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [67, 32, 25, 19, 94, 88, 46], ⟨378, true, (185039/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [65, 13, 38, 39, 49, 83, 82], ⟨456, true, (186207/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 16, 88, 32, 61, 10], ⟨456, false, (27091/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [65, 29, 18, 45, 104, 53, 103], ⟨27, true, (185581/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 37, 89, 90, 91, 46], ⟨356, true, (170713/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 38, 90, 91, 93, 50, 10], ⟨468, true, (153303/1000000)⟩⟩]
def state47 : List Endpoint := [⟨468, true, (153303/1000000)⟩, ⟨356, true, (170713/1000000)⟩, ⟨27, true, (185581/1000000)⟩, ⟨456, false, (27091/100000)⟩, ⟨456, true, (186207/1000000)⟩, ⟨378, true, (185039/1000000)⟩, ⟨146, false, (110541/200000)⟩, ⟨137, false, (470701/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 39, 33, 86, 87, 85, 50], ⟨579, true, (130591/1000000)⟩⟩, ⟨.polynomial 60, [85, 38], ⟨58, true, (70769/100000)⟩⟩, ⟨.polynomial 61, [37, 84], ⟨89, true, (706727/1000000)⟩⟩, ⟨.polynomial 62, [98, 42], ⟨124, true, (706133/1000000)⟩⟩, ⟨.polynomial 63, [95, 37], ⟨134, true, (705021/1000000)⟩⟩, ⟨.polynomial 64, [7, 108, 101], ⟨25, true, (371581/1000000)⟩⟩, ⟨.polynomial 66, [110, 107, 6], ⟨48, true, (339303/1000000)⟩⟩, ⟨.polynomial 99, [52, 104, 8], ⟨235, true, (394279/1000000)⟩⟩]
def state48 : List Endpoint := [⟨235, true, (394279/1000000)⟩, ⟨48, true, (339303/1000000)⟩, ⟨25, true, (371581/1000000)⟩, ⟨134, true, (705021/1000000)⟩, ⟨124, true, (706133/1000000)⟩, ⟨89, true, (706727/1000000)⟩, ⟨58, true, (70769/100000)⟩, ⟨579, true, (130591/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨235, true, (394279/1000000)⟩, ⟨48, true, (339303/1000000)⟩, ⟨25, true, (371581/1000000)⟩, ⟨134, true, (705021/1000000)⟩, ⟨124, true, (706133/1000000)⟩, ⟨89, true, (706727/1000000)⟩, ⟨58, true, (70769/100000)⟩, ⟨579, true, (130591/1000000)⟩, ⟨468, true, (153303/1000000)⟩, ⟨356, true, (170713/1000000)⟩, ⟨456, false, (27091/100000)⟩, ⟨456, true, (186207/1000000)⟩, ⟨378, true, (185039/1000000)⟩, ⟨127, false, (123081/250000)⟩, ⟨568, true, (64433/250000)⟩, ⟨56, false, (235663/500000)⟩, ⟨478, true, (153037/1000000)⟩, ⟨179, true, (30609/250000)⟩, ⟨169, true, (185701/1000000)⟩, ⟨145, false, (74021/250000)⟩, ⟨689, true, (3673/12500)⟩, ⟨469, true, (319451/1000000)⟩, ⟨137, true, (292283/1000000)⟩, ⟨349, true, (94947/200000)⟩, ⟨125, true, (119867/250000)⟩, ⟨247, true, (291171/1000000)⟩, ⟨125, false, (160497/200000)⟩, ⟨239, true, (440643/1000000)⟩, ⟨56, true, (292877/1000000)⟩, ⟨39, true, (484633/1000000)⟩, ⟨279, true, (213537/1000000)⟩, ⟨346, true, (212169/1000000)⟩, ⟨69, true, (52381/200000)⟩, ⟨268, true, (28021/200000)⟩, ⟨149, true, (25847/200000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 26, 27, 29, 30, 32, 33, 34, 35, 36, 37, 39, 44, 49, 52, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 69, [69, 67, 11], ⟨245, true, (372207/1000000)⟩⟩, ⟨.polynomial 71, [68, 34, 15], ⟨258, true, (490837/1000000)⟩⟩, ⟨.polynomial 100, [68, 32, 9], ⟨259, true, (54641/125000)⟩⟩, ⟨.polynomial 74, [65, 63, 21], ⟨139, true, (371701/1000000)⟩⟩, ⟨.polynomial 75, [16, 63, 55], ⟨389, true, (371039/1000000)⟩⟩, ⟨.polynomial 76, [61, 21, 58], ⟨148, true, (339037/1000000)⟩⟩, ⟨.polynomial 78, [60, 13, 58], ⟨569, true, (316591/1000000)⟩⟩, ⟨.polynomial 101, [6, 41, 11, 64, 50], ⟨145, true, (32451/250000)⟩⟩]
def state49 : List Endpoint := [⟨145, true, (32451/250000)⟩, ⟨569, true, (316591/1000000)⟩, ⟨148, true, (339037/1000000)⟩, ⟨389, true, (371039/1000000)⟩, ⟨139, true, (371701/1000000)⟩, ⟨259, true, (54641/125000)⟩, ⟨258, true, (490837/1000000)⟩, ⟨245, true, (372207/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 80, [83, 62, 81, 17, 23], ⟨357, true, (170621/1000000)⟩⟩, ⟨.polynomial 81, [67, 2, 66, 23, 19], ⟨589, true, (197157/1000000)⟩⟩, ⟨.polynomial 17, [13, 65, 6, 2, 48], ⟨149, true, (32463/250000)⟩⟩, ⟨.polynomial 82, [85, 78, 39, 80, 21], ⟨26, true, (66233/500000)⟩⟩, ⟨.polynomial 109, [81, 21, 79, 43, 22], ⟨236, true, (65719/500000)⟩⟩, ⟨.polynomial 83, [82, 27, 80, 21, 23], ⟨268, true, (141103/1000000)⟩⟩, ⟨.polynomial 84, [83, 7, 81, 35, 24], ⟨269, true, (43669/200000)⟩⟩, ⟨.polynomial 86, [85, 47, 10, 3, 42, 86, 55], ⟨36, true, (130619/1000000)⟩⟩]
def state50 : List Endpoint := [⟨36, true, (130619/1000000)⟩, ⟨269, true, (43669/200000)⟩, ⟨268, true, (141103/1000000)⟩, ⟨236, true, (65719/500000)⟩, ⟨26, true, (66233/500000)⟩, ⟨149, true, (32463/250000)⟩, ⟨589, true, (197157/1000000)⟩, ⟨357, true, (170621/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 102, [87, 13, 36, 18, 21, 83, 58], ⟨69, true, (32887/125000)⟩⟩, ⟨.polynomial 103, [20, 83, 73, 17, 39, 16, 43], ⟨347, true, (65741/250000)⟩⟩, ⟨.polynomial 87, [80, 84, 79, 42, 40, 85, 64], ⟨167, true, (106803/1000000)⟩⟩, ⟨.polynomial 111, [75, 16, 36, 18, 8, 85, 45], ⟨479, true, (24499/200000)⟩⟩, ⟨.polynomial 88, [71, 87, 40, 86, 72, 18, 61], ⟨678, true, (271/2500)⟩⟩, ⟨.polynomial 26, [25, 82, 77, 8, 46, 83, 34], ⟨346, true, (213219/1000000)⟩⟩, ⟨.polynomial 89, [50, 81, 76, 51, 95, 82, 59], ⟨67, true, (53757/500000)⟩⟩, ⟨.polynomial 91, [27, 82, 79, 50, 48, 19, 62], ⟨127, true, (13113/50000)⟩⟩]
def state51 : List Endpoint := [⟨127, true, (13113/50000)⟩, ⟨67, true, (53757/500000)⟩, ⟨346, true, (213219/1000000)⟩, ⟨678, true, (271/2500)⟩, ⟨479, true, (24499/200000)⟩, ⟨167, true, (106803/1000000)⟩, ⟨347, true, (65741/250000)⟩, ⟨69, true, (32887/125000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 92, [93, 83, 89, 47, 49, 84, 69], ⟨467, true, (106081/1000000)⟩⟩, ⟨.polynomial 104, [24, 42, 82, 1, 22, 81, 68], ⟨157, true, (126201/1000000)⟩⟩, ⟨.polynomial 94, [25, 78, 93, 6, 95, 33, 36], ⟨279, true, (42931/200000)⟩⟩, ⟨.polynomial 37, [11, 4, 88], ⟨37, true, (331133/1000000)⟩⟩, ⟨.polynomial 105, [12, 11, 88], ⟨39, true, (97343/200000)⟩⟩, ⟨.polynomial 39, [102, 6, 83], ⟨56, true, (146757/500000)⟩⟩, ⟨.polynomial 95, [17, 15, 90], ⟨239, true, (442783/1000000)⟩⟩, ⟨.polynomial 106, [30, 75, 50], ⟨125, false, (200093/250000)⟩⟩]
def state52 : List Endpoint := [⟨125, false, (200093/250000)⟩, ⟨239, true, (442783/1000000)⟩, ⟨56, true, (146757/500000)⟩, ⟨39, true, (97343/200000)⟩, ⟨37, true, (331133/1000000)⟩, ⟨279, true, (42931/200000)⟩, ⟨157, true, (126201/1000000)⟩, ⟨467, true, (106081/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 44, [101, 97, 7], ⟨247, true, (292081/1000000)⟩⟩, ⟨.polynomial 107, [99, 9, 7], ⟨125, true, (481461/1000000)⟩⟩, ⟨.polynomial 45, [100, 7, 41], ⟨259, true, (219123/500000)⟩⟩, ⟨.polynomial 108, [17, 94, 15], ⟨349, true, (478459/1000000)⟩⟩, ⟨.polynomial 48, [98, 97, 17], ⟨137, true, (292803/1000000)⟩⟩, ⟨.polynomial 51, [93, 12, 18], ⟨146, true, (76471/250000)⟩⟩, ⟨.polynomial 96, [13, 18, 90], ⟨469, true, (40197/125000)⟩⟩, ⟨.polynomial 53, [18, 91, 90], ⟨689, true, (184/625)⟩⟩]
def state53 : List Endpoint := [⟨689, true, (184/625)⟩, ⟨469, true, (40197/125000)⟩, ⟨146, true, (76471/250000)⟩, ⟨137, true, (292803/1000000)⟩, ⟨349, true, (478459/1000000)⟩, ⟨259, true, (219123/500000)⟩, ⟨125, true, (481461/1000000)⟩, ⟨247, true, (292081/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨689, true, (184/625)⟩, ⟨469, true, (40197/125000)⟩, ⟨146, true, (76471/250000)⟩, ⟨137, true, (292803/1000000)⟩, ⟨349, true, (478459/1000000)⟩, ⟨259, true, (219123/500000)⟩, ⟨125, true, (481461/1000000)⟩, ⟨247, true, (292081/1000000)⟩, ⟨125, false, (200093/250000)⟩, ⟨239, true, (442783/1000000)⟩, ⟨56, true, (146757/500000)⟩, ⟨39, true, (97343/200000)⟩, ⟨37, true, (331133/1000000)⟩, ⟨279, true, (42931/200000)⟩, ⟨157, true, (126201/1000000)⟩, ⟨467, true, (106081/1000000)⟩, ⟨127, true, (13113/50000)⟩, ⟨67, true, (53757/500000)⟩, ⟨346, true, (213219/1000000)⟩, ⟨678, true, (271/2500)⟩, ⟨479, true, (24499/200000)⟩, ⟨167, true, (106803/1000000)⟩, ⟨69, true, (32887/125000)⟩, ⟨36, true, (130619/1000000)⟩, ⟨269, true, (43669/200000)⟩, ⟨268, true, (141103/1000000)⟩, ⟨236, true, (65719/500000)⟩, ⟨149, true, (32463/250000)⟩, ⟨589, true, (197157/1000000)⟩, ⟨357, true, (170621/1000000)⟩, ⟨145, true, (32451/250000)⟩, ⟨569, true, (316591/1000000)⟩, ⟨148, true, (339037/1000000)⟩, ⟨389, true, (371039/1000000)⟩, ⟨139, true, (371701/1000000)⟩, ⟨245, true, (372207/1000000)⟩, ⟨48, true, (339303/1000000)⟩, ⟨25, true, (371581/1000000)⟩, ⟨134, true, (705021/1000000)⟩, ⟨58, true, (70769/100000)⟩, ⟨468, true, (153303/1000000)⟩, ⟨356, true, (170713/1000000)⟩, ⟨56, false, (235663/500000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 39, 41, 42, 43, 46, 48, 49, 55, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 97, [9, 44], ⟨123, true, (87599/500000)⟩⟩, ⟨.polynomial 54, [6, 59], ⟨59, true, (86627/500000)⟩⟩, ⟨.polynomial 58, [32], ⟨134, false, (217549/250000)⟩⟩, ⟨.polynomial 58, [41], ⟨145, false, (294979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 45, 14, 27, 84, 38, 67], ⟨169, true, (186329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 34, 86, 17, 85, 39, 68], ⟨179, true, (122571/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 68, 23, 87, 42, 72, 46], ⟨478, true, (76749/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [62, 7, 29, 86, 63, 5], ⟨56, false, (470711/1000000)⟩⟩]
def state54 : List Endpoint := [⟨56, false, (470711/1000000)⟩, ⟨478, true, (76749/500000)⟩, ⟨179, true, (122571/1000000)⟩, ⟨169, true, (186329/1000000)⟩, ⟨145, false, (294979/1000000)⟩, ⟨134, false, (217549/250000)⟩, ⟨59, true, (86627/500000)⟩, ⟨123, true, (87599/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [63, 8, 30, 87, 47, 36], ⟨568, true, (12931/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [61, 73, 25, 16, 61], ⟨127, false, (245707/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [62, 74, 26, 17, 9, 7], ⟨137, false, (469293/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [62, 12, 35, 88, 63, 38], ⟨146, false, (137843/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 32, 25, 19, 90, 84, 45], ⟨378, true, (185653/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [61, 13, 37, 38, 48, 79, 78], ⟨456, true, (186781/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 16, 84, 32, 57, 10], ⟨456, false, (270597/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 29, 18, 44, 100, 52, 99], ⟨27, true, (186063/1000000)⟩⟩]
def state55 : List Endpoint := [⟨27, true, (186063/1000000)⟩, ⟨456, false, (270597/1000000)⟩, ⟨456, true, (186781/1000000)⟩, ⟨378, true, (185653/1000000)⟩, ⟨146, false, (137843/250000)⟩, ⟨137, false, (469293/1000000)⟩, ⟨127, false, (245707/500000)⟩, ⟨568, true, (12931/50000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 37, 85, 86, 87, 45], ⟨356, true, (85671/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 38, 86, 87, 89, 49, 10], ⟨468, true, (76873/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 39, 33, 82, 83, 81, 49], ⟨579, true, (130713/1000000)⟩⟩, ⟨.polynomial 60, [81, 38], ⟨58, true, (2833/4000)⟩⟩, ⟨.polynomial 61, [37, 80], ⟨89, true, (176841/250000)⟩⟩, ⟨.polynomial 62, [94, 42], ⟨124, true, (706653/1000000)⟩⟩, ⟨.polynomial 63, [91, 37], ⟨134, true, (705931/1000000)⟩⟩, ⟨.polynomial 64, [7, 104, 97], ⟨25, true, (372063/1000000)⟩⟩]
def state56 : List Endpoint := [⟨25, true, (372063/1000000)⟩, ⟨134, true, (705931/1000000)⟩, ⟨124, true, (706653/1000000)⟩, ⟨89, true, (176841/250000)⟩, ⟨58, true, (2833/4000)⟩, ⟨579, true, (130713/1000000)⟩, ⟨468, true, (76873/500000)⟩, ⟨356, true, (85671/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨25, true, (372063/1000000)⟩, ⟨134, true, (705931/1000000)⟩, ⟨124, true, (706653/1000000)⟩, ⟨89, true, (176841/250000)⟩, ⟨58, true, (2833/4000)⟩, ⟨579, true, (130713/1000000)⟩, ⟨468, true, (76873/500000)⟩, ⟨356, true, (85671/500000)⟩, ⟨456, false, (270597/1000000)⟩, ⟨456, true, (186781/1000000)⟩, ⟨378, true, (185653/1000000)⟩, ⟨127, false, (245707/500000)⟩, ⟨568, true, (12931/50000)⟩, ⟨56, false, (470711/1000000)⟩, ⟨478, true, (76749/500000)⟩, ⟨179, true, (122571/1000000)⟩, ⟨169, true, (186329/1000000)⟩, ⟨145, false, (294979/1000000)⟩, ⟨689, true, (184/625)⟩, ⟨469, true, (40197/125000)⟩, ⟨137, true, (292803/1000000)⟩, ⟨349, true, (478459/1000000)⟩, ⟨125, true, (481461/1000000)⟩, ⟨247, true, (292081/1000000)⟩, ⟨125, false, (200093/250000)⟩, ⟨239, true, (442783/1000000)⟩, ⟨56, true, (146757/500000)⟩, ⟨39, true, (97343/200000)⟩, ⟨279, true, (42931/200000)⟩, ⟨346, true, (213219/1000000)⟩, ⟨69, true, (32887/125000)⟩, ⟨268, true, (141103/1000000)⟩, ⟨236, true, (65719/500000)⟩, ⟨149, true, (32463/250000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 37, 42, 46, 49, 50, 51, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 66, [73, 70, 6], ⟨48, true, (169873/500000)⟩⟩, ⟨.polynomial 99, [33, 67, 8], ⟨235, true, (19789/50000)⟩⟩, ⟨.polynomial 69, [70, 68, 11], ⟨245, true, (372781/1000000)⟩⟩, ⟨.polynomial 71, [69, 34, 15], ⟨258, true, (492723/1000000)⟩⟩, ⟨.polynomial 100, [69, 32, 9], ⟨259, true, (13699/31250)⟩⟩, ⟨.polynomial 74, [66, 64, 21], ⟨139, true, (372329/1000000)⟩⟩, ⟨.polynomial 75, [16, 64, 56], ⟨389, true, (371653/1000000)⟩⟩, ⟨.polynomial 76, [62, 21, 59], ⟨148, true, (169749/500000)⟩⟩]
def state57 : List Endpoint := [⟨148, true, (169749/500000)⟩, ⟨389, true, (371653/1000000)⟩, ⟨139, true, (372329/1000000)⟩, ⟨259, true, (13699/31250)⟩, ⟨258, true, (492723/1000000)⟩, ⟨245, true, (372781/1000000)⟩, ⟨235, true, (19789/50000)⟩, ⟨48, true, (169873/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 78, [61, 13, 59], ⟨569, true, (316713/1000000)⟩⟩, ⟨.polynomial 101, [6, 42, 11, 65, 51], ⟨145, true, (65103/500000)⟩⟩, ⟨.polynomial 80, [84, 63, 82, 17, 23], ⟨357, true, (21371/125000)⟩⟩, ⟨.polynomial 81, [68, 2, 67, 23, 19], ⟨589, true, (197733/1000000)⟩⟩, ⟨.polynomial 17, [13, 66, 6, 2, 49], ⟨149, true, (130213/1000000)⟩⟩, ⟨.polynomial 82, [86, 79, 39, 81, 21], ⟨26, true, (66419/500000)⟩⟩, ⟨.polynomial 109, [82, 21, 80, 43, 22], ⟨236, true, (132167/1000000)⟩⟩, ⟨.polynomial 83, [83, 27, 81, 21, 23], ⟨268, true, (141723/1000000)⟩⟩]
def state58 : List Endpoint := [⟨268, true, (141723/1000000)⟩, ⟨236, true, (132167/1000000)⟩, ⟨26, true, (66419/500000)⟩, ⟨149, true, (130213/1000000)⟩, ⟨589, true, (197733/1000000)⟩, ⟨357, true, (21371/125000)⟩, ⟨145, true, (65103/500000)⟩, ⟨569, true, (316713/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 84, [84, 7, 82, 35, 24], ⟨269, true, (21937/100000)⟩⟩, ⟨.polynomial 86, [86, 47, 10, 3, 42, 87, 56], ⟨36, true, (131223/1000000)⟩⟩, ⟨.polynomial 102, [88, 13, 36, 18, 21, 84, 59], ⟨69, true, (32967/125000)⟩⟩, ⟨.polynomial 103, [20, 84, 74, 17, 39, 16, 43], ⟨347, true, (26439/100000)⟩⟩, ⟨.polynomial 87, [81, 85, 80, 42, 40, 86, 65], ⟨167, true, (107113/1000000)⟩⟩, ⟨.polynomial 111, [76, 16, 36, 18, 8, 86, 45], ⟨479, true, (24631/200000)⟩⟩, ⟨.polynomial 88, [72, 88, 40, 87, 73, 18, 62], ⟨678, true, (54351/500000)⟩⟩, ⟨.polynomial 26, [25, 83, 78, 8, 46, 84, 34], ⟨346, true, (107011/500000)⟩⟩]
def state59 : List Endpoint := [⟨346, true, (107011/500000)⟩, ⟨678, true, (54351/500000)⟩, ⟨479, true, (24631/200000)⟩, ⟨167, true, (107113/1000000)⟩, ⟨347, true, (26439/100000)⟩, ⟨69, true, (32967/125000)⟩, ⟨36, true, (131223/1000000)⟩, ⟨269, true, (21937/100000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 89, [50, 82, 77, 51, 96, 83, 60], ⟨67, true, (2157/20000)⟩⟩, ⟨.polynomial 91, [27, 83, 80, 50, 48, 19, 63], ⟨127, true, (131599/500000)⟩⟩, ⟨.polynomial 92, [94, 84, 90, 47, 49, 85, 70], ⟨467, true, (53327/500000)⟩⟩, ⟨.polynomial 104, [24, 42, 83, 1, 22, 82, 69], ⟨157, true, (126569/1000000)⟩⟩, ⟨.polynomial 94, [25, 79, 94, 6, 96, 33, 36], ⟨279, true, (215369/1000000)⟩⟩, ⟨.polynomial 37, [11, 4, 89], ⟨37, true, (332073/1000000)⟩⟩, ⟨.polynomial 105, [12, 11, 89], ⟨39, true, (487959/1000000)⟩⟩, ⟨.polynomial 39, [103, 6, 84], ⟨56, true, (5877/20000)⟩⟩]
def state60 : List Endpoint := [⟨56, true, (5877/20000)⟩, ⟨39, true, (487959/1000000)⟩, ⟨37, true, (332073/1000000)⟩, ⟨279, true, (215369/1000000)⟩, ⟨157, true, (126569/1000000)⟩, ⟨467, true, (53327/500000)⟩, ⟨127, true, (131599/500000)⟩, ⟨67, true, (2157/20000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 95, [17, 15, 91], ⟨239, true, (444537/1000000)⟩⟩, ⟨.polynomial 106, [30, 76, 50], ⟨125, false, (798693/1000000)⟩⟩, ⟨.polynomial 44, [102, 98, 7], ⟨247, true, (146327/500000)⟩⟩, ⟨.polynomial 107, [100, 9, 7], ⟨125, true, (482767/1000000)⟩⟩, ⟨.polynomial 45, [101, 7, 41], ⟨259, true, (219541/500000)⟩⟩, ⟨.polynomial 108, [17, 95, 15], ⟨349, true, (96109/200000)⟩⟩, ⟨.polynomial 48, [99, 98, 17], ⟨137, true, (293113/1000000)⟩⟩, ⟨.polynomial 51, [94, 12, 18], ⟨146, true, (306767/1000000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (306767/1000000)⟩, ⟨137, true, (293113/1000000)⟩, ⟨349, true, (96109/200000)⟩, ⟨259, true, (219541/500000)⟩, ⟨125, true, (482767/1000000)⟩, ⟨247, true, (146327/500000)⟩, ⟨125, false, (798693/1000000)⟩, ⟨239, true, (444537/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨146, true, (306767/1000000)⟩, ⟨137, true, (293113/1000000)⟩, ⟨349, true, (96109/200000)⟩, ⟨259, true, (219541/500000)⟩, ⟨125, true, (482767/1000000)⟩, ⟨247, true, (146327/500000)⟩, ⟨125, false, (798693/1000000)⟩, ⟨239, true, (444537/1000000)⟩, ⟨56, true, (5877/20000)⟩, ⟨39, true, (487959/1000000)⟩, ⟨37, true, (332073/1000000)⟩, ⟨279, true, (215369/1000000)⟩, ⟨157, true, (126569/1000000)⟩, ⟨467, true, (53327/500000)⟩, ⟨127, true, (131599/500000)⟩, ⟨67, true, (2157/20000)⟩, ⟨346, true, (107011/500000)⟩, ⟨678, true, (54351/500000)⟩, ⟨479, true, (24631/200000)⟩, ⟨167, true, (107113/1000000)⟩, ⟨69, true, (32967/125000)⟩, ⟨36, true, (131223/1000000)⟩, ⟨269, true, (21937/100000)⟩, ⟨268, true, (141723/1000000)⟩, ⟨236, true, (132167/1000000)⟩, ⟨149, true, (130213/1000000)⟩, ⟨589, true, (197733/1000000)⟩, ⟨357, true, (21371/125000)⟩, ⟨145, true, (65103/500000)⟩, ⟨569, true, (316713/1000000)⟩, ⟨148, true, (169749/500000)⟩, ⟨389, true, (371653/1000000)⟩, ⟨139, true, (372329/1000000)⟩, ⟨245, true, (372781/1000000)⟩, ⟨48, true, (169873/500000)⟩, ⟨25, true, (372063/1000000)⟩, ⟨134, true, (705931/1000000)⟩, ⟨58, true, (2833/4000)⟩, ⟨468, true, (76873/500000)⟩, ⟨356, true, (85671/500000)⟩, ⟨56, false, (470711/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 37, 39, 40, 41, 44, 46, 47, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 96, [13, 18, 58], ⟨469, true, (322809/1000000)⟩⟩, ⟨.polynomial 53, [18, 59, 58], ⟨689, true, (147351/500000)⟩⟩, ⟨.polynomial 97, [9, 44], ⟨123, true, (43973/250000)⟩⟩, ⟨.polynomial 54, [6, 59], ⟨59, true, (34717/200000)⟩⟩, ⟨.polynomial 58, [32], ⟨134, false, (434897/500000)⟩⟩, ⟨.polynomial 58, [41], ⟨145, false, (294069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 45, 14, 27, 84, 38, 67], ⟨169, true, (93323/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 34, 86, 17, 85, 39, 68], ⟨179, true, (61319/500000)⟩⟩]
def state62 : List Endpoint := [⟨179, true, (61319/500000)⟩, ⟨169, true, (93323/500000)⟩, ⟨145, false, (294069/1000000)⟩, ⟨134, false, (434897/500000)⟩, ⟨59, true, (34717/200000)⟩, ⟨123, true, (43973/250000)⟩, ⟨689, true, (147351/500000)⟩, ⟨469, true, (322809/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 68, 23, 87, 42, 72, 46], ⟨478, true, (19219/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [62, 7, 29, 86, 63, 5], ⟨56, false, (235187/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [63, 8, 30, 87, 47, 36], ⟨568, true, (259113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [61, 73, 25, 16, 61], ⟨127, false, (490841/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [62, 74, 26, 17, 9, 7], ⟨137, false, (234213/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [62, 12, 35, 88, 63, 38], ⟨146, false, (137577/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [63, 32, 25, 19, 90, 84, 45], ⟨378, true, (186039/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [61, 13, 37, 38, 48, 79, 78], ⟨456, true, (18707/100000)⟩⟩]
def state63 : List Endpoint := [⟨456, true, (18707/100000)⟩, ⟨378, true, (186039/1000000)⟩, ⟨146, false, (137577/250000)⟩, ⟨137, false, (234213/500000)⟩, ⟨127, false, (490841/1000000)⟩, ⟨568, true, (259113/1000000)⟩, ⟨56, false, (235187/500000)⟩, ⟨478, true, (19219/125000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 16, 84, 32, 57, 10], ⟨456, false, (270347/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [61, 29, 18, 44, 100, 52, 99], ⟨27, true, (93161/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 37, 85, 86, 87, 45], ⟨356, true, (10733/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 38, 86, 87, 89, 49, 10], ⟨468, true, (77/500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 39, 33, 82, 83, 81, 49], ⟨579, true, (65403/500000)⟩⟩, ⟨.polynomial 60, [81, 38], ⟨58, true, (88569/125000)⟩⟩, ⟨.polynomial 61, [37, 80], ⟨89, true, (7077/10000)⟩⟩, ⟨.polynomial 62, [94, 42], ⟨124, true, (706963/1000000)⟩⟩]
def state64 : List Endpoint := [⟨124, true, (706963/1000000)⟩, ⟨89, true, (7077/10000)⟩, ⟨58, true, (88569/125000)⟩, ⟨579, true, (65403/500000)⟩, ⟨468, true, (77/500)⟩, ⟨356, true, (10733/62500)⟩, ⟨27, true, (93161/500000)⟩, ⟨456, false, (270347/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨124, true, (706963/1000000)⟩, ⟨89, true, (7077/10000)⟩, ⟨58, true, (88569/125000)⟩, ⟨579, true, (65403/500000)⟩, ⟨468, true, (77/500)⟩, ⟨356, true, (10733/62500)⟩, ⟨27, true, (93161/500000)⟩, ⟨456, false, (270347/1000000)⟩, ⟨456, true, (18707/100000)⟩, ⟨378, true, (186039/1000000)⟩, ⟨127, false, (490841/1000000)⟩, ⟨568, true, (259113/1000000)⟩, ⟨56, false, (235187/500000)⟩, ⟨478, true, (19219/125000)⟩, ⟨179, true, (61319/500000)⟩, ⟨169, true, (93323/500000)⟩, ⟨145, false, (294069/1000000)⟩, ⟨689, true, (147351/500000)⟩, ⟨469, true, (322809/1000000)⟩, ⟨137, true, (293113/1000000)⟩, ⟨349, true, (96109/200000)⟩, ⟨125, true, (482767/1000000)⟩, ⟨247, true, (146327/500000)⟩, ⟨125, false, (798693/1000000)⟩, ⟨239, true, (444537/1000000)⟩, ⟨56, true, (5877/20000)⟩, ⟨39, true, (487959/1000000)⟩, ⟨279, true, (215369/1000000)⟩, ⟨467, true, (53327/500000)⟩, ⟨346, true, (107011/500000)⟩, ⟨69, true, (32967/125000)⟩, ⟨268, true, (141723/1000000)⟩, ⟨236, true, (132167/1000000)⟩, ⟨149, true, (130213/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨258, false, (25809445383/31500500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 26, 28, 29, 30, 31, 32, 33, 35, 37, 40, 44, 47, 48, 49, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 63, [60, 28], ⟨134, true, (88313/125000)⟩⟩, ⟨.polynomial 64, [7, 73, 66], ⟨25, true, (186161/500000)⟩⟩, ⟨.polynomial 66, [75, 72, 6], ⟨48, true, (17/50)⟩⟩, ⟨.polynomial 99, [35, 69, 8], ⟨235, true, (79379/200000)⟩⟩, ⟨.polynomial 69, [72, 70, 12], ⟨245, true, (37307/100000)⟩⟩, ⟨.polynomial 71, [71, 36, 16], ⟨258, true, (123459/250000)⟩⟩, ⟨.polynomial 100, [71, 33, 9], ⟨259, true, (17567/40000)⟩⟩, ⟨.polynomial 74, [68, 66, 22], ⟨139, true, (186323/500000)⟩⟩]
def state65 : List Endpoint := [⟨139, true, (186323/500000)⟩, ⟨259, true, (17567/40000)⟩, ⟨258, true, (123459/250000)⟩, ⟨245, true, (37307/100000)⟩, ⟨235, true, (79379/200000)⟩, ⟨48, true, (17/50)⟩, ⟨25, true, (186161/500000)⟩, ⟨134, true, (88313/125000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 75, [17, 66, 58], ⟨389, true, (372039/1000000)⟩⟩, ⟨.polynomial 76, [64, 22, 61], ⟨148, true, (42469/125000)⟩⟩, ⟨.polynomial 78, [63, 13, 61], ⟨569, true, (158403/500000)⟩⟩, ⟨.polynomial 101, [6, 44, 11, 67, 53], ⟨145, true, (26087/200000)⟩⟩, ⟨.polynomial 80, [86, 65, 84, 17, 24], ⟨357, true, (171167/1000000)⟩⟩, ⟨.polynomial 81, [70, 2, 69, 24, 20], ⟨589, true, (198117/1000000)⟩⟩, ⟨.polynomial 17, [13, 68, 6, 2, 51], ⟨149, true, (65209/500000)⟩⟩, ⟨.polynomial 82, [88, 81, 40, 83, 22], ⟨26, true, (133077/1000000)⟩⟩]
def state66 : List Endpoint := [⟨26, true, (133077/1000000)⟩, ⟨149, true, (65209/500000)⟩, ⟨589, true, (198117/1000000)⟩, ⟨357, true, (171167/1000000)⟩, ⟨145, true, (26087/200000)⟩, ⟨569, true, (158403/500000)⟩, ⟨148, true, (42469/125000)⟩, ⟨389, true, (372039/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 109, [84, 21, 82, 45, 23], ⟨236, true, (66349/500000)⟩⟩, ⟨.polynomial 83, [85, 28, 83, 21, 24], ⟨268, true, (142111/1000000)⟩⟩, ⟨.polynomial 84, [86, 7, 84, 36, 25], ⟨269, true, (220029/1000000)⟩⟩, ⟨.polynomial 86, [88, 49, 10, 3, 43, 89, 58], ⟨36, true, (131637/1000000)⟩⟩, ⟨.polynomial 102, [90, 13, 37, 18, 21, 86, 61], ⟨69, true, (8253/31250)⟩⟩, ⟨.polynomial 103, [20, 86, 76, 17, 40, 16, 44], ⟨347, true, (265393/1000000)⟩⟩, ⟨.polynomial 87, [83, 87, 82, 43, 41, 88, 67], ⟨167, true, (107313/1000000)⟩⟩, ⟨.polynomial 111, [78, 16, 37, 18, 8, 88, 46], ⟨479, true, (123607/1000000)⟩⟩]
def state67 : List Endpoint := [⟨479, true, (123607/1000000)⟩, ⟨167, true, (107313/1000000)⟩, ⟨347, true, (265393/1000000)⟩, ⟨69, true, (8253/31250)⟩, ⟨36, true, (131637/1000000)⟩, ⟨269, true, (220029/1000000)⟩, ⟨268, true, (142111/1000000)⟩, ⟨236, true, (66349/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 88, [74, 90, 41, 89, 75, 18, 64], ⟨678, true, (27219/250000)⟩⟩, ⟨.polynomial 26, [25, 85, 80, 8, 47, 86, 35], ⟨346, true, (10727/50000)⟩⟩, ⟨.polynomial 89, [51, 84, 79, 52, 98, 85, 62], ⟨67, true, (21609/200000)⟩⟩, ⟨.polynomial 91, [27, 85, 82, 51, 49, 19, 65], ⟨127, true, (131903/500000)⟩⟩, ⟨.polynomial 92, [96, 86, 92, 48, 50, 87, 72], ⟨467, true, (53491/500000)⟩⟩, ⟨.polynomial 104, [24, 43, 85, 1, 22, 84, 71], ⟨157, true, (31697/250000)⟩⟩, ⟨.polynomial 94, [25, 81, 96, 6, 98, 33, 37], ⟨279, true, (43171/200000)⟩⟩, ⟨.polynomial 37, [11, 4, 91], ⟨37, true, (166341/500000)⟩⟩]
def state68 : List Endpoint := [⟨37, true, (166341/500000)⟩, ⟨279, true, (43171/200000)⟩, ⟨157, true, (31697/250000)⟩, ⟨467, true, (53491/500000)⟩, ⟨127, true, (131903/500000)⟩, ⟨67, true, (21609/200000)⟩, ⟨346, true, (10727/50000)⟩, ⟨678, true, (27219/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨37, true, (166341/500000)⟩, ⟨279, true, (43171/200000)⟩, ⟨157, true, (31697/250000)⟩, ⟨467, true, (53491/500000)⟩, ⟨127, true, (131903/500000)⟩, ⟨67, true, (21609/200000)⟩, ⟨346, true, (10727/50000)⟩, ⟨678, true, (27219/250000)⟩, ⟨479, true, (123607/1000000)⟩, ⟨167, true, (107313/1000000)⟩, ⟨347, true, (265393/1000000)⟩, ⟨69, true, (8253/31250)⟩, ⟨36, true, (131637/1000000)⟩, ⟨269, true, (220029/1000000)⟩, ⟨268, true, (142111/1000000)⟩, ⟨236, true, (66349/500000)⟩, ⟨149, true, (65209/500000)⟩, ⟨589, true, (198117/1000000)⟩, ⟨357, true, (171167/1000000)⟩, ⟨145, true, (26087/200000)⟩, ⟨569, true, (158403/500000)⟩, ⟨148, true, (42469/125000)⟩, ⟨389, true, (372039/1000000)⟩, ⟨139, true, (186323/500000)⟩, ⟨245, true, (37307/100000)⟩, ⟨48, true, (17/50)⟩, ⟨134, true, (88313/125000)⟩, ⟨58, true, (88569/125000)⟩, ⟨579, true, (65403/500000)⟩, ⟨468, true, (77/500)⟩, ⟨356, true, (10733/62500)⟩, ⟨56, false, (235187/500000)⟩, ⟨145, false, (294069/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (7763065797879/12550000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 31, 34, 35, 36, 37, 44, 48, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 105, [12, 11, 56], ⟨39, true, (488733/1000000)⟩⟩, ⟨.polynomial 39, [70, 6, 51], ⟨56, true, (58809/200000)⟩⟩, ⟨.polynomial 95, [17, 15, 58], ⟨239, true, (445727/1000000)⟩⟩, ⟨.polynomial 106, [27, 44, 35], ⟨125, false, (398747/500000)⟩⟩, ⟨.polynomial 44, [69, 65, 7], ⟨247, true, (146491/500000)⟩⟩, ⟨.polynomial 107, [67, 9, 7], ⟨125, true, (241797/500000)⟩⟩, ⟨.polynomial 45, [68, 7, 34], ⟨259, true, (439661/1000000)⟩⟩, ⟨.polynomial 108, [17, 62, 15], ⟨349, true, (241/500)⟩⟩]
def state69 : List Endpoint := [⟨349, true, (241/500)⟩, ⟨259, true, (439661/1000000)⟩, ⟨125, true, (241797/500000)⟩, ⟨247, true, (146491/500000)⟩, ⟨125, false, (398747/500000)⟩, ⟨239, true, (445727/1000000)⟩, ⟨56, true, (58809/200000)⟩, ⟨39, true, (488733/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 48, [66, 65, 17], ⟨137, true, (293313/1000000)⟩⟩, ⟨.polynomial 51, [61, 12, 18], ⟨146, true, (61459/200000)⟩⟩, ⟨.polynomial 96, [13, 18, 59], ⟨469, true, (323589/1000000)⟩⟩, ⟨.polynomial 53, [18, 60, 59], ⟨689, true, (73719/250000)⟩⟩, ⟨.polynomial 97, [9, 46], ⟨123, true, (176363/1000000)⟩⟩, ⟨.polynomial 54, [6, 60], ⟨59, true, (173813/1000000)⟩⟩, ⟨.polynomial 58, [33], ⟨134, false, (173913/200000)⟩⟩, ⟨.polynomial 58, [41], ⟨145, false, (36687/125000)⟩⟩]
def state70 : List Endpoint := [⟨145, false, (36687/125000)⟩, ⟨134, false, (173913/200000)⟩, ⟨59, true, (173813/1000000)⟩, ⟨123, true, (176363/1000000)⟩, ⟨689, true, (73719/250000)⟩, ⟨469, true, (323589/1000000)⟩, ⟨146, true, (61459/200000)⟩, ⟨137, true, (293313/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 46, 14, 28, 84, 39, 67], ⟨169, true, (37363/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 35, 86, 17, 85, 40, 68], ⟨179, true, (122671/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [49, 68, 23, 87, 43, 72, 47], ⟨478, true, (19237/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [63, 7, 30, 86, 64, 5], ⟨56, false, (14693/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [64, 8, 31, 87, 47, 37], ⟨568, true, (64849/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [62, 73, 25, 16, 62], ⟨127, false, (490513/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [63, 74, 26, 17, 9, 7], ⟨137, false, (233961/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [63, 12, 36, 88, 64, 39], ⟨146, false, (137407/250000)⟩⟩]
def state71 : List Endpoint := [⟨146, false, (137407/250000)⟩, ⟨137, false, (233961/500000)⟩, ⟨127, false, (490513/1000000)⟩, ⟨568, true, (64849/250000)⟩, ⟨56, false, (14693/31250)⟩, ⟨478, true, (19237/125000)⟩, ⟨179, true, (122671/1000000)⟩, ⟨169, true, (37363/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [64, 32, 25, 19, 90, 84, 46], ⟨378, true, (186273/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [63, 13, 38, 39, 49, 79, 78], ⟨456, true, (187223/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [11, 16, 84, 32, 59, 10], ⟨456, false, (270189/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [4, 36, 84, 85, 86, 45], ⟨356, true, (10747/62500)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [5, 37, 85, 86, 88, 49, 9], ⟨468, true, (30829/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 38, 32, 81, 82, 80, 49], ⟨579, true, (130869/1000000)⟩⟩, ⟨.polynomial 62, [91, 39], ⟨124, true, (707163/1000000)⟩⟩, ⟨.polynomial 63, [88, 34], ⟨134, true, (44177/62500)⟩⟩]
def state72 : List Endpoint := [⟨134, true, (44177/62500)⟩, ⟨124, true, (707163/1000000)⟩, ⟨579, true, (130869/1000000)⟩, ⟨468, true, (30829/200000)⟩, ⟨356, true, (10747/62500)⟩, ⟨456, false, (270189/1000000)⟩, ⟨456, true, (187223/1000000)⟩, ⟨378, true, (186273/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨134, true, (44177/62500)⟩, ⟨124, true, (707163/1000000)⟩, ⟨579, true, (130869/1000000)⟩, ⟨468, true, (30829/200000)⟩, ⟨356, true, (10747/62500)⟩, ⟨456, false, (270189/1000000)⟩, ⟨456, true, (187223/1000000)⟩, ⟨378, true, (186273/1000000)⟩, ⟨127, false, (490513/1000000)⟩, ⟨568, true, (64849/250000)⟩, ⟨56, false, (14693/31250)⟩, ⟨179, true, (122671/1000000)⟩, ⟨169, true, (37363/200000)⟩, ⟨145, false, (36687/125000)⟩, ⟨689, true, (73719/250000)⟩, ⟨469, true, (323589/1000000)⟩, ⟨137, true, (293313/1000000)⟩, ⟨349, true, (241/500)⟩, ⟨125, true, (241797/500000)⟩, ⟨247, true, (146491/500000)⟩, ⟨125, false, (398747/500000)⟩, ⟨239, true, (445727/1000000)⟩, ⟨56, true, (58809/200000)⟩, ⟨39, true, (488733/1000000)⟩, ⟨279, true, (43171/200000)⟩, ⟨346, true, (10727/50000)⟩, ⟨69, true, (8253/31250)⟩, ⟨268, true, (142111/1000000)⟩, ⟨149, true, (65209/500000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (25809445383/31500500000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 14, 15, 16, 20, 21, 23, 24, 26, 27, 28, 29, 30, 31, 33, 38, 43, 46, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 69, [57, 55, 6], ⟨245, true, (373223/1000000)⟩⟩, ⟨.polynomial 71, [56, 28, 10], ⟨258, true, (494507/1000000)⟩⟩, ⟨.polynomial 100, [56, 26, 4], ⟨259, true, (109931/250000)⟩⟩, ⟨.polynomial 74, [54, 52, 15], ⟨139, true, (74563/200000)⟩⟩, ⟨.polynomial 75, [11, 52, 45], ⟨389, true, (372273/1000000)⟩⟩, ⟨.polynomial 78, [48, 7, 47], ⟨569, true, (316869/1000000)⟩⟩, ⟨.polynomial 101, [5, 34, 7, 52, 42], ⟨145, true, (65283/500000)⟩⟩, ⟨.polynomial 80, [70, 50, 68, 11, 17], ⟨357, true, (171283/1000000)⟩⟩]
def state73 : List Endpoint := [⟨357, true, (171283/1000000)⟩, ⟨145, true, (65283/500000)⟩, ⟨569, true, (316869/1000000)⟩, ⟨389, true, (372273/1000000)⟩, ⟨139, true, (74563/200000)⟩, ⟨259, true, (109931/250000)⟩, ⟨258, true, (494507/1000000)⟩, ⟨245, true, (373223/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 17, [8, 52, 4, 1, 40], ⟨149, true, (65267/500000)⟩⟩, ⟨.polynomial 82, [71, 64, 31, 66, 14], ⟨26, true, (66611/500000)⟩⟩, ⟨.polynomial 109, [67, 14, 65, 35, 15], ⟨236, true, (133031/1000000)⟩⟩, ⟨.polynomial 83, [68, 20, 66, 14, 16], ⟨268, true, (71171/500000)⟩⟩, ⟨.polynomial 84, [69, 6, 67, 27, 17], ⟨269, true, (220447/1000000)⟩⟩, ⟨.polynomial 86, [71, 39, 8, 3, 34, 72, 47], ⟨36, true, (65949/500000)⟩⟩, ⟨.polynomial 87, [65, 68, 64, 32, 30, 69, 53], ⟨167, true, (1343/12500)⟩⟩, ⟨.polynomial 111, [60, 12, 26, 14, 6, 69, 35], ⟨479, true, (12391/100000)⟩⟩]
def state74 : List Endpoint := [⟨479, true, (12391/100000)⟩, ⟨167, true, (1343/12500)⟩, ⟨36, true, (65949/500000)⟩, ⟨269, true, (220447/1000000)⟩, ⟨268, true, (71171/500000)⟩, ⟨236, true, (133031/1000000)⟩, ⟨26, true, (66611/500000)⟩, ⟨149, true, (65267/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 88, [57, 71, 30, 70, 58, 14, 51], ⟨678, true, (108981/1000000)⟩⟩, ⟨.polynomial 26, [18, 67, 62, 6, 36, 68, 25], ⟨346, true, (214847/1000000)⟩⟩, ⟨.polynomial 89, [40, 66, 61, 41, 79, 67, 49], ⟨67, true, (21633/200000)⟩⟩, ⟨.polynomial 91, [20, 67, 64, 40, 38, 15, 52], ⟨127, true, (264173/1000000)⟩⟩, ⟨.polynomial 92, [77, 68, 73, 37, 39, 69, 58], ⟨467, true, (53601/500000)⟩⟩, ⟨.polynomial 94, [20, 63, 76, 5, 78, 23, 26], ⟨279, true, (1351/6250)⟩⟩, ⟨.polynomial 37, [8, 3, 72], ⟨37, true, (333063/1000000)⟩⟩, ⟨.polynomial 39, [84, 4, 66], ⟨56, true, (58833/200000)⟩⟩]
def state75 : List Endpoint := [⟨56, true, (58833/200000)⟩, ⟨37, true, (333063/1000000)⟩, ⟨279, true, (1351/6250)⟩, ⟨467, true, (53601/500000)⟩, ⟨127, true, (264173/1000000)⟩, ⟨67, true, (21633/200000)⟩, ⟨346, true, (214847/1000000)⟩, ⟨678, true, (108981/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨56, true, (58833/200000)⟩, ⟨37, true, (333063/1000000)⟩, ⟨279, true, (1351/6250)⟩, ⟨467, true, (53601/500000)⟩, ⟨127, true, (264173/1000000)⟩, ⟨67, true, (21633/200000)⟩, ⟨346, true, (214847/1000000)⟩, ⟨678, true, (108981/1000000)⟩, ⟨479, true, (12391/100000)⟩, ⟨167, true, (1343/12500)⟩, ⟨36, true, (65949/500000)⟩, ⟨269, true, (220447/1000000)⟩, ⟨268, true, (71171/500000)⟩, ⟨236, true, (133031/1000000)⟩, ⟨149, true, (65267/500000)⟩, ⟨357, true, (171283/1000000)⟩, ⟨145, true, (65283/500000)⟩, ⟨569, true, (316869/1000000)⟩, ⟨139, true, (74563/200000)⟩, ⟨245, true, (373223/1000000)⟩, ⟨134, true, (44177/62500)⟩, ⟨356, true, (10747/62500)⟩, ⟨145, false, (36687/125000)⟩, ⟨345, false, (153/500)⟩, ⟨139, false, (77587168704779/125500000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 23, 24, 28, 37, 53, 54, 56, 58, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 95, [13, 11, 37], ⟨239, true, (223239/500000)⟩⟩, ⟨.polynomial 106, [20, 29, 23], ⟨125, false, (24899/31250)⟩⟩, ⟨.polynomial 44, [47, 43, 5], ⟨247, true, (146601/500000)⟩⟩, ⟨.polynomial 48, [42, 41, 12], ⟨137, true, (917/3125)⟩⟩, ⟨.polynomial 51, [38, 7, 13], ⟨146, true, (153821/500000)⟩⟩, ⟨.polynomial 96, [8, 13, 36], ⟨469, true, (20257/62500)⟩⟩, ⟨.polynomial 53, [13, 37, 36], ⟨689, true, (294981/1000000)⟩⟩, ⟨.polynomial 97, [6, 31], ⟨123, true, (8833/50000)⟩⟩]
def state76 : List Endpoint := [⟨123, true, (8833/50000)⟩, ⟨689, true, (294981/1000000)⟩, ⟨469, true, (20257/62500)⟩, ⟨146, true, (153821/500000)⟩, ⟨137, true, (917/3125)⟩, ⟨247, true, (146601/500000)⟩, ⟨125, false, (24899/31250)⟩, ⟨239, true, (223239/500000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 58, [24], ⟨134, false, (434717/500000)⟩⟩, ⟨.polynomial 58, [29], ⟨145, false, (18323/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [39, 31, 10, 20, 56, 28, 43], ⟨169, true, (18691/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [40, 26, 58, 12, 57, 29, 44], ⟨179, true, (122689/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [40, 46, 16, 9, 4, 3], ⟨137, false, (467599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [40, 7, 24, 58, 41, 27], ⟨146, false, (549197/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [40, 7, 25, 26, 33, 50, 49], ⟨456, true, (46827/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [6, 10, 54, 21, 38, 5], ⟨456, false, (135049/500000)⟩⟩]
def state77 : List Endpoint := [⟨456, false, (135049/500000)⟩, ⟨456, true, (46827/250000)⟩, ⟨146, false, (549197/1000000)⟩, ⟨137, false, (467599/1000000)⟩, ⟨179, true, (122689/1000000)⟩, ⟨169, true, (18691/100000)⟩, ⟨145, false, (18323/62500)⟩, ⟨134, false, (434717/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [3, 25, 54, 55, 56, 31], ⟨356, true, (86047/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [3, 26, 20, 51, 52, 50, 34], ⟨579, true, (130909/1000000)⟩⟩, ⟨.polynomial 60, [50, 25], ⟨58, true, (708831/1000000)⟩⟩, ⟨.polynomial 61, [24, 50], ⟨89, true, (141603/200000)⟩⟩, ⟨.polynomial 62, [61, 29], ⟨124, true, (70729/100000)⟩⟩, ⟨.polynomial 63, [59, 24], ⟨134, true, (176763/250000)⟩⟩, ⟨.polynomial 99, [35, 65, 5], ⟨235, true, (637/1600)⟩⟩, ⟨.polynomial 69, [68, 66, 8], ⟨245, true, (93327/250000)⟩⟩]
def state78 : List Endpoint := [⟨245, true, (93327/250000)⟩, ⟨235, true, (637/1600)⟩, ⟨134, true, (176763/250000)⟩, ⟨124, true, (70729/100000)⟩, ⟨89, true, (141603/200000)⟩, ⟨58, true, (708831/1000000)⟩, ⟨579, true, (130909/1000000)⟩, ⟨356, true, (86047/500000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨245, true, (93327/250000)⟩, ⟨235, true, (637/1600)⟩, ⟨134, true, (176763/250000)⟩, ⟨124, true, (70729/100000)⟩, ⟨89, true, (141603/200000)⟩, ⟨58, true, (708831/1000000)⟩, ⟨579, true, (130909/1000000)⟩, ⟨356, true, (86047/500000)⟩, ⟨456, false, (135049/500000)⟩, ⟨179, true, (122689/1000000)⟩, ⟨169, true, (18691/100000)⟩, ⟨469, true, (20257/62500)⟩, ⟨137, true, (917/3125)⟩, ⟨125, false, (24899/31250)⟩, ⟨279, true, (1351/6250)⟩, ⟨346, true, (214847/1000000)⟩, ⟨149, true, (65267/500000)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 18, 20, 22, 26, 30, 38, 49, 51, 55, 56, 57, 58, 59, 61, 63, 66, 67, 68, 69] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 100, [26, 14, 6], ⟨259, true, (440069/1000000)⟩⟩, ⟨.polynomial 74, [26, 25, 11], ⟨139, true, (37291/100000)⟩⟩, ⟨.polynomial 78, [22, 8, 21], ⟨569, true, (316909/1000000)⟩⟩, ⟨.polynomial 101, [3, 19, 6, 26, 21], ⟨145, true, (65321/500000)⟩⟩, ⟨.polynomial 17, [6, 25, 2, 0, 21], ⟨149, true, (130603/1000000)⟩⟩, ⟨.polynomial 109, [34, 12, 32, 20, 13], ⟨236, true, (133231/1000000)⟩⟩, ⟨.polynomial 84, [35, 3, 33, 17, 14], ⟨269, true, (55179/250000)⟩⟩, ⟨.polynomial 103, [9, 33, 29, 8, 19, 7, 20], ⟨347, true, (133241/500000)⟩⟩]
def state79 : List Endpoint := [⟨347, true, (133241/500000)⟩, ⟨269, true, (55179/250000)⟩, ⟨236, true, (133231/1000000)⟩, ⟨149, true, (130603/1000000)⟩, ⟨145, true, (65321/500000)⟩, ⟨569, true, (316909/1000000)⟩, ⟨139, true, (37291/100000)⟩, ⟨259, true, (440069/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 111, [30, 7, 17, 8, 3, 34, 21], ⟨479, true, (31023/250000)⟩⟩, ⟨.polynomial 94, [9, 28, 36, 0, 38, 15, 17], ⟨279, true, (216339/1000000)⟩⟩, ⟨.polynomial 95, [4, 3, 34], ⟨239, true, (446947/1000000)⟩⟩]
def state80 : List Endpoint := [⟨239, true, (446947/1000000)⟩, ⟨279, true, (216339/1000000)⟩, ⟨479, true, (31023/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-708831/1000000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-141603/200000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-446947/1000000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-176763/250000),[])]
def factor5 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-133241/500000),[])]
def factor6 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-55179/250000),[])]
def factor7 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-216339/1000000),[])]
def factor8 : Polynomial := [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5]),(-1,[3])]
def factor10 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation11
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation11
def factor11 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨58, true, (708831/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((708831/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (141603/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((141603/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (446947/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((446947/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (176763/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((176763/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (133241/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((133241/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (55179/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((55179/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (216339/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((216339/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation11.terms (by simpa [CoordinateRelation11.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation11.terms) hs (by decide +kernel) hr
    unfold factor11
    norm_num [CoordinateRelation11.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((31/251),(105311/250000)), ((31/251),(107387/250000)), ((588367/1000000),(220/251)), ((588367/1000000),(220/251)), ((588367/1000000),(220/251)), ((588367/1000000),(220/251)), ((344221/1000000),(137531/200000)), ((43301/200000),(134121/250000)), ((84961/250000),(683693/1000000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(12769/31250)), ((31/251),(108457/250000)), ((5197/6250),1)]

def box0 : Box := [((31/251),(422227/1000000)), ((31/251),(107387/250000)), ((293157/500000),(220/251)), ((293749/500000),(220/251)), ((293157/500000),(220/251)), ((293157/500000),(220/251)), ((344221/1000000),(1101/1600)), ((43301/200000),(134121/250000)), ((84957/250000),(85553/125000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(102367/250000)), ((31/251),(434763/1000000)), ((5197/6250),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(102367/250000)⟩, ⟨1,0,false,(422227/1000000)⟩, ⟨1,13,true,(5197/6250)⟩, ⟨2,1,false,(107387/250000)⟩, ⟨3,12,false,(434763/1000000)⟩, ⟨4,3,true,(293749/500000)⟩, ⟨5,8,false,(85553/125000)⟩, ⟨6,6,true,(344221/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(210787/500000)), ((31/251),(107387/250000)), ((293749/500000),(220/251)), ((293749/500000),(220/251)), ((293749/500000),(220/251)), ((293749/500000),(220/251)), ((344221/1000000),(343929/500000)), ((43301/200000),(134121/250000)), ((84961/250000),(85553/125000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(408891/1000000)), ((31/251),(54267/125000)), ((5197/6250),1)]
def cutGroup1 : List Cut := [⟨7,8,true,(84961/250000)⟩, ⟨8,6,false,(343929/500000)⟩, ⟨9,5,true,(293749/500000)⟩, ⟨10,4,true,(293749/500000)⟩, ⟨11,2,true,(293749/500000)⟩, ⟨0,11,false,(408891/1000000)⟩, ⟨1,0,false,(210787/500000)⟩, ⟨3,12,false,(54267/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(105311/250000)), ((31/251),(107387/250000)), ((588081/1000000),(220/251)), ((588081/1000000),(220/251)), ((588081/1000000),(220/251)), ((588081/1000000),(220/251)), ((344221/1000000),(343861/500000)), ((43301/200000),(134121/250000)), ((84961/250000),(683933/1000000)), ((115879/250000),(156699/200000)), ((163501/200000),1), ((31/251),(12769/31250)), ((31/251),(54267/125000)), ((5197/6250),1)]
def cutGroup2 : List Cut := [⟨4,3,true,(588081/1000000)⟩, ⟨5,8,false,(683933/1000000)⟩, ⟨8,6,false,(343861/500000)⟩, ⟨9,5,true,(588081/1000000)⟩, ⟨10,4,true,(588081/1000000)⟩, ⟨11,2,true,(588081/1000000)⟩, ⟨0,11,false,(12769/31250)⟩, ⟨1,0,false,(105311/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨3,12,false,(108457/250000)⟩, ⟨4,3,true,(588367/1000000)⟩, ⟨5,8,false,(683693/1000000)⟩, ⟨8,6,false,(137531/200000)⟩, ⟨9,5,true,(588367/1000000)⟩, ⟨10,4,true,(588367/1000000)⟩, ⟨11,2,true,(588367/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state80, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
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
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8)))
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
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
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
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
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  exact coordinate_bounds p hbox hs hstate80


end Stage1

theorem bounds_hold (p : UpperPlacement a h b c e f X)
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
    (hQRS : OrientHolds true (Bracket.eval W (7,8,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmpmpmmp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR
  have hbox := Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR hQRS
  exact Stage1.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmpmmpp
