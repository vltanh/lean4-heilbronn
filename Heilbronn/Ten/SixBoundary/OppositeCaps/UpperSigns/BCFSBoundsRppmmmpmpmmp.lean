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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRppmmmpmpmm

/-! The scalar contradiction of the BC/FS route BoundsRppmmmpmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmpmmp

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

def facts : List SFact := [Bracket.fact (9,3,7) true, Bracket.fact (1,8,7) true, Bracket.fact (5,2,7) false, Bracket.fact (7,9,4) false, Bracket.fact (6,8,9) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (1,6,8) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (1,6,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) true hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1619986119613/15687500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 0 6 9 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((162736861/3125000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 4 7 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 1 6 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 1 7 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 7 8 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 4 6 9 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 5 6 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((523224304187/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 4 5 true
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 3 1 8 false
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 3 1 9 false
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

def seeds : List Endpoint := [⟨139, false, (20227001082179/31375000000000)⟩, ⟨138, false, (16085338175509/25100000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (10066907969941/15687500000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨37, false, (522584903/787512500)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨349, true, (10155057292821/31375000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmpmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (20227001082179/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((20227001082179/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (16085338175509/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((16085338175509/25100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (10365793997/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((10365793997/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (12974950107/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((12974950107/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (10066907969941/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((10066907969941/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (10066907969941/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((10066907969941/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (522584903/787512500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((522584903/787512500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (17011313540449/25100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((17011313540449/25100000000000))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-10155057292821/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpmpmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (1,[124, 347]), (-1,[247, 134])]]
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
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (1,[127, 478]), (-1,[278, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 2 3 4 1 7
def clause : Clause := [[(1,[134, 27]), (-1,[147, 23]), (-1,[137, 24]), (-1,[347, 12])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 6 3 4 1 7
def clause : Clause := [[(-1,[134, 267]), (-1,[147, 236]), (-1,[137, 246]), (1,[347, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (1,[127, 346]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 7 0 5 6 8
def clause : Clause := [[(-1,[56, 378]), (1,[568, 37]), (-1,[68, 357]), (-1,[58, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (1,[357, 124]), (-1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 1 9 0 3 5 6
def clause : Clause := [[(1,[35, 169]), (-1,[356, 19]), (-1,[56, 139]), (-1,[36, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 5 8
def clause : Clause := [[(1,[35, 678]), (-1,[358, 67]), (-1,[58, 367]), (-1,[38, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 2 4 1 9
def clause : Clause := [[(-1,[124, 679]), (-1,[149, 267]), (-1,[129, 467]), (1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (1,[135, 467]), (-1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.supportPent (3,2,0,1,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (2,3,8,4,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,2,3,4,5⟩
def clause : Clause := [[(1,[236, 456]), (-1,[246, 356]), (-1,[256, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨6,2,4,5,8⟩
def clause : Clause := [[(-1,[246, 568]), (-1,[256, 468]), (1,[268, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(-1,[246, 569]), (-1,[256, 469]), (1,[269, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨7,0,2,4,5⟩
def clause : Clause := [[(1,[27, 457]), (-1,[47, 257]), (-1,[57, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 2 5 3 1 6 7
def clause : Clause := [[(-1,[136, 257]), (1,[167, 235]), (-1,[367, 125]), (-1,[137, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 9 2 4 1 7
def clause : Clause := [[(-1,[124, 379]), (-1,[147, 239]), (1,[127, 349]), (-1,[247, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 3 9 2 4 6 7
def clause : Clause := [[(-1,[246, 379]), (1,[467, 239]), (-1,[267, 349]), (-1,[247, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 9 2 4 5 6
def clause : Clause := [[(-1,[245, 679]), (1,[456, 279]), (-1,[256, 479]), (-1,[246, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(-1,[245]), (-1,[257]), (1,[247]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 5 0 3 6 7
def clause : Clause := [[(-1,[36, 257]), (-1,[367, 25]), (1,[67, 235]), (-1,[37, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(1,[36, 258]), (-1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (-1,[367, 145]), (1,[357, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 1 7 2 4 5 9
def clause : Clause := [[(-1,[245, 179]), (-1,[459, 127]), (-1,[259, 147]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C84

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,2,0,1,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,7) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.1
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.2
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    signed_clause hs C84.terms (by simpa [C84.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 55, 29], ⟨127, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [5, 41, 30], ⟨347, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [82, 71, 79, 77, 21], ⟨13, true, (13499/125000)⟩⟩, ⟨.polynomial 3, [83, 69, 81, 76, 21], ⟨28, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [79, 67, 77, 72, 18], ⟨36, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [85, 49, 2, 67, 23], ⟨123, true, (108011/1000000)⟩⟩, ⟨.polynomial 6, [86, 49, 81, 65, 18], ⟨38, true, (243/2500)⟩⟩, ⟨.polynomial 7, [1, 53, 66, 54, 8], ⟨234, true, (116387/1000000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (116387/1000000)⟩, ⟨38, true, (243/2500)⟩, ⟨123, true, (108011/1000000)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨13, true, (13499/125000)⟩, ⟨347, false, (100899/200000)⟩, ⟨127, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 47, 54, 52, 12], ⟨358, true, (2259/20000)⟩⟩, ⟨.polynomial 9, [53, 45, 51, 50, 9], ⟨356, true, (140361/1000000)⟩⟩, ⟨.polynomial 10, [2, 39, 65, 57, 18], ⟨347, true, (116629/500000)⟩⟩, ⟨.polynomial 11, [86, 63, 78, 73, 30], ⟨357, true, (26703/200000)⟩⟩, ⟨.polynomial 12, [89, 40, 77, 69, 27], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 13, [7, 42, 70, 53, 17], ⟨127, true, (23237/100000)⟩⟩, ⟨.polynomial 14, [61, 40, 52, 47, 16], ⟨149, true, (2259/20000)⟩⟩, ⟨.polynomial 15, [89, 44, 86, 55, 13], ⟨17, true, (102863/1000000)⟩⟩]
def state1 : List Endpoint := [⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (23237/100000)⟩, ⟨129, true, (243/2500)⟩, ⟨357, true, (26703/200000)⟩, ⟨347, true, (116629/500000)⟩, ⟨356, true, (140361/1000000)⟩, ⟨358, true, (2259/20000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 38, 65, 45, 15], ⟨478, true, (102863/1000000)⟩⟩, ⟨.polynomial 17, [46, 97, 57, 96, 6, 94, 21], ⟨27, true, (61713/500000)⟩⟩, ⟨.polynomial 18, [65, 69, 47, 79, 58, 74, 16], ⟨126, true, (196509/1000000)⟩⟩, ⟨.polynomial 19, [76, 56, 48, 80, 74, 60, 18], ⟨346, true, (196509/1000000)⟩⟩, ⟨.polynomial 20, [88, 55, 83, 8, 86, 57, 37], ⟨568, true, (77537/500000)⟩⟩, ⟨.polynomial 21, [79, 57, 74, 66, 77, 63, 31], ⟨456, true, (27223/250000)⟩⟩, ⟨.polynomial 22, [84, 51, 74, 69, 82, 55, 30], ⟨357, true, (142553/1000000)⟩⟩, ⟨.polynomial 23, [13, 88, 91, 61, 18, 49, 41], ⟨169, true, (3583/31250)⟩⟩]
def state2 : List Endpoint := [⟨169, true, (3583/31250)⟩, ⟨357, true, (142553/1000000)⟩, ⟨456, true, (27223/250000)⟩, ⟨568, true, (77537/500000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨27, true, (61713/500000)⟩, ⟨478, true, (102863/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [15, 88, 90, 61, 17, 49, 42], ⟨678, true, (47967/500000)⟩⟩, ⟨.polynomial 25, [82, 46, 10, 76, 12, 52, 32], ⟨167, true, (47967/500000)⟩⟩, ⟨.polynomial 26, [74, 0, 59, 63, 73, 51, 28], ⟨467, true, (100259/1000000)⟩⟩, ⟨.polynomial 27, [22, 91, 64], ⟨37, true, (289239/1000000)⟩⟩, ⟨.polynomial 28, [99, 12, 57], ⟨14, true, (288863/1000000)⟩⟩, ⟨.polynomial 29, [85, 82, 7], ⟨245, true, (73723/250000)⟩⟩, ⟨.polynomial 30, [38, 86, 11], ⟨146, false, (293493/500000)⟩⟩, ⟨.polynomial 31, [39, 17, 60], ⟨247, false, (4409/8000)⟩⟩]
def state3 : List Endpoint := [⟨247, false, (4409/8000)⟩, ⟨146, false, (293493/500000)⟩, ⟨245, true, (73723/250000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨467, true, (100259/1000000)⟩, ⟨167, true, (47967/500000)⟩, ⟨678, true, (47967/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [88, 83, 5], ⟨247, true, (286259/1000000)⟩⟩, ⟨.polynomial 33, [86, 83, 12], ⟨258, true, (170537/500000)⟩⟩, ⟨.polynomial 34, [38, 23, 63], ⟨137, false, (550237/1000000)⟩⟩, ⟨.polynomial 35, [76, 72, 9], ⟨137, true, (140967/500000)⟩⟩, ⟨.polynomial 36, [77, 72, 12], ⟨139, true, (18791/62500)⟩⟩, ⟨.polynomial 37, [66, 10, 11], ⟨146, true, (289193/1000000)⟩⟩, ⟨.polynomial 38, [67, 21, 60], ⟨148, true, (288863/1000000)⟩⟩, ⟨.polynomial 39, [99, 4], ⟨123, true, (25787/200000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (25787/200000)⟩, ⟨148, true, (288863/1000000)⟩, ⟨146, true, (289193/1000000)⟩, ⟨139, true, (18791/62500)⟩, ⟨137, true, (140967/500000)⟩, ⟨137, false, (550237/1000000)⟩, ⟨258, true, (170537/500000)⟩, ⟨247, true, (286259/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨123, true, (25787/200000)⟩, ⟨148, true, (288863/1000000)⟩, ⟨146, true, (289193/1000000)⟩, ⟨139, true, (18791/62500)⟩, ⟨137, true, (140967/500000)⟩, ⟨258, true, (170537/500000)⟩, ⟨247, true, (286259/1000000)⟩, ⟨247, false, (4409/8000)⟩, ⟨146, false, (293493/500000)⟩, ⟨245, true, (73723/250000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨37, true, (289239/1000000)⟩, ⟨467, true, (100259/1000000)⟩, ⟨167, true, (47967/500000)⟩, ⟨678, true, (47967/500000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨126, true, (196509/1000000)⟩, ⟨27, true, (61713/500000)⟩, ⟨17, true, (102863/1000000)⟩, ⟨149, true, (2259/20000)⟩, ⟨127, true, (23237/100000)⟩, ⟨356, true, (140361/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨38, true, (243/2500)⟩, ⟨36, true, (103239/1000000)⟩, ⟨28, true, (103239/1000000)⟩, ⟨139, false, (20227001082179/31375000000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (10066907969941/15687500000000)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 24, 25, 26, 30, 31, 33, 35, 36, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 76, 77, 79, 81, 84, 86, 87, 88, 91, 92, 93, 94, 96, 97, 99, 100, 103, 104, 105, 106, 107, 108, 110, 111, 112, 115, 116, 117, 120] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [72, 7], ⟨234, true, (128693/1000000)⟩⟩, ⟨.polynomial 41, [64], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 42, [63], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [47, 72, 84, 86, 46, 44], ⟨56, false, (581539/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,3, true⟩, [47, 70, 81, 22, 89, 46], ⟨37, false, (623187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 0,8, true⟩, [48, 71, 82, 23, 31, 45], ⟨78, false, (310891/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [49, 72, 83, 24, 82, 11], ⟨578, true, (142033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [49, 29, 85, 32, 82, 10, 57], ⟨169, true, (159099/1000000)⟩⟩]
def state5 : List Endpoint := [⟨169, true, (159099/1000000)⟩, ⟨578, true, (142033/1000000)⟩, ⟨78, false, (310891/500000)⟩, ⟨37, false, (623187/1000000)⟩, ⟨56, false, (581539/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨234, true, (128693/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [50, 23, 85, 19, 87, 70, 61], ⟨478, true, (123251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [4, 67, 83, 34, 88, 71, 0], ⟨468, true, (15721/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [5, 68, 84, 35, 86, 33, 3], ⟨568, true, (204479/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [7, 60, 85, 88, 90, 64, 1], ⟨478, true, (25597/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 5,8, true⟩, [8, 61, 86, 89, 88, 1], ⟨578, true, (28737/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [53, 2, 86, 91, 95, 37], ⟨36, true, (1634/15625)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 28, 87, 88, 99, 86, 85], ⟨236, true, (6041/50000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [52, 73, 80, 0, 24, 79, 69], ⟨456, true, (64817/500000)⟩⟩]
def state6 : List Endpoint := [⟨456, true, (64817/500000)⟩, ⟨236, true, (6041/50000)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (28737/200000)⟩, ⟨478, true, (25597/200000)⟩, ⟨568, true, (204479/1000000)⟩, ⟨468, true, (15721/125000)⟩, ⟨478, true, (123251/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [51, 0, 83, 85, 59, 57], ⟨56, false, (5743/10000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,9, true⟩, [52, 1, 84, 86, 50, 69], ⟨469, false, (304483/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [52, 20, 35, 87, 89, 80, 77], ⟨368, true, (22547/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [53, 70, 40, 25, 18, 82], ⟨347, true, (30039/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [54, 71, 41, 26, 20, 50], ⟨137, false, (96711/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [55, 72, 42, 27, 89, 41], ⟨479, true, (4421/40000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [29, 34, 87, 91, 106, 32, 41], ⟨16, true, (25543/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,5, true⟩, [53, 25, 83, 39, 20, 21], ⟨456, false, (273533/1000000)⟩⟩]
def state7 : List Endpoint := [⟨456, false, (273533/1000000)⟩, ⟨16, true, (25543/200000)⟩, ⟨479, true, (4421/40000)⟩, ⟨137, false, (96711/200000)⟩, ⟨347, true, (30039/125000)⟩, ⟨368, true, (22547/200000)⟩, ⟨469, false, (304483/500000)⟩, ⟨56, false, (5743/10000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [54, 75, 28, 4, 23, 58], ⟨247, false, (243953/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [55, 76, 29, 5, 25, 95], ⟨127, true, (236913/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [56, 77, 30, 6, 56], ⟨347, false, (501561/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [57, 78, 31, 7, 24, 25], ⟨457, false, (51893/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [58, 79, 32, 8, 89, 83], ⟨157, true, (113363/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [8, 42, 87, 89, 90, 44], ⟨356, true, (16089/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [9, 43, 88, 90, 92, 31, 18], ⟨468, true, (137397/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,1, true⟩, [58, 23, 88, 91, 59, 81], ⟨156, false, (610199/1000000)⟩⟩]
def state8 : List Endpoint := [⟨156, false, (610199/1000000)⟩, ⟨468, true, (137397/1000000)⟩, ⟨356, true, (16089/100000)⟩, ⟨157, true, (113363/1000000)⟩, ⟨457, false, (51893/250000)⟩, ⟨347, false, (501561/1000000)⟩, ⟨127, true, (236913/1000000)⟩, ⟨247, false, (243953/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨156, false, (610199/1000000)⟩, ⟨468, true, (137397/1000000)⟩, ⟨356, true, (16089/100000)⟩, ⟨157, true, (113363/1000000)⟩, ⟨457, false, (51893/250000)⟩, ⟨347, false, (501561/1000000)⟩, ⟨127, true, (236913/1000000)⟩, ⟨247, false, (243953/500000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨16, true, (25543/200000)⟩, ⟨479, true, (4421/40000)⟩, ⟨137, false, (96711/200000)⟩, ⟨347, true, (30039/125000)⟩, ⟨368, true, (22547/200000)⟩, ⟨469, false, (304483/500000)⟩, ⟨56, false, (5743/10000)⟩, ⟨456, true, (64817/500000)⟩, ⟨236, true, (6041/50000)⟩, ⟨36, true, (1634/15625)⟩, ⟨578, true, (28737/200000)⟩, ⟨568, true, (204479/1000000)⟩, ⟨169, true, (159099/1000000)⟩, ⟨37, false, (623187/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨148, true, (288863/1000000)⟩, ⟨137, true, (140967/500000)⟩, ⟨247, true, (286259/1000000)⟩, ⟨146, false, (293493/500000)⟩, ⟨14, true, (288863/1000000)⟩, ⟨467, true, (100259/1000000)⟩, ⟨167, true, (47967/500000)⟩, ⟨357, true, (142553/1000000)⟩, ⟨346, true, (196509/1000000)⟩, ⟨358, true, (2259/20000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 27, 29, 30, 33, 36, 38, 40, 42, 44, 45, 47, 48, 55, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 112, 113, 114, 116, 117] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [28, 31, 30, 55, 56, 54, 52], ⟨579, true, (122469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [15, 50, 11, 31, 30, 10, 77], ⟨17, true, (32303/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [2, 33, 55, 5, 59, 27, 3], ⟨478, true, (131099/1000000)⟩⟩, ⟨.polynomial 43, [21, 78, 64], ⟨37, true, (18161/62500)⟩⟩, ⟨.polynomial 44, [84, 2, 59], ⟨14, true, (78803/250000)⟩⟩, ⟨.polynomial 45, [86, 79, 6], ⟨48, true, (323397/1000000)⟩⟩, ⟨.polynomial 46, [23, 75, 8], ⟨235, true, (37471/100000)⟩⟩, ⟨.polynomial 47, [24, 74, 68], ⟨237, true, (15341/50000)⟩⟩]
def state9 : List Endpoint := [⟨237, true, (15341/50000)⟩, ⟨235, true, (37471/100000)⟩, ⟨48, true, (323397/1000000)⟩, ⟨14, true, (78803/250000)⟩, ⟨37, true, (18161/62500)⟩, ⟨478, true, (131099/1000000)⟩, ⟨17, true, (32303/250000)⟩, ⟨579, true, (122469/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [79, 77, 24], ⟨245, true, (157817/500000)⟩⟩, ⟨.polynomial 49, [77, 15, 12], ⟨125, true, (110819/250000)⟩⟩, ⟨.polynomial 50, [22, 69, 20], ⟨349, true, (443837/1000000)⟩⟩, ⟨.polynomial 51, [43, 70, 10], ⟨359, true, (179011/500000)⟩⟩, ⟨.polynomial 52, [74, 25, 63], ⟨138, true, (59747/200000)⟩⟩, ⟨.polynomial 53, [75, 73, 34], ⟨139, true, (345099/1000000)⟩⟩, ⟨.polynomial 54, [69, 11, 64], ⟨148, true, (317099/1000000)⟩⟩, ⟨.polynomial 55, [45, 25, 64], ⟨469, true, (37973/125000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (37973/125000)⟩, ⟨148, true, (317099/1000000)⟩, ⟨139, true, (345099/1000000)⟩, ⟨138, true, (59747/200000)⟩, ⟨359, true, (179011/500000)⟩, ⟨349, true, (443837/1000000)⟩, ⟨125, true, (110819/250000)⟩, ⟨245, true, (157817/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [19, 35, 66], ⟨158, true, (10939/31250)⟩⟩, ⟨.polynomial 57, [70, 16, 66], ⟨569, true, (308469/1000000)⟩⟩, ⟨.polynomial 6, [102, 52, 100, 91, 61], ⟨38, true, (6229/62500)⟩⟩, ⟨.polynomial 8, [85, 6, 83, 82, 56], ⟨358, true, (115731/1000000)⟩⟩, ⟨.polynomial 14, [85, 74, 6, 78, 55], ⟨149, true, (15283/125000)⟩⟩, ⟨.polynomial 58, [92, 23, 90, 54, 29], ⟨236, true, (60757/500000)⟩⟩, ⟨.polynomial 59, [93, 42, 91, 23, 30], ⟨268, true, (29059/250000)⟩⟩, ⟨.polynomial 60, [94, 5, 92, 7, 31], ⟨269, true, (208163/1000000)⟩⟩]
def state11 : List Endpoint := [⟨269, true, (208163/1000000)⟩, ⟨268, true, (29059/250000)⟩, ⟨236, true, (60757/500000)⟩, ⟨149, true, (15283/125000)⟩, ⟨358, true, (115731/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨569, true, (308469/1000000)⟩, ⟨158, true, (10939/31250)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [104, 92, 102, 51, 28], ⟨27, true, (84961/500000)⟩⟩, ⟨.polynomial 62, [79, 43, 11, 104, 13, 34, 60], ⟨69, true, (173113/1000000)⟩⟩, ⟨.polynomial 63, [88, 94, 87, 16, 52, 95, 69], ⟨167, true, (20211/200000)⟩⟩, ⟨.polynomial 18, [92, 94, 82, 5, 53, 98, 32], ⟨126, true, (20349/100000)⟩⟩, ⟨.polynomial 21, [19, 88, 97, 17, 99, 16, 70], ⟨456, true, (138019/1000000)⟩⟩, ⟨.polynomial 21, [20, 89, 98, 18, 100, 17, 37], ⟨239, true, (189971/500000)⟩⟩, ⟨.polynomial 64, [102, 89, 85, 0, 57, 16, 66], ⟨127, true, (241487/1000000)⟩⟩, ⟨.polynomial 65, [102, 90, 98, 20, 58, 91, 73], ⟨467, true, (50829/500000)⟩⟩]
def state12 : List Endpoint := [⟨467, true, (50829/500000)⟩, ⟨127, true, (241487/1000000)⟩, ⟨239, true, (189971/500000)⟩, ⟨456, true, (138019/1000000)⟩, ⟨126, true, (20349/100000)⟩, ⟨167, true, (20211/200000)⟩, ⟨69, true, (173113/1000000)⟩, ⟨27, true, (84961/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 22, [25, 87, 100, 97, 24, 90, 73], ⟨357, true, (39157/250000)⟩⟩, ⟨.polynomial 66, [16, 93, 20, 15, 13, 54, 68], ⟨689, true, (40821/250000)⟩⟩, ⟨.polynomial 67, [25, 83, 103, 44, 105, 33, 42], ⟨279, true, (186531/1000000)⟩⟩, ⟨.polynomial 68, [10, 113, 103], ⟨25, true, (177961/500000)⟩⟩, ⟨.polynomial 69, [14, 103, 97], ⟨237, true, (153757/500000)⟩⟩, ⟨.polynomial 70, [15, 13, 97], ⟨239, true, (422677/1000000)⟩⟩, ⟨.polynomial 29, [109, 107, 9], ⟨245, true, (324019/1000000)⟩⟩, ⟨.polynomial 71, [46, 107, 43], ⟨245, false, (301239/500000)⟩⟩]
def state13 : List Endpoint := [⟨245, false, (301239/500000)⟩, ⟨245, true, (324019/1000000)⟩, ⟨239, true, (422677/1000000)⟩, ⟨237, true, (153757/500000)⟩, ⟨25, true, (177961/500000)⟩, ⟨279, true, (186531/1000000)⟩, ⟨689, true, (40821/250000)⟩, ⟨357, true, (39157/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨245, false, (301239/500000)⟩, ⟨245, true, (324019/1000000)⟩, ⟨239, true, (422677/1000000)⟩, ⟨237, true, (153757/500000)⟩, ⟨25, true, (177961/500000)⟩, ⟨279, true, (186531/1000000)⟩, ⟨689, true, (40821/250000)⟩, ⟨357, true, (39157/250000)⟩, ⟨467, true, (50829/500000)⟩, ⟨127, true, (241487/1000000)⟩, ⟨456, true, (138019/1000000)⟩, ⟨126, true, (20349/100000)⟩, ⟨167, true, (20211/200000)⟩, ⟨69, true, (173113/1000000)⟩, ⟨27, true, (84961/500000)⟩, ⟨269, true, (208163/1000000)⟩, ⟨268, true, (29059/250000)⟩, ⟨149, true, (15283/125000)⟩, ⟨358, true, (115731/1000000)⟩, ⟨38, true, (6229/62500)⟩, ⟨569, true, (308469/1000000)⟩, ⟨148, true, (317099/1000000)⟩, ⟨139, true, (345099/1000000)⟩, ⟨138, true, (59747/200000)⟩, ⟨48, true, (323397/1000000)⟩, ⟨14, true, (78803/250000)⟩, ⟨37, true, (18161/62500)⟩, ⟨468, true, (137397/1000000)⟩, ⟨356, true, (16089/100000)⟩, ⟨247, false, (243953/500000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨479, true, (4421/40000)⟩, ⟨137, false, (96711/200000)⟩, ⟨56, false, (5743/10000)⟩, ⟨36, true, (1634/15625)⟩, ⟨568, true, (204479/1000000)⟩, ⟨37, false, (623187/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 34, 35, 36, 41, 42, 47, 48, 50, 51, 55, 58, 60, 62, 63, 64, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [74, 70, 8], ⟨247, true, (143829/500000)⟩⟩, ⟨.polynomial 33, [73, 17, 36], ⟨258, true, (82743/200000)⟩⟩, ⟨.polynomial 35, [67, 66, 14], ⟨137, true, (57411/200000)⟩⟩, ⟨.polynomial 37, [61, 11, 15], ⟨146, true, (295713/1000000)⟩⟩, ⟨.polynomial 72, [12, 35, 57], ⟨469, true, (305183/1000000)⟩⟩, ⟨.polynomial 39, [8, 37], ⟨123, true, (162157/1000000)⟩⟩, ⟨.polynomial 40, [9, 35], ⟨234, true, (160849/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [59, 78, 88, 21, 87, 5], ⟨578, true, (152001/1000000)⟩⟩]
def state14 : List Endpoint := [⟨578, true, (152001/1000000)⟩, ⟨234, true, (160849/1000000)⟩, ⟨123, true, (162157/1000000)⟩, ⟨469, true, (305183/1000000)⟩, ⟨146, true, (295713/1000000)⟩, ⟨137, true, (57411/200000)⟩, ⟨258, true, (82743/200000)⟩, ⟨247, true, (143829/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [59, 36, 90, 42, 87, 30, 65], ⟨169, true, (86623/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [60, 16, 90, 35, 88, 31, 66], ⟨179, true, (29937/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [46, 74, 88, 44, 90, 28, 2], ⟨568, true, (104057/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [44, 67, 89, 92, 35, 71, 38], ⟨478, true, (137499/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [61, 1, 89, 94, 96, 31], ⟨36, true, (1317/12500)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [61, 19, 26, 90, 99, 89, 15], ⟨236, true, (6399/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [14, 24, 86, 88, 66, 64], ⟨56, false, (567563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [60, 11, 26, 89, 91, 82, 38], ⟨368, true, (114829/1000000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (114829/1000000)⟩, ⟨56, false, (567563/1000000)⟩, ⟨236, true, (6399/50000)⟩, ⟨36, true, (1317/12500)⟩, ⟨478, true, (137499/1000000)⟩, ⟨568, true, (104057/500000)⟩, ⟨179, true, (29937/250000)⟩, ⟨169, true, (86623/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [61, 74, 25, 15, 9, 84], ⟨347, true, (244831/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [62, 75, 26, 16, 11, 58], ⟨137, false, (478631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [63, 76, 27, 17, 91, 35], ⟨479, true, (56881/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 14, 34, 93, 104, 44, 98], ⟨16, true, (72887/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [64, 15, 35, 94, 65, 37], ⟨146, false, (562359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [62, 79, 18, 4, 14, 66], ⟨247, false, (479373/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [63, 80, 19, 5, 16, 97], ⟨127, true, (244493/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [64, 81, 20, 6, 64], ⟨347, false, (12411/25000)⟩⟩]
def state16 : List Endpoint := [⟨347, false, (12411/25000)⟩, ⟨127, true, (244493/1000000)⟩, ⟨247, false, (479373/1000000)⟩, ⟨146, false, (562359/1000000)⟩, ⟨16, true, (72887/500000)⟩, ⟨479, true, (56881/500000)⟩, ⟨137, false, (478631/1000000)⟩, ⟨347, true, (244831/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨347, false, (12411/25000)⟩, ⟨127, true, (244493/1000000)⟩, ⟨247, false, (479373/1000000)⟩, ⟨146, false, (562359/1000000)⟩, ⟨16, true, (72887/500000)⟩, ⟨479, true, (56881/500000)⟩, ⟨137, false, (478631/1000000)⟩, ⟨347, true, (244831/1000000)⟩, ⟨368, true, (114829/1000000)⟩, ⟨56, false, (567563/1000000)⟩, ⟨236, true, (6399/50000)⟩, ⟨36, true, (1317/12500)⟩, ⟨478, true, (137499/1000000)⟩, ⟨568, true, (104057/500000)⟩, ⟨179, true, (29937/250000)⟩, ⟨169, true, (86623/500000)⟩, ⟨578, true, (152001/1000000)⟩, ⟨137, true, (57411/200000)⟩, ⟨247, true, (143829/500000)⟩, ⟨245, true, (324019/1000000)⟩, ⟨25, true, (177961/500000)⟩, ⟨279, true, (186531/1000000)⟩, ⟨357, true, (39157/250000)⟩, ⟨467, true, (50829/500000)⟩, ⟨167, true, (20211/200000)⟩, ⟨269, true, (208163/1000000)⟩, ⟨358, true, (115731/1000000)⟩, ⟨569, true, (308469/1000000)⟩, ⟨148, true, (317099/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 23, 25, 28, 29, 31, 32, 36, 39, 42, 44, 45, 54, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [34, 50, 17, 7, 30, 31], ⟨457, false, (25723/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,1, false⟩, [35, 51, 18, 8, 59, 54], ⟨157, true, (22817/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [34, 0, 19, 24, 80, 22, 79], ⟨27, true, (179107/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [9, 27, 59, 60, 61, 25], ⟨356, true, (1033/6250)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [10, 28, 60, 61, 63, 32, 16], ⟨468, true, (145189/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [8, 29, 28, 55, 56, 54, 32], ⟨579, true, (128633/1000000)⟩⟩, ⟨.polynomial 73, [3, 79, 69], ⟨25, true, (365107/1000000)⟩⟩, ⟨.polynomial 43, [18, 77, 63], ⟨37, true, (1821/6250)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (1821/6250)⟩, ⟨25, true, (365107/1000000)⟩, ⟨579, true, (128633/1000000)⟩, ⟨468, true, (145189/1000000)⟩, ⟨356, true, (1033/6250)⟩, ⟨27, true, (179107/1000000)⟩, ⟨157, true, (22817/200000)⟩, ⟨457, false, (25723/125000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [83, 77, 3], ⟨48, true, (331189/1000000)⟩⟩, ⟨.polynomial 74, [13, 78, 56], ⟨18, true, (165887/500000)⟩⟩, ⟨.polynomial 46, [20, 74, 6], ⟨235, true, (19313/50000)⟩⟩, ⟨.polynomial 47, [21, 73, 67], ⟨237, true, (15699/50000)⟩⟩, ⟨.polynomial 75, [22, 37, 67], ⟨239, true, (429143/1000000)⟩⟩, ⟨.polynomial 49, [76, 14, 11], ⟨125, true, (225789/500000)⟩⟩, ⟨.polynomial 76, [77, 35, 8], ⟨259, true, (102041/250000)⟩⟩, ⟨.polynomial 50, [22, 69, 20], ⟨349, true, (451593/1000000)⟩⟩]
def state18 : List Endpoint := [⟨349, true, (451593/1000000)⟩, ⟨259, true, (102041/250000)⟩, ⟨125, true, (225789/500000)⟩, ⟨239, true, (429143/1000000)⟩, ⟨237, true, (15699/50000)⟩, ⟨235, true, (19313/50000)⟩, ⟨18, true, (165887/500000)⟩, ⟨48, true, (331189/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 51, [38, 70, 10], ⟨359, true, (378261/1000000)⟩⟩, ⟨.polynomial 52, [74, 25, 64], ⟨138, true, (300829/1000000)⟩⟩, ⟨.polynomial 53, [75, 73, 33], ⟨139, true, (179623/500000)⟩⟩, ⟨.polynomial 54, [69, 31, 65], ⟨148, true, (323499/1000000)⟩⟩, ⟨.polynomial 55, [43, 25, 65], ⟨469, true, (15421/50000)⟩⟩, ⟨.polynomial 56, [19, 37, 67], ⟨158, true, (179543/500000)⟩⟩, ⟨.polynomial 57, [70, 16, 67], ⟨569, true, (314633/1000000)⟩⟩, ⟨.polynomial 6, [101, 49, 99, 91, 63], ⟨38, true, (12501/125000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (12501/125000)⟩, ⟨569, true, (314633/1000000)⟩, ⟨158, true, (179543/500000)⟩, ⟨469, true, (15421/50000)⟩, ⟨148, true, (323499/1000000)⟩, ⟨139, true, (179623/500000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨359, true, (378261/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 8, [85, 6, 83, 82, 58], ⟨358, true, (58013/500000)⟩⟩, ⟨.polynomial 14, [85, 74, 6, 78, 57], ⟨149, true, (124257/1000000)⟩⟩, ⟨.polynomial 59, [92, 39, 90, 21, 55], ⟨268, true, (120121/1000000)⟩⟩, ⟨.polynomial 60, [93, 4, 91, 6, 56], ⟨269, true, (42367/200000)⟩⟩, ⟨.polynomial 62, [77, 39, 9, 102, 11, 32, 60], ⟨69, true, (94221/500000)⟩⟩, ⟨.polynomial 77, [40, 92, 85, 22, 21, 93, 69], ⟨67, true, (94091/1000000)⟩⟩, ⟨.polynomial 78, [38, 23, 99, 19, 6, 94, 66], ⟨36, true, (26447/250000)⟩⟩, ⟨.polynomial 63, [88, 94, 87, 17, 48, 95, 71], ⟨167, true, (102713/1000000)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (102713/1000000)⟩, ⟨36, true, (26447/250000)⟩, ⟨67, true, (94091/1000000)⟩, ⟨69, true, (94221/500000)⟩, ⟨269, true, (42367/200000)⟩, ⟨268, true, (120121/1000000)⟩, ⟨149, true, (124257/1000000)⟩, ⟨358, true, (58013/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 18, [92, 94, 82, 42, 49, 98, 32], ⟨126, true, (207759/1000000)⟩⟩, ⟨.polynomial 21, [52, 88, 97, 17, 99, 16, 72], ⟨456, true, (8907/62500)⟩⟩, ⟨.polynomial 64, [101, 88, 84, 21, 52, 15, 67], ⟨127, true, (252583/1000000)⟩⟩, ⟨.polynomial 65, [101, 89, 97, 19, 53, 90, 74], ⟨467, true, (102789/1000000)⟩⟩, ⟨.polynomial 79, [32, 86, 84, 96, 92, 89, 39], ⟨357, true, (5079/31250)⟩⟩, ⟨.polynomial 80, [56, 51, 88, 2, 22, 87, 74], ⟨157, true, (14297/125000)⟩⟩, ⟨.polynomial 66, [16, 93, 20, 15, 13, 53, 70], ⟨689, true, (169021/1000000)⟩⟩, ⟨.polynomial 67, [58, 84, 103, 44, 105, 33, 68], ⟨279, true, (96289/500000)⟩⟩]
def state21 : List Endpoint := [⟨279, true, (96289/500000)⟩, ⟨689, true, (169021/1000000)⟩, ⟨157, true, (14297/125000)⟩, ⟨357, true, (5079/31250)⟩, ⟨467, true, (102789/1000000)⟩, ⟨127, true, (252583/1000000)⟩, ⟨456, true, (8907/62500)⟩, ⟨126, true, (207759/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨279, true, (96289/500000)⟩, ⟨689, true, (169021/1000000)⟩, ⟨157, true, (14297/125000)⟩, ⟨357, true, (5079/31250)⟩, ⟨467, true, (102789/1000000)⟩, ⟨127, true, (252583/1000000)⟩, ⟨456, true, (8907/62500)⟩, ⟨126, true, (207759/1000000)⟩, ⟨167, true, (102713/1000000)⟩, ⟨36, true, (26447/250000)⟩, ⟨67, true, (94091/1000000)⟩, ⟨69, true, (94221/500000)⟩, ⟨269, true, (42367/200000)⟩, ⟨268, true, (120121/1000000)⟩, ⟨149, true, (124257/1000000)⟩, ⟨358, true, (58013/500000)⟩, ⟨569, true, (314633/1000000)⟩, ⟨148, true, (323499/1000000)⟩, ⟨139, true, (179623/500000)⟩, ⟨138, true, (300829/1000000)⟩, ⟨237, true, (15699/50000)⟩, ⟨18, true, (165887/500000)⟩, ⟨48, true, (331189/1000000)⟩, ⟨25, true, (365107/1000000)⟩, ⟨468, true, (145189/1000000)⟩, ⟨356, true, (1033/6250)⟩, ⟨27, true, (179107/1000000)⟩, ⟨457, false, (25723/125000)⟩, ⟨247, false, (479373/1000000)⟩, ⟨479, true, (56881/500000)⟩, ⟨137, false, (478631/1000000)⟩, ⟨56, false, (567563/1000000)⟩, ⟨236, true, (6399/50000)⟩, ⟨568, true, (104057/500000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 28, 30, 31, 33, 35, 36, 37, 39, 42, 45, 46, 49, 50, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 115, 116, 117, 118] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 81, [48, 77, 3], ⟨37, false, (620967/1000000)⟩⟩, ⟨.polynomial 27, [10, 11, 62], ⟨37, true, (292879/1000000)⟩⟩, ⟨.polynomial 82, [79, 12, 55], ⟨56, true, (280091/1000000)⟩⟩, ⟨.polynomial 70, [35, 15, 63], ⟨239, true, (86563/200000)⟩⟩, ⟨.polynomial 29, [75, 73, 10], ⟨245, true, (5133/15625)⟩⟩, ⟨.polynomial 71, [33, 73, 32], ⟨245, false, (592157/1000000)⟩⟩, ⟨.polynomial 32, [77, 73, 10], ⟨247, true, (288789/1000000)⟩⟩, ⟨.polynomial 83, [75, 12, 9], ⟨125, true, (459959/1000000)⟩⟩]
def state22 : List Endpoint := [⟨125, true, (459959/1000000)⟩, ⟨247, true, (288789/1000000)⟩, ⟨245, false, (592157/1000000)⟩, ⟨245, true, (5133/15625)⟩, ⟨239, true, (86563/200000)⟩, ⟨56, true, (280091/1000000)⟩, ⟨37, true, (292879/1000000)⟩, ⟨37, false, (620967/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 33, [77, 21, 41], ⟨258, true, (84247/200000)⟩⟩, ⟨.polynomial 35, [71, 70, 17], ⟨137, true, (288713/1000000)⟩⟩, ⟨.polynomial 37, [65, 14, 18], ⟨146, true, (149251/500000)⟩⟩, ⟨.polynomial 72, [15, 40, 61], ⟨469, true, (309551/1000000)⟩⟩, ⟨.polynomial 39, [32, 42], ⟨123, true, (83539/500000)⟩⟩, ⟨.polynomial 40, [33, 41], ⟨234, true, (3337/20000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 82, 91, 40, 90, 5], ⟨578, true, (153033/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 40, 12, 24, 90, 33, 69], ⟨169, true, (178081/1000000)⟩⟩]
def state23 : List Endpoint := [⟨169, true, (178081/1000000)⟩, ⟨578, true, (153033/1000000)⟩, ⟨234, true, (3337/20000)⟩, ⟨123, true, (83539/500000)⟩, ⟨469, true, (309551/1000000)⟩, ⟨146, true, (149251/500000)⟩, ⟨137, true, (288713/1000000)⟩, ⟨258, true, (84247/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [64, 19, 93, 14, 91, 34, 70], ⟨179, true, (121249/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 78, 27, 26, 93, 32, 2], ⟨568, true, (208891/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [49, 71, 28, 95, 40, 75, 42], ⟨478, true, (7029/50000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [65, 20, 30, 93, 100, 92, 15], ⟨236, true, (25811/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [14, 26, 89, 91, 69, 67], ⟨56, false, (565643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 10, 28, 92, 94, 85, 40], ⟨368, true, (115051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [65, 77, 27, 15, 8, 87], ⟨347, true, (61591/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [66, 78, 28, 16, 10, 62], ⟨137, false, (238489/500000)⟩⟩]
def state24 : List Endpoint := [⟨137, false, (238489/500000)⟩, ⟨347, true, (61591/250000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨56, false, (565643/1000000)⟩, ⟨236, true, (25811/200000)⟩, ⟨478, true, (7029/50000)⟩, ⟨568, true, (208891/1000000)⟩, ⟨179, true, (121249/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [67, 79, 29, 17, 94, 38], ⟨479, true, (7161/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [67, 13, 37, 96, 68, 39], ⟨146, false, (22339/40000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [66, 27, 38, 39, 106, 47, 101], ⟨16, true, (150707/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [66, 82, 17, 4, 13, 70], ⟨247, false, (238539/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [67, 83, 18, 5, 67], ⟨347, false, (247391/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [68, 84, 19, 6, 64, 65], ⟨457, false, (102603/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [67, 32, 20, 33, 111, 53, 110], ⟨27, true, (18263/100000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 39, 92, 93, 94, 34], ⟨356, true, (167003/1000000)⟩⟩]
def state25 : List Endpoint := [⟨356, true, (167003/1000000)⟩, ⟨27, true, (18263/100000)⟩, ⟨457, false, (102603/500000)⟩, ⟨347, false, (247391/500000)⟩, ⟨247, false, (238539/500000)⟩, ⟨16, true, (150707/1000000)⟩, ⟨146, false, (22339/40000)⟩, ⟨479, true, (7161/62500)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨356, true, (167003/1000000)⟩, ⟨27, true, (18263/100000)⟩, ⟨457, false, (102603/500000)⟩, ⟨347, false, (247391/500000)⟩, ⟨247, false, (238539/500000)⟩, ⟨16, true, (150707/1000000)⟩, ⟨146, false, (22339/40000)⟩, ⟨479, true, (7161/62500)⟩, ⟨137, false, (238489/500000)⟩, ⟨347, true, (61591/250000)⟩, ⟨368, true, (115051/1000000)⟩, ⟨56, false, (565643/1000000)⟩, ⟨236, true, (25811/200000)⟩, ⟨478, true, (7029/50000)⟩, ⟨568, true, (208891/1000000)⟩, ⟨179, true, (121249/1000000)⟩, ⟨169, true, (178081/1000000)⟩, ⟨578, true, (153033/1000000)⟩, ⟨137, true, (288713/1000000)⟩, ⟨125, true, (459959/1000000)⟩, ⟨247, true, (288789/1000000)⟩, ⟨245, true, (5133/15625)⟩, ⟨56, true, (280091/1000000)⟩, ⟨37, true, (292879/1000000)⟩, ⟨279, true, (96289/500000)⟩, ⟨157, true, (14297/125000)⟩, ⟨357, true, (5079/31250)⟩, ⟨467, true, (102789/1000000)⟩, ⟨167, true, (102713/1000000)⟩, ⟨36, true, (26447/250000)⟩, ⟨269, true, (42367/200000)⟩, ⟨358, true, (58013/500000)⟩, ⟨569, true, (314633/1000000)⟩, ⟨148, true, (323499/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 24, 25, 27, 29, 30, 32, 34, 35, 36, 40, 41, 44, 47, 48, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 28, 61, 62, 64, 33, 13], ⟨468, true, (147219/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 29, 28, 56, 57, 55, 33], ⟨579, true, (129907/1000000)⟩⟩, ⟨.polynomial 73, [3, 79, 70], ⟨25, true, (36863/100000)⟩⟩, ⟨.polynomial 45, [81, 77, 2], ⟨48, true, (333219/1000000)⟩⟩, ⟨.polynomial 74, [9, 78, 56], ⟨18, true, (336707/1000000)⟩⟩, ⟨.polynomial 46, [17, 74, 5], ⟨235, true, (194529/500000)⟩⟩, ⟨.polynomial 47, [18, 73, 67], ⟨237, true, (63011/200000)⟩⟩, ⟨.polynomial 75, [19, 37, 67], ⟨239, true, (43389/100000)⟩⟩]
def state26 : List Endpoint := [⟨239, true, (43389/100000)⟩, ⟨237, true, (63011/200000)⟩, ⟨235, true, (194529/500000)⟩, ⟨18, true, (336707/1000000)⟩, ⟨48, true, (333219/1000000)⟩, ⟨25, true, (36863/100000)⟩, ⟨579, true, (129907/1000000)⟩, ⟨468, true, (147219/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 76, [76, 32, 6], ⟨259, true, (83097/200000)⟩⟩, ⟨.polynomial 50, [18, 68, 16], ⟨349, true, (22697/50000)⟩⟩, ⟨.polynomial 51, [36, 69, 8], ⟨359, true, (77087/200000)⟩⟩, ⟨.polynomial 52, [73, 21, 63], ⟨138, true, (301051/1000000)⟩⟩, ⟨.polynomial 53, [74, 72, 28], ⟨139, true, (364081/1000000)⟩⟩, ⟨.polynomial 54, [68, 26, 64], ⟨148, true, (16329/50000)⟩⟩, ⟨.polynomial 55, [41, 21, 64], ⟨469, true, (62073/200000)⟩⟩, ⟨.polynomial 56, [40, 32, 66], ⟨158, true, (360409/1000000)⟩⟩]
def state27 : List Endpoint := [⟨158, true, (360409/1000000)⟩, ⟨469, true, (62073/200000)⟩, ⟨148, true, (16329/50000)⟩, ⟨139, true, (364081/1000000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨359, true, (77087/200000)⟩, ⟨349, true, (22697/50000)⟩, ⟨259, true, (83097/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 57, [69, 14, 66], ⟨569, true, (315907/1000000)⟩⟩, ⟨.polynomial 6, [98, 48, 96, 90, 62], ⟨38, true, (25011/250000)⟩⟩, ⟨.polynomial 8, [84, 6, 82, 81, 57], ⟨358, true, (116057/1000000)⟩⟩, ⟨.polynomial 14, [84, 73, 6, 77, 56], ⟨149, true, (62469/500000)⟩⟩, ⟨.polynomial 59, [91, 34, 89, 19, 54], ⟨268, true, (4843/40000)⟩⟩, ⟨.polynomial 60, [92, 4, 90, 6, 55], ⟨269, true, (212929/1000000)⟩⟩, ⟨.polynomial 62, [76, 51, 9, 44, 11, 27, 59], ⟨69, true, (96921/500000)⟩⟩, ⟨.polynomial 77, [52, 91, 84, 20, 46, 92, 68], ⟨67, true, (94767/1000000)⟩⟩]
def state28 : List Endpoint := [⟨67, true, (94767/1000000)⟩, ⟨69, true, (96921/500000)⟩, ⟨269, true, (212929/1000000)⟩, ⟨268, true, (4843/40000)⟩, ⟨149, true, (62469/500000)⟩, ⟨358, true, (116057/1000000)⟩, ⟨38, true, (25011/250000)⟩, ⟨569, true, (315907/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 78, [34, 21, 98, 18, 6, 93, 65], ⟨36, true, (53349/500000)⟩⟩, ⟨.polynomial 63, [87, 93, 86, 44, 43, 94, 70], ⟨167, true, (103953/1000000)⟩⟩, ⟨.polynomial 18, [91, 93, 81, 38, 44, 97, 29], ⟨126, true, (208969/1000000)⟩⟩, ⟨.polynomial 21, [48, 87, 96, 17, 98, 16, 71], ⟨456, true, (144243/1000000)⟩⟩, ⟨.polynomial 64, [100, 87, 83, 20, 48, 15, 66], ⟨127, true, (25531/100000)⟩⟩, ⟨.polynomial 65, [100, 88, 96, 19, 49, 89, 73], ⟨467, true, (103219/1000000)⟩⟩, ⟨.polynomial 79, [30, 85, 83, 95, 91, 88, 36], ⟨357, true, (32789/200000)⟩⟩, ⟨.polynomial 80, [52, 46, 87, 2, 22, 86, 73], ⟨157, true, (58309/500000)⟩⟩]
def state29 : List Endpoint := [⟨157, true, (58309/500000)⟩, ⟨357, true, (32789/200000)⟩, ⟨467, true, (103219/1000000)⟩, ⟨127, true, (25531/100000)⟩, ⟨456, true, (144243/1000000)⟩, ⟨126, true, (208969/1000000)⟩, ⟨167, true, (103953/1000000)⟩, ⟨36, true, (53349/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 66, [16, 92, 20, 15, 13, 48, 69], ⟨689, true, (6813/40000)⟩⟩, ⟨.polynomial 67, [54, 83, 102, 40, 104, 31, 67], ⟨279, true, (38963/200000)⟩⟩, ⟨.polynomial 81, [82, 111, 3], ⟨37, false, (12391/20000)⟩⟩, ⟨.polynomial 27, [10, 11, 96], ⟨37, true, (58893/200000)⟩⟩, ⟨.polynomial 82, [113, 12, 89], ⟨56, true, (280767/1000000)⟩⟩, ⟨.polynomial 70, [49, 15, 97], ⟨239, true, (54373/125000)⟩⟩, ⟨.polynomial 29, [109, 107, 10], ⟨245, true, (330243/1000000)⟩⟩, ⟨.polynomial 71, [43, 107, 41], ⟨245, false, (147321/250000)⟩⟩]
def state30 : List Endpoint := [⟨245, false, (147321/250000)⟩, ⟨245, true, (330243/1000000)⟩, ⟨239, true, (54373/125000)⟩, ⟨56, true, (280767/1000000)⟩, ⟨37, true, (58893/200000)⟩, ⟨37, false, (12391/20000)⟩, ⟨279, true, (38963/200000)⟩, ⟨689, true, (6813/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨245, false, (147321/250000)⟩, ⟨245, true, (330243/1000000)⟩, ⟨239, true, (54373/125000)⟩, ⟨56, true, (280767/1000000)⟩, ⟨37, true, (58893/200000)⟩, ⟨37, false, (12391/20000)⟩, ⟨279, true, (38963/200000)⟩, ⟨689, true, (6813/40000)⟩, ⟨157, true, (58309/500000)⟩, ⟨357, true, (32789/200000)⟩, ⟨467, true, (103219/1000000)⟩, ⟨127, true, (25531/100000)⟩, ⟨456, true, (144243/1000000)⟩, ⟨126, true, (208969/1000000)⟩, ⟨167, true, (103953/1000000)⟩, ⟨36, true, (53349/500000)⟩, ⟨67, true, (94767/1000000)⟩, ⟨69, true, (96921/500000)⟩, ⟨269, true, (212929/1000000)⟩, ⟨268, true, (4843/40000)⟩, ⟨149, true, (62469/500000)⟩, ⟨358, true, (116057/1000000)⟩, ⟨569, true, (315907/1000000)⟩, ⟨148, true, (16329/50000)⟩, ⟨139, true, (364081/1000000)⟩, ⟨138, true, (301051/1000000)⟩, ⟨237, true, (63011/200000)⟩, ⟨18, true, (336707/1000000)⟩, ⟨48, true, (333219/1000000)⟩, ⟨25, true, (36863/100000)⟩, ⟨468, true, (147219/1000000)⟩, ⟨356, true, (167003/1000000)⟩, ⟨27, true, (18263/100000)⟩, ⟨247, false, (238539/500000)⟩, ⟨479, true, (7161/62500)⟩, ⟨137, false, (238489/500000)⟩, ⟨56, false, (565643/1000000)⟩, ⟨568, true, (208891/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 26, 27, 28, 33, 35, 36, 37, 39, 40, 41, 44, 47, 48, 51, 54, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 32, [75, 71, 10], ⟨247, true, (289219/1000000)⟩⟩, ⟨.polynomial 83, [73, 12, 9], ⟨125, true, (14529/31250)⟩⟩, ⟨.polynomial 33, [75, 21, 39], ⟨258, true, (211483/500000)⟩⟩, ⟨.polynomial 35, [69, 68, 17], ⟨137, true, (289953/1000000)⟩⟩, ⟨.polynomial 37, [63, 14, 18], ⟨146, true, (75043/250000)⟩⟩, ⟨.polynomial 72, [15, 39, 59], ⟨469, true, (62159/200000)⟩⟩, ⟨.polynomial 39, [32, 41], ⟨123, true, (168159/1000000)⟩⟩, ⟨.polynomial 40, [33, 40], ⟨234, true, (2627/15625)⟩⟩]
def state31 : List Endpoint := [⟨234, true, (2627/15625)⟩, ⟨123, true, (168159/1000000)⟩, ⟨469, true, (62159/200000)⟩, ⟨146, true, (75043/250000)⟩, ⟨137, true, (289953/1000000)⟩, ⟨258, true, (211483/500000)⟩, ⟨125, true, (14529/31250)⟩, ⟨247, true, (289219/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [61, 80, 89, 40, 88, 5], ⟨578, true, (15327/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [61, 40, 12, 24, 88, 33, 67], ⟨169, true, (35967/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [62, 19, 91, 14, 89, 34, 68], ⟨179, true, (60881/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 76, 27, 26, 91, 32, 2], ⟨568, true, (10461/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [48, 69, 28, 93, 40, 73, 42], ⟨478, true, (141409/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [63, 20, 30, 91, 98, 90, 15], ⟨236, true, (64643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [14, 26, 87, 89, 67, 65], ⟨56, false, (70637/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [62, 10, 28, 90, 92, 83, 40], ⟨368, true, (4603/40000)⟩⟩]
def state32 : List Endpoint := [⟨368, true, (4603/40000)⟩, ⟨56, false, (70637/125000)⟩, ⟨236, true, (64643/500000)⟩, ⟨478, true, (141409/1000000)⟩, ⟨568, true, (10461/50000)⟩, ⟨179, true, (60881/500000)⟩, ⟨169, true, (35967/200000)⟩, ⟨578, true, (15327/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [63, 75, 27, 15, 8, 85], ⟨347, true, (6171/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [64, 76, 28, 16, 10, 60], ⟨137, false, (476433/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [65, 77, 29, 17, 92, 38], ⟨479, true, (57431/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [65, 13, 37, 94, 66, 39], ⟨146, false, (557309/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [64, 27, 38, 39, 104, 47, 99], ⟨16, true, (38051/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [64, 80, 17, 4, 13, 68], ⟨247, false, (237851/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 3,4, true⟩, [65, 81, 18, 5, 65], ⟨347, false, (246771/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [66, 82, 19, 6, 62, 63], ⟨457, false, (204773/1000000)⟩⟩]
def state33 : List Endpoint := [⟨457, false, (204773/1000000)⟩, ⟨347, false, (246771/500000)⟩, ⟨247, false, (237851/500000)⟩, ⟨16, true, (38051/250000)⟩, ⟨146, false, (557309/1000000)⟩, ⟨479, true, (57431/500000)⟩, ⟨137, false, (476433/1000000)⟩, ⟨347, true, (6171/25000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [65, 32, 20, 33, 109, 53, 108], ⟨27, true, (184181/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [7, 39, 90, 91, 92, 34], ⟨356, true, (167471/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [8, 40, 91, 92, 94, 49, 13], ⟨468, true, (37011/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [7, 41, 37, 86, 87, 85, 49], ⟨579, true, (130197/1000000)⟩⟩, ⟨.polynomial 73, [3, 109, 100], ⟨25, true, (370181/1000000)⟩⟩, ⟨.polynomial 45, [111, 107, 2], ⟨48, true, (83511/250000)⟩⟩, ⟨.polynomial 74, [9, 108, 86], ⟨18, true, (84551/250000)⟩⟩, ⟨.polynomial 46, [17, 104, 5], ⟨235, true, (389757/1000000)⟩⟩]
def state34 : List Endpoint := [⟨235, true, (389757/1000000)⟩, ⟨18, true, (84551/250000)⟩, ⟨48, true, (83511/250000)⟩, ⟨25, true, (370181/1000000)⟩, ⟨579, true, (130197/1000000)⟩, ⟨468, true, (37011/250000)⟩, ⟨356, true, (167471/1000000)⟩, ⟨27, true, (184181/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨235, true, (389757/1000000)⟩, ⟨18, true, (84551/250000)⟩, ⟨48, true, (83511/250000)⟩, ⟨25, true, (370181/1000000)⟩, ⟨579, true, (130197/1000000)⟩, ⟨468, true, (37011/250000)⟩, ⟨356, true, (167471/1000000)⟩, ⟨27, true, (184181/1000000)⟩, ⟨457, false, (204773/1000000)⟩, ⟨347, false, (246771/500000)⟩, ⟨247, false, (237851/500000)⟩, ⟨16, true, (38051/250000)⟩, ⟨146, false, (557309/1000000)⟩, ⟨479, true, (57431/500000)⟩, ⟨347, true, (6171/25000)⟩, ⟨368, true, (4603/40000)⟩, ⟨56, false, (70637/125000)⟩, ⟨236, true, (64643/500000)⟩, ⟨478, true, (141409/1000000)⟩, ⟨568, true, (10461/50000)⟩, ⟨179, true, (60881/500000)⟩, ⟨169, true, (35967/200000)⟩, ⟨578, true, (15327/100000)⟩, ⟨137, true, (289953/1000000)⟩, ⟨125, true, (14529/31250)⟩, ⟨247, true, (289219/1000000)⟩, ⟨245, true, (330243/1000000)⟩, ⟨56, true, (280767/1000000)⟩, ⟨37, true, (58893/200000)⟩, ⟨279, true, (38963/200000)⟩, ⟨157, true, (58309/500000)⟩, ⟨357, true, (32789/200000)⟩, ⟨467, true, (103219/1000000)⟩, ⟨36, true, (53349/500000)⟩, ⟨269, true, (212929/1000000)⟩, ⟨358, true, (116057/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 28, 30, 31, 33, 35, 36, 38, 40, 41, 42, 47, 50, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 47, [17, 69, 63], ⟨237, true, (157643/500000)⟩⟩, ⟨.polynomial 75, [18, 35, 63], ⟨239, true, (87043/200000)⟩⟩, ⟨.polynomial 76, [72, 31, 6], ⟨259, true, (104503/250000)⟩⟩, ⟨.polynomial 50, [17, 64, 16], ⟨349, true, (227351/500000)⟩⟩, ⟨.polynomial 51, [35, 65, 8], ⟨359, true, (193571/500000)⟩⟩, ⟨.polynomial 52, [69, 20, 59], ⟨138, true, (12043/40000)⟩⟩, ⟨.polynomial 53, [70, 68, 27], ⟨139, true, (73167/200000)⟩⟩, ⟨.polynomial 54, [64, 25, 60], ⟨148, true, (327409/1000000)⟩⟩]
def state35 : List Endpoint := [⟨148, true, (327409/1000000)⟩, ⟨139, true, (73167/200000)⟩, ⟨138, true, (12043/40000)⟩, ⟨359, true, (193571/500000)⟩, ⟨349, true, (227351/500000)⟩, ⟨259, true, (104503/250000)⟩, ⟨239, true, (87043/200000)⟩, ⟨237, true, (157643/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 55, [40, 21, 60], ⟨469, true, (311081/1000000)⟩⟩, ⟨.polynomial 56, [39, 31, 62], ⟨158, true, (45361/125000)⟩⟩, ⟨.polynomial 57, [65, 14, 62], ⟨569, true, (316197/1000000)⟩⟩, ⟨.polynomial 6, [94, 46, 92, 86, 58], ⟨38, true, (6253/62500)⟩⟩, ⟨.polynomial 8, [80, 6, 78, 77, 53], ⟨358, true, (5803/50000)⟩⟩, ⟨.polynomial 14, [80, 69, 6, 73, 52], ⟨149, true, (62593/500000)⟩⟩, ⟨.polynomial 59, [87, 33, 85, 19, 50], ⟨268, true, (30367/250000)⟩⟩, ⟨.polynomial 60, [88, 4, 86, 6, 51], ⟨269, true, (213271/1000000)⟩⟩]
def state36 : List Endpoint := [⟨269, true, (213271/1000000)⟩, ⟨268, true, (30367/250000)⟩, ⟨149, true, (62593/500000)⟩, ⟨358, true, (5803/50000)⟩, ⟨38, true, (6253/62500)⟩, ⟨569, true, (316197/1000000)⟩, ⟨158, true, (45361/125000)⟩, ⟨469, true, (311081/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 62, [72, 49, 9, 43, 11, 27, 55], ⟨69, true, (24467/125000)⟩⟩, ⟨.polynomial 77, [50, 87, 80, 20, 45, 88, 64], ⟨67, true, (95267/1000000)⟩⟩, ⟨.polynomial 78, [33, 21, 94, 18, 6, 89, 61], ⟨36, true, (21401/200000)⟩⟩, ⟨.polynomial 63, [83, 89, 82, 43, 42, 90, 66], ⟨167, true, (1309/12500)⟩⟩, ⟨.polynomial 18, [87, 89, 77, 37, 43, 93, 29], ⟨126, true, (209771/1000000)⟩⟩, ⟨.polynomial 21, [47, 83, 92, 17, 94, 16, 67], ⟨456, true, (72381/500000)⟩⟩, ⟨.polynomial 64, [96, 83, 79, 20, 47, 15, 62], ⟨127, true, (256267/1000000)⟩⟩, ⟨.polynomial 65, [96, 84, 92, 19, 48, 85, 69], ⟨467, true, (51683/500000)⟩⟩]
def state37 : List Endpoint := [⟨467, true, (51683/500000)⟩, ⟨127, true, (256267/1000000)⟩, ⟨456, true, (72381/500000)⟩, ⟨126, true, (209771/1000000)⟩, ⟨167, true, (1309/12500)⟩, ⟨36, true, (21401/200000)⟩, ⟨67, true, (95267/1000000)⟩, ⟨69, true, (24467/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 79, [30, 81, 79, 91, 87, 84, 36], ⟨357, true, (82183/500000)⟩⟩, ⟨.polynomial 80, [51, 45, 83, 2, 22, 82, 69], ⟨157, true, (117421/1000000)⟩⟩, ⟨.polynomial 66, [16, 88, 20, 15, 13, 47, 65], ⟨689, true, (17093/100000)⟩⟩, ⟨.polynomial 67, [53, 79, 98, 40, 100, 31, 63], ⟨279, true, (489/2500)⟩⟩, ⟨.polynomial 81, [78, 107, 3], ⟨37, false, (619129/1000000)⟩⟩, ⟨.polynomial 27, [10, 11, 92], ⟨37, true, (36909/125000)⟩⟩, ⟨.polynomial 82, [109, 12, 85], ⟨56, true, (281267/1000000)⟩⟩, ⟨.polynomial 70, [48, 15, 93], ⟨239, true, (435557/1000000)⟩⟩]
def state38 : List Endpoint := [⟨239, true, (435557/1000000)⟩, ⟨56, true, (281267/1000000)⟩, ⟨37, true, (36909/125000)⟩, ⟨37, false, (619129/1000000)⟩, ⟨279, true, (489/2500)⟩, ⟨689, true, (17093/100000)⟩, ⟨157, true, (117421/1000000)⟩, ⟨357, true, (82183/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨239, true, (435557/1000000)⟩, ⟨56, true, (281267/1000000)⟩, ⟨37, true, (36909/125000)⟩, ⟨37, false, (619129/1000000)⟩, ⟨279, true, (489/2500)⟩, ⟨689, true, (17093/100000)⟩, ⟨157, true, (117421/1000000)⟩, ⟨357, true, (82183/500000)⟩, ⟨467, true, (51683/500000)⟩, ⟨127, true, (256267/1000000)⟩, ⟨456, true, (72381/500000)⟩, ⟨126, true, (209771/1000000)⟩, ⟨167, true, (1309/12500)⟩, ⟨36, true, (21401/200000)⟩, ⟨67, true, (95267/1000000)⟩, ⟨69, true, (24467/125000)⟩, ⟨269, true, (213271/1000000)⟩, ⟨268, true, (30367/250000)⟩, ⟨149, true, (62593/500000)⟩, ⟨358, true, (5803/50000)⟩, ⟨38, true, (6253/62500)⟩, ⟨569, true, (316197/1000000)⟩, ⟨148, true, (327409/1000000)⟩, ⟨139, true, (73167/200000)⟩, ⟨138, true, (12043/40000)⟩, ⟨237, true, (157643/500000)⟩, ⟨18, true, (84551/250000)⟩, ⟨48, true, (83511/250000)⟩, ⟨25, true, (370181/1000000)⟩, ⟨468, true, (37011/250000)⟩, ⟨356, true, (167471/1000000)⟩, ⟨27, true, (184181/1000000)⟩, ⟨457, false, (204773/1000000)⟩, ⟨247, false, (237851/500000)⟩, ⟨479, true, (57431/500000)⟩, ⟨56, false, (70637/125000)⟩, ⟨568, true, (10461/50000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 31, 33, 34, 35, 37, 38, 39, 40, 42, 45, 48, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 29, [74, 72, 10], ⟨245, true, (165381/500000)⟩⟩, ⟨.polynomial 71, [34, 72, 33], ⟨245, false, (23499/40000)⟩⟩, ⟨.polynomial 32, [76, 72, 10], ⟨247, true, (144683/500000)⟩⟩, ⟨.polynomial 83, [74, 12, 9], ⟨125, true, (7292/15625)⟩⟩, ⟨.polynomial 33, [76, 21, 40], ⟨258, true, (52961/125000)⟩⟩, ⟨.polynomial 35, [70, 69, 17], ⟨137, true, (1817/6250)⟩⟩, ⟨.polynomial 37, [64, 14, 18], ⟨146, true, (150543/500000)⟩⟩, ⟨.polynomial 72, [15, 41, 60], ⟨469, true, (77807/250000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (77807/250000)⟩, ⟨146, true, (150543/500000)⟩, ⟨137, true, (1817/6250)⟩, ⟨258, true, (52961/125000)⟩, ⟨125, true, (7292/15625)⟩, ⟨247, true, (144683/500000)⟩, ⟨245, false, (23499/40000)⟩, ⟨245, true, (165381/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [33, 41], ⟨234, true, (6747/40000)⟩⟩, ⟨.polynomial 84, [0], ⟨123, true, (6747/40000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [62, 81, 90, 41, 89, 5], ⟨578, true, (153369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [62, 41, 12, 24, 89, 34, 68], ⟨169, true, (22569/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [63, 19, 92, 14, 90, 35, 69], ⟨179, true, (121949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [16, 77, 27, 26, 92, 32, 2], ⟨568, true, (209321/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [49, 70, 28, 94, 41, 74, 43], ⟨478, true, (4429/31250)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [64, 20, 30, 92, 98, 91, 15], ⟨236, true, (64673/500000)⟩⟩]
def state40 : List Endpoint := [⟨236, true, (64673/500000)⟩, ⟨478, true, (4429/31250)⟩, ⟨568, true, (209321/1000000)⟩, ⟨179, true, (121949/1000000)⟩, ⟨169, true, (22569/125000)⟩, ⟨578, true, (153369/1000000)⟩, ⟨123, true, (6747/40000)⟩, ⟨234, true, (6747/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [14, 26, 88, 90, 68, 66], ⟨56, false, (564749/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [63, 10, 28, 91, 93, 84, 41], ⟨368, true, (115077/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [64, 76, 27, 15, 9, 86], ⟨347, true, (123507/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [65, 77, 28, 16, 9, 61], ⟨137, false, (476231/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [66, 78, 29, 17, 93, 38], ⟨479, true, (22993/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [66, 13, 37, 95, 67, 39], ⟨146, false, (556941/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [65, 27, 38, 39, 104, 48, 100], ⟨16, true, (152663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [65, 81, 17, 4, 14, 69], ⟨247, false, (474877/1000000)⟩⟩]
def state41 : List Endpoint := [⟨247, false, (474877/1000000)⟩, ⟨16, true, (152663/1000000)⟩, ⟨146, false, (556941/1000000)⟩, ⟨479, true, (22993/200000)⟩, ⟨137, false, (476231/1000000)⟩, ⟨347, true, (123507/500000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨56, false, (564749/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [66, 82, 18, 5, 62, 63], ⟨457, false, (40901/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [65, 31, 19, 32, 108, 53, 107], ⟨27, true, (23117/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 38, 90, 91, 92, 33], ⟨356, true, (20953/125000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 39, 91, 92, 94, 49, 12], ⟨468, true, (148291/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 40, 36, 86, 87, 85, 49], ⟨579, true, (13027/100000)⟩⟩, ⟨.polynomial 73, [3, 109, 100], ⟨25, true, (46367/125000)⟩⟩, ⟨.polynomial 45, [111, 107, 2], ⟨48, true, (334291/1000000)⟩⟩, ⟨.polynomial 74, [8, 108, 86], ⟨18, true, (338663/1000000)⟩⟩]
def state42 : List Endpoint := [⟨18, true, (338663/1000000)⟩, ⟨48, true, (334291/1000000)⟩, ⟨25, true, (46367/125000)⟩, ⟨579, true, (13027/100000)⟩, ⟨468, true, (148291/1000000)⟩, ⟨356, true, (20953/125000)⟩, ⟨27, true, (23117/125000)⟩, ⟨457, false, (40901/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨18, true, (338663/1000000)⟩, ⟨48, true, (334291/1000000)⟩, ⟨25, true, (46367/125000)⟩, ⟨579, true, (13027/100000)⟩, ⟨468, true, (148291/1000000)⟩, ⟨356, true, (20953/125000)⟩, ⟨27, true, (23117/125000)⟩, ⟨457, false, (40901/200000)⟩, ⟨247, false, (474877/1000000)⟩, ⟨16, true, (152663/1000000)⟩, ⟨146, false, (556941/1000000)⟩, ⟨479, true, (22993/200000)⟩, ⟨347, true, (123507/500000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨56, false, (564749/1000000)⟩, ⟨236, true, (64673/500000)⟩, ⟨478, true, (4429/31250)⟩, ⟨568, true, (209321/1000000)⟩, ⟨179, true, (121949/1000000)⟩, ⟨169, true, (22569/125000)⟩, ⟨578, true, (153369/1000000)⟩, ⟨137, true, (1817/6250)⟩, ⟨125, true, (7292/15625)⟩, ⟨247, true, (144683/500000)⟩, ⟨245, true, (165381/500000)⟩, ⟨56, true, (281267/1000000)⟩, ⟨37, true, (36909/125000)⟩, ⟨279, true, (489/2500)⟩, ⟨157, true, (117421/1000000)⟩, ⟨357, true, (82183/500000)⟩, ⟨467, true, (51683/500000)⟩, ⟨36, true, (21401/200000)⟩, ⟨269, true, (213271/1000000)⟩, ⟨38, true, (6253/62500)⟩, ⟨456, false, (273533/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 28, 29, 31, 33, 34, 36, 38, 39, 40, 45, 48, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 46, [15, 69, 5], ⟨235, true, (38997/100000)⟩⟩, ⟨.polynomial 47, [16, 68, 62], ⟨237, true, (157673/500000)⟩⟩, ⟨.polynomial 75, [17, 34, 62], ⟨239, true, (435617/1000000)⟩⟩, ⟨.polynomial 76, [71, 30, 6], ⟨259, true, (41887/100000)⟩⟩, ⟨.polynomial 50, [16, 63, 15], ⟨349, true, (454979/1000000)⟩⟩, ⟨.polynomial 51, [34, 64, 8], ⟨359, true, (96909/250000)⟩⟩, ⟨.polynomial 52, [68, 19, 58], ⟨138, true, (301077/1000000)⟩⟩, ⟨.polynomial 53, [69, 67, 26], ⟨139, true, (45819/125000)⟩⟩]
def state43 : List Endpoint := [⟨139, true, (45819/125000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨359, true, (96909/250000)⟩, ⟨349, true, (454979/1000000)⟩, ⟨259, true, (41887/100000)⟩, ⟨239, true, (435617/1000000)⟩, ⟨237, true, (157673/500000)⟩, ⟨235, true, (38997/100000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 54, [63, 24, 59], ⟨148, true, (20483/62500)⟩⟩, ⟨.polynomial 55, [39, 20, 59], ⟨469, true, (311331/1000000)⟩⟩, ⟨.polynomial 56, [38, 30, 61], ⟨158, true, (36379/100000)⟩⟩, ⟨.polynomial 57, [64, 14, 61], ⟨569, true, (31627/100000)⟩⟩, ⟨.polynomial 8, [78, 5, 76, 75, 51], ⟨358, true, (116061/1000000)⟩⟩, ⟨.polynomial 14, [78, 67, 5, 71, 50], ⟨149, true, (125287/1000000)⟩⟩, ⟨.polynomial 59, [85, 31, 83, 18, 48], ⟨268, true, (60793/500000)⟩⟩, ⟨.polynomial 60, [86, 3, 84, 5, 49], ⟨269, true, (213381/1000000)⟩⟩]
def state44 : List Endpoint := [⟨269, true, (213381/1000000)⟩, ⟨268, true, (60793/500000)⟩, ⟨149, true, (125287/1000000)⟩, ⟨358, true, (116061/1000000)⟩, ⟨569, true, (31627/100000)⟩, ⟨158, true, (36379/100000)⟩, ⟨469, true, (311331/1000000)⟩, ⟨148, true, (20483/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 62, [70, 47, 8, 41, 10, 25, 53], ⟨69, true, (12281/62500)⟩⟩, ⟨.polynomial 77, [48, 85, 78, 19, 43, 86, 62], ⟨67, true, (95497/1000000)⟩⟩, ⟨.polynomial 78, [31, 20, 92, 17, 51, 87, 59], ⟨36, true, (21427/200000)⟩⟩, ⟨.polynomial 63, [81, 87, 80, 41, 40, 88, 64], ⟨167, true, (13129/125000)⟩⟩, ⟨.polynomial 21, [44, 80, 89, 15, 91, 14, 64], ⟨456, true, (144921/1000000)⟩⟩, ⟨.polynomial 64, [93, 80, 76, 18, 44, 13, 59], ⟨127, true, (25663/100000)⟩⟩, ⟨.polynomial 65, [93, 81, 89, 17, 45, 82, 66], ⟨467, true, (51709/500000)⟩⟩, ⟨.polynomial 79, [28, 78, 76, 88, 84, 81, 33], ⟨357, true, (329/2000)⟩⟩]
def state45 : List Endpoint := [⟨357, true, (329/2000)⟩, ⟨467, true, (51709/500000)⟩, ⟨127, true, (25663/100000)⟩, ⟨456, true, (144921/1000000)⟩, ⟨167, true, (13129/125000)⟩, ⟨36, true, (21427/200000)⟩, ⟨67, true, (95497/1000000)⟩, ⟨69, true, (12281/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 80, [48, 42, 80, 2, 20, 79, 66], ⟨157, true, (117693/1000000)⟩⟩, ⟨.polynomial 66, [14, 85, 18, 13, 12, 44, 62], ⟨689, true, (85573/500000)⟩⟩, ⟨.polynomial 67, [50, 76, 95, 37, 97, 29, 60], ⟨279, true, (48959/250000)⟩⟩, ⟨.polynomial 81, [75, 104, 3], ⟨37, false, (123799/200000)⟩⟩, ⟨.polynomial 27, [9, 10, 89], ⟨37, true, (18477/62500)⟩⟩, ⟨.polynomial 82, [106, 11, 82], ⟨56, true, (281497/1000000)⟩⟩, ⟨.polynomial 70, [45, 14, 90], ⟨239, true, (435727/1000000)⟩⟩, ⟨.polynomial 29, [102, 100, 10], ⟨245, true, (330921/1000000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (330921/1000000)⟩, ⟨239, true, (435727/1000000)⟩, ⟨56, true, (281497/1000000)⟩, ⟨37, true, (18477/62500)⟩, ⟨37, false, (123799/200000)⟩, ⟨279, true, (48959/250000)⟩, ⟨689, true, (85573/500000)⟩, ⟨157, true, (117693/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 71, [40, 100, 39], ⟨245, false, (293191/500000)⟩⟩, ⟨.polynomial 32, [104, 100, 10], ⟨247, true, (144709/500000)⟩⟩, ⟨.polynomial 83, [102, 12, 9], ⟨125, true, (467323/1000000)⟩⟩, ⟨.polynomial 33, [104, 20, 52], ⟨258, true, (423907/1000000)⟩⟩, ⟨.polynomial 35, [98, 97, 16], ⟨137, true, (36379/125000)⟩⟩, ⟨.polynomial 72, [14, 48, 87], ⟨469, true, (311383/1000000)⟩⟩, ⟨.polynomial 40, [36, 46], ⟨234, true, (84481/500000)⟩⟩, ⟨.polynomial 84, [0], ⟨123, true, (84481/500000)⟩⟩]
def state47 : List Endpoint := [⟨123, true, (84481/500000)⟩, ⟨234, true, (84481/500000)⟩, ⟨469, true, (311383/1000000)⟩, ⟨137, true, (36379/125000)⟩, ⟨258, true, (423907/1000000)⟩, ⟨125, true, (467323/1000000)⟩, ⟨247, true, (144709/500000)⟩, ⟨245, false, (293191/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨123, true, (84481/500000)⟩, ⟨234, true, (84481/500000)⟩, ⟨469, true, (311383/1000000)⟩, ⟨137, true, (36379/125000)⟩, ⟨258, true, (423907/1000000)⟩, ⟨125, true, (467323/1000000)⟩, ⟨247, true, (144709/500000)⟩, ⟨245, false, (293191/500000)⟩, ⟨245, true, (330921/1000000)⟩, ⟨239, true, (435727/1000000)⟩, ⟨56, true, (281497/1000000)⟩, ⟨37, true, (18477/62500)⟩, ⟨37, false, (123799/200000)⟩, ⟨279, true, (48959/250000)⟩, ⟨689, true, (85573/500000)⟩, ⟨157, true, (117693/1000000)⟩, ⟨357, true, (329/2000)⟩, ⟨467, true, (51709/500000)⟩, ⟨127, true, (25663/100000)⟩, ⟨456, true, (144921/1000000)⟩, ⟨167, true, (13129/125000)⟩, ⟨36, true, (21427/200000)⟩, ⟨67, true, (95497/1000000)⟩, ⟨69, true, (12281/62500)⟩, ⟨269, true, (213381/1000000)⟩, ⟨268, true, (60793/500000)⟩, ⟨149, true, (125287/1000000)⟩, ⟨358, true, (116061/1000000)⟩, ⟨569, true, (31627/100000)⟩, ⟨148, true, (20483/62500)⟩, ⟨139, true, (45819/125000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨18, true, (338663/1000000)⟩, ⟨48, true, (334291/1000000)⟩, ⟨25, true, (46367/125000)⟩, ⟨468, true, (148291/1000000)⟩, ⟨356, true, (20953/125000)⟩, ⟨27, true, (23117/125000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨56, false, (564749/1000000)⟩, ⟨38, true, (6253/62500)⟩, ⟨456, false, (273533/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 40, 41, 42, 44, 45, 46, 53, 54, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [56, 74, 83, 37, 82, 4], ⟨578, true, (153399/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [56, 37, 11, 22, 82, 31, 62], ⟨169, true, (90427/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 18, 85, 13, 83, 32, 63], ⟨179, true, (4881/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 71, 25, 24, 85, 30, 2], ⟨568, true, (41871/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [43, 64, 26, 87, 37, 68, 39], ⟨478, true, (141839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [58, 19, 28, 85, 91, 84, 14], ⟨236, true, (32341/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [13, 25, 81, 83, 62, 60], ⟨56, false, (564539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [57, 69, 25, 13, 8, 79], ⟨347, true, (123543/500000)⟩⟩]
def state48 : List Endpoint := [⟨347, true, (123543/500000)⟩, ⟨56, false, (564539/1000000)⟩, ⟨236, true, (32341/250000)⟩, ⟨478, true, (141839/1000000)⟩, ⟨568, true, (41871/200000)⟩, ⟨179, true, (4881/40000)⟩, ⟨169, true, (90427/500000)⟩, ⟨578, true, (153399/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [58, 70, 26, 14, 8, 54], ⟨137, false, (476149/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [59, 71, 27, 15, 85, 35], ⟨479, true, (57503/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [59, 12, 34, 87, 60, 36], ⟨146, false, (27841/50000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [58, 25, 35, 36, 96, 43, 92], ⟨16, true, (76403/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [58, 74, 15, 4, 13, 62], ⟨247, false, (94907/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [59, 75, 16, 5, 55, 56], ⟨457, false, (51099/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [58, 29, 17, 30, 100, 48, 99], ⟨27, true, (92643/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [6, 35, 83, 84, 85, 31], ⟨356, true, (167679/1000000)⟩⟩]
def state49 : List Endpoint := [⟨356, true, (167679/1000000)⟩, ⟨27, true, (92643/500000)⟩, ⟨457, false, (51099/250000)⟩, ⟨247, false, (94907/200000)⟩, ⟨16, true, (76403/500000)⟩, ⟨146, false, (27841/50000)⟩, ⟨479, true, (57503/500000)⟩, ⟨137, false, (476149/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [7, 36, 84, 85, 87, 45, 11], ⟨468, true, (29677/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [6, 37, 34, 79, 80, 78, 45], ⟨579, true, (13029/100000)⟩⟩, ⟨.polynomial 73, [3, 101, 92], ⟨25, true, (185643/500000)⟩⟩, ⟨.polynomial 45, [103, 99, 2], ⟨48, true, (66877/200000)⟩⟩, ⟨.polynomial 74, [8, 100, 79], ⟨18, true, (169403/500000)⟩⟩, ⟨.polynomial 46, [15, 96, 5], ⟨235, true, (390043/1000000)⟩⟩, ⟨.polynomial 47, [16, 95, 90], ⟨237, true, (78841/250000)⟩⟩, ⟨.polynomial 75, [17, 47, 90], ⟨239, true, (87149/200000)⟩⟩]
def state50 : List Endpoint := [⟨239, true, (87149/200000)⟩, ⟨237, true, (78841/250000)⟩, ⟨235, true, (390043/1000000)⟩, ⟨18, true, (169403/500000)⟩, ⟨48, true, (66877/200000)⟩, ⟨25, true, (185643/500000)⟩, ⟨579, true, (13029/100000)⟩, ⟨468, true, (29677/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 76, [98, 37, 6], ⟨259, true, (209563/500000)⟩⟩, ⟨.polynomial 50, [17, 91, 15], ⟨349, true, (113773/250000)⟩⟩, ⟨.polynomial 51, [42, 92, 8], ⟨359, true, (38779/100000)⟩⟩, ⟨.polynomial 53, [96, 94, 25], ⟨139, true, (183427/500000)⟩⟩, ⟨.polynomial 54, [90, 23, 86], ⟨148, true, (327839/1000000)⟩⟩, ⟨.polynomial 55, [46, 19, 86], ⟨469, true, (4866/15625)⟩⟩, ⟨.polynomial 56, [45, 29, 88], ⟨158, true, (91023/250000)⟩⟩, ⟨.polynomial 57, [91, 13, 88], ⟨569, true, (31629/100000)⟩⟩]
def state51 : List Endpoint := [⟨569, true, (31629/100000)⟩, ⟨158, true, (91023/250000)⟩, ⟨469, true, (4866/15625)⟩, ⟨148, true, (327839/1000000)⟩, ⟨139, true, (183427/500000)⟩, ⟨359, true, (38779/100000)⟩, ⟨349, true, (113773/250000)⟩, ⟨259, true, (209563/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨569, true, (31629/100000)⟩, ⟨158, true, (91023/250000)⟩, ⟨469, true, (4866/15625)⟩, ⟨148, true, (327839/1000000)⟩, ⟨139, true, (183427/500000)⟩, ⟨359, true, (38779/100000)⟩, ⟨349, true, (113773/250000)⟩, ⟨259, true, (209563/500000)⟩, ⟨239, true, (87149/200000)⟩, ⟨237, true, (78841/250000)⟩, ⟨235, true, (390043/1000000)⟩, ⟨18, true, (169403/500000)⟩, ⟨48, true, (66877/200000)⟩, ⟨25, true, (185643/500000)⟩, ⟨579, true, (13029/100000)⟩, ⟨468, true, (29677/200000)⟩, ⟨356, true, (167679/1000000)⟩, ⟨27, true, (92643/500000)⟩, ⟨457, false, (51099/250000)⟩, ⟨247, false, (94907/200000)⟩, ⟨16, true, (76403/500000)⟩, ⟨146, false, (27841/50000)⟩, ⟨479, true, (57503/500000)⟩, ⟨56, false, (564539/1000000)⟩, ⟨236, true, (32341/250000)⟩, ⟨568, true, (41871/200000)⟩, ⟨179, true, (4881/40000)⟩, ⟨169, true, (90427/500000)⟩, ⟨137, true, (36379/125000)⟩, ⟨125, true, (467323/1000000)⟩, ⟨247, true, (144709/500000)⟩, ⟨245, true, (330921/1000000)⟩, ⟨56, true, (281497/1000000)⟩, ⟨37, true, (18477/62500)⟩, ⟨36, true, (21427/200000)⟩, ⟨358, true, (116061/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨38, true, (6253/62500)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 28, 29, 30, 35, 37, 38, 40, 42, 43, 53, 59, 63, 70, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 14, [68, 57, 4, 61, 40], ⟨149, true, (125329/1000000)⟩⟩, ⟨.polynomial 59, [74, 26, 72, 16, 40], ⟨268, true, (12163/100000)⟩⟩, ⟨.polynomial 60, [75, 2, 73, 4, 41], ⟨269, true, (213419/1000000)⟩⟩, ⟨.polynomial 62, [60, 37, 7, 35, 8, 23, 43], ⟨69, true, (196793/1000000)⟩⟩, ⟨.polynomial 77, [38, 74, 68, 17, 37, 75, 52], ⟨67, true, (95601/1000000)⟩⟩, ⟨.polynomial 78, [42, 18, 81, 15, 43, 76, 49], ⟨36, true, (107193/1000000)⟩⟩, ⟨.polynomial 63, [71, 76, 70, 35, 34, 77, 54], ⟨167, true, (105149/1000000)⟩⟩, ⟨.polynomial 21, [38, 70, 78, 13, 80, 12, 54], ⟨456, true, (144973/1000000)⟩⟩]
def state52 : List Endpoint := [⟨456, true, (144973/1000000)⟩, ⟨167, true, (105149/1000000)⟩, ⟨36, true, (107193/1000000)⟩, ⟨67, true, (95601/1000000)⟩, ⟨69, true, (196793/1000000)⟩, ⟨269, true, (213419/1000000)⟩, ⟨268, true, (12163/100000)⟩, ⟨149, true, (125329/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 64, [82, 70, 66, 16, 38, 12, 49], ⟨127, true, (128387/500000)⟩⟩, ⟨.polynomial 65, [82, 71, 78, 15, 39, 72, 56], ⟨467, true, (103439/1000000)⟩⟩, ⟨.polynomial 79, [26, 68, 66, 78, 74, 71, 31], ⟨357, true, (32909/200000)⟩⟩, ⟨.polynomial 80, [42, 37, 70, 2, 18, 69, 56], ⟨157, true, (58893/500000)⟩⟩, ⟨.polynomial 66, [13, 75, 48, 12, 47, 39, 52], ⟨689, true, (6849/40000)⟩⟩, ⟨.polynomial 67, [44, 66, 84, 35, 86, 27, 52], ⟨279, true, (195911/1000000)⟩⟩, ⟨.polynomial 81, [65, 93, 3], ⟨37, false, (12379/20000)⟩⟩, ⟨.polynomial 27, [9, 10, 79], ⟨37, true, (147897/500000)⟩⟩]
def state53 : List Endpoint := [⟨37, true, (147897/500000)⟩, ⟨37, false, (12379/20000)⟩, ⟨279, true, (195911/1000000)⟩, ⟨689, true, (6849/40000)⟩, ⟨157, true, (58893/500000)⟩, ⟨357, true, (32909/200000)⟩, ⟨467, true, (103439/1000000)⟩, ⟨127, true, (128387/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 82, [95, 11, 72], ⟨56, true, (281601/1000000)⟩⟩, ⟨.polynomial 70, [41, 14, 80], ⟨239, true, (435783/1000000)⟩⟩, ⟨.polynomial 29, [91, 89, 10], ⟨245, true, (330973/1000000)⟩⟩, ⟨.polynomial 71, [38, 89, 37], ⟨245, false, (585931/1000000)⟩⟩, ⟨.polynomial 32, [93, 89, 10], ⟨247, true, (289439/1000000)⟩⟩, ⟨.polynomial 83, [91, 12, 9], ⟨125, true, (11689/25000)⟩⟩, ⟨.polynomial 33, [93, 20, 47], ⟨258, true, (84797/200000)⟩⟩, ⟨.polynomial 35, [88, 87, 16], ⟨137, true, (291149/1000000)⟩⟩]
def state54 : List Endpoint := [⟨137, true, (291149/1000000)⟩, ⟨258, true, (84797/200000)⟩, ⟨125, true, (11689/25000)⟩, ⟨247, true, (289439/1000000)⟩, ⟨245, false, (585931/1000000)⟩, ⟨245, true, (330973/1000000)⟩, ⟨239, true, (435783/1000000)⟩, ⟨56, true, (281601/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 72, [14, 46, 77], ⟨469, true, (62289/200000)⟩⟩, ⟨.polynomial 40, [34, 44], ⟨234, true, (169077/1000000)⟩⟩, ⟨.polynomial 84, [0], ⟨123, true, (169077/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [79, 97, 106, 44, 105, 4], ⟨578, true, (15341/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [79, 44, 11, 22, 105, 32, 85], ⟨169, true, (22623/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 18, 108, 13, 106, 33, 86], ⟨179, true, (122057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [15, 94, 25, 24, 108, 65, 2], ⟨568, true, (209367/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [54, 87, 26, 110, 43, 91, 46], ⟨478, true, (2217/15625)⟩⟩]
def state55 : List Endpoint := [⟨478, true, (2217/15625)⟩, ⟨568, true, (209367/1000000)⟩, ⟨179, true, (122057/1000000)⟩, ⟨169, true, (22623/125000)⟩, ⟨578, true, (15341/100000)⟩, ⟨123, true, (169077/1000000)⟩, ⟨234, true, (169077/1000000)⟩, ⟨469, true, (62289/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨478, true, (2217/15625)⟩, ⟨568, true, (209367/1000000)⟩, ⟨179, true, (122057/1000000)⟩, ⟨169, true, (22623/125000)⟩, ⟨578, true, (15341/100000)⟩, ⟨123, true, (169077/1000000)⟩, ⟨234, true, (169077/1000000)⟩, ⟨469, true, (62289/200000)⟩, ⟨137, true, (291149/1000000)⟩, ⟨125, true, (11689/25000)⟩, ⟨247, true, (289439/1000000)⟩, ⟨245, false, (585931/1000000)⟩, ⟨245, true, (330973/1000000)⟩, ⟨239, true, (435783/1000000)⟩, ⟨37, true, (147897/500000)⟩, ⟨279, true, (195911/1000000)⟩, ⟨689, true, (6849/40000)⟩, ⟨157, true, (58893/500000)⟩, ⟨357, true, (32909/200000)⟩, ⟨467, true, (103439/1000000)⟩, ⟨127, true, (128387/500000)⟩, ⟨456, true, (144973/1000000)⟩, ⟨167, true, (105149/1000000)⟩, ⟨36, true, (107193/1000000)⟩, ⟨69, true, (196793/1000000)⟩, ⟨269, true, (213419/1000000)⟩, ⟨268, true, (12163/100000)⟩, ⟨149, true, (125329/1000000)⟩, ⟨569, true, (31629/100000)⟩, ⟨148, true, (327839/1000000)⟩, ⟨18, true, (169403/500000)⟩, ⟨25, true, (185643/500000)⟩, ⟨358, true, (116061/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨38, true, (6253/62500)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨45, false, (10066907969941/15687500000000)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 35, 43, 45, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 2,3, false⟩, [46, 16, 24, 73, 79, 72, 13], ⟨236, true, (12937/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,5, false⟩, [12, 22, 69, 71, 50, 48], ⟨56, false, (141113/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [45, 57, 22, 12, 8, 67], ⟨347, true, (49423/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [46, 58, 23, 13, 8, 42], ⟨137, false, (119029/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [47, 59, 24, 14, 73, 31], ⟨479, true, (115023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [47, 12, 30, 75, 48, 32], ⟨146, false, (278389/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [46, 22, 31, 32, 84, 36, 80], ⟨16, true, (152851/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,4, true⟩, [46, 62, 15, 4, 13, 50], ⟨247, false, (237203/500000)⟩⟩]
def state56 : List Endpoint := [⟨247, false, (237203/500000)⟩, ⟨16, true, (152851/1000000)⟩, ⟨146, false, (278389/500000)⟩, ⟨479, true, (115023/1000000)⟩, ⟨137, false, (119029/250000)⟩, ⟨347, true, (49423/200000)⟩, ⟨56, false, (141113/250000)⟩, ⟨236, true, (12937/100000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [45, 25, 16, 26, 87, 39, 86], ⟨27, true, (185439/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 3,5, false⟩, [5, 31, 70, 71, 72, 27], ⟨356, true, (1677/10000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [6, 32, 71, 72, 74, 39, 10], ⟨468, true, (7421/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [5, 33, 30, 66, 67, 65, 39], ⟨579, true, (16287/125000)⟩⟩, ⟨.polynomial 73, [3, 88, 79], ⟨25, true, (371439/1000000)⟩⟩, ⟨.polynomial 45, [90, 86, 2], ⟨48, true, (16721/50000)⟩⟩, ⟨.polynomial 74, [7, 87, 66], ⟨18, true, (338851/1000000)⟩⟩, ⟨.polynomial 46, [14, 83, 5], ⟨235, true, (39007/100000)⟩⟩]
def state57 : List Endpoint := [⟨235, true, (39007/100000)⟩, ⟨18, true, (338851/1000000)⟩, ⟨48, true, (16721/50000)⟩, ⟨25, true, (371439/1000000)⟩, ⟨579, true, (16287/125000)⟩, ⟨468, true, (7421/50000)⟩, ⟨356, true, (1677/10000)⟩, ⟨27, true, (185439/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 47, [15, 82, 77], ⟨237, true, (31537/100000)⟩⟩, ⟨.polynomial 75, [16, 42, 77], ⟨239, true, (435789/1000000)⟩⟩, ⟨.polynomial 76, [85, 33, 6], ⟨259, true, (419207/1000000)⟩⟩, ⟨.polynomial 50, [16, 78, 14], ⟨349, true, (227569/500000)⟩⟩, ⟨.polynomial 53, [82, 80, 23], ⟨139, true, (45873/125000)⟩⟩, ⟨.polynomial 54, [76, 21, 72], ⟨148, true, (20493/62500)⟩⟩, ⟨.polynomial 55, [41, 17, 72], ⟨469, true, (155731/500000)⟩⟩, ⟨.polynomial 56, [40, 27, 74], ⟨158, true, (91049/250000)⟩⟩]
def state58 : List Endpoint := [⟨158, true, (91049/250000)⟩, ⟨469, true, (155731/500000)⟩, ⟨148, true, (20493/62500)⟩, ⟨139, true, (45873/125000)⟩, ⟨349, true, (227569/500000)⟩, ⟨259, true, (419207/1000000)⟩, ⟨239, true, (435789/1000000)⟩, ⟨237, true, (31537/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨158, true, (91049/250000)⟩, ⟨469, true, (155731/500000)⟩, ⟨148, true, (20493/62500)⟩, ⟨139, true, (45873/125000)⟩, ⟨349, true, (227569/500000)⟩, ⟨259, true, (419207/1000000)⟩, ⟨239, true, (435789/1000000)⟩, ⟨237, true, (31537/100000)⟩, ⟨235, true, (39007/100000)⟩, ⟨18, true, (338851/1000000)⟩, ⟨48, true, (16721/50000)⟩, ⟨25, true, (371439/1000000)⟩, ⟨579, true, (16287/125000)⟩, ⟨468, true, (7421/50000)⟩, ⟨356, true, (1677/10000)⟩, ⟨27, true, (185439/1000000)⟩, ⟨247, false, (237203/500000)⟩, ⟨146, false, (278389/500000)⟩, ⟨479, true, (115023/1000000)⟩, ⟨56, false, (141113/250000)⟩, ⟨568, true, (209367/1000000)⟩, ⟨179, true, (122057/1000000)⟩, ⟨169, true, (22623/125000)⟩, ⟨137, true, (291149/1000000)⟩, ⟨125, true, (11689/25000)⟩, ⟨247, true, (289439/1000000)⟩, ⟨245, true, (330973/1000000)⟩, ⟨37, true, (147897/500000)⟩, ⟨36, true, (107193/1000000)⟩, ⟨358, true, (116061/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨368, true, (115077/1000000)⟩, ⟨38, true, (6253/62500)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (10365793997/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (12974950107/15750250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (17011313540449/25100000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 25, 26, 27, 32, 33, 34, 36, 38, 47, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 57, [48, 12, 45], ⟨569, true, (39537/125000)⟩⟩, ⟨.polynomial 14, [60, 50, 4, 54, 35], ⟨149, true, (125347/1000000)⟩⟩, ⟨.polynomial 59, [66, 22, 64, 15, 35], ⟨268, true, (24329/200000)⟩⟩, ⟨.polynomial 60, [67, 2, 65, 4, 36], ⟨269, true, (106717/500000)⟩⟩, ⟨.polynomial 77, [32, 65, 60, 15, 31, 66, 46], ⟨67, true, (95647/1000000)⟩⟩, ⟨.polynomial 78, [36, 16, 71, 13, 37, 67, 43], ⟨36, true, (107217/1000000)⟩⟩, ⟨.polynomial 63, [63, 67, 62, 30, 29, 68, 48], ⟨167, true, (13149/125000)⟩⟩, ⟨.polynomial 64, [72, 61, 57, 13, 32, 10, 42], ⟨127, true, (128417/500000)⟩⟩]
def state59 : List Endpoint := [⟨127, true, (128417/500000)⟩, ⟨167, true, (13149/125000)⟩, ⟨36, true, (107217/1000000)⟩, ⟨67, true, (95647/1000000)⟩, ⟨269, true, (106717/500000)⟩, ⟨268, true, (24329/200000)⟩, ⟨149, true, (125347/1000000)⟩, ⟨569, true, (39537/125000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 65, [72, 62, 68, 12, 33, 63, 49], ⟨467, true, (103447/1000000)⟩⟩, ⟨.polynomial 79, [23, 59, 57, 68, 65, 62, 26], ⟨357, true, (164561/1000000)⟩⟩, ⟨.polynomial 80, [36, 31, 61, 2, 15, 60, 49], ⟨157, true, (5891/50000)⟩⟩, ⟨.polynomial 66, [11, 66, 41, 10, 40, 33, 45], ⟨689, true, (21407/125000)⟩⟩, ⟨.polynomial 81, [55, 81, 2], ⟨37, false, (309467/500000)⟩⟩, ⟨.polynomial 82, [82, 8, 61], ⟨56, true, (281647/1000000)⟩⟩, ⟨.polynomial 32, [78, 74, 5], ⟨247, true, (289447/1000000)⟩⟩, ⟨.polynomial 33, [77, 12, 35], ⟨258, true, (106003/250000)⟩⟩]
def state60 : List Endpoint := [⟨258, true, (106003/250000)⟩, ⟨247, true, (289447/1000000)⟩, ⟨56, true, (281647/1000000)⟩, ⟨37, false, (309467/500000)⟩, ⟨689, true, (21407/125000)⟩, ⟨157, true, (5891/50000)⟩, ⟨357, true, (164561/1000000)⟩, ⟨467, true, (103447/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 72, [7, 34, 61], ⟨469, true, (31147/100000)⟩⟩, ⟨.polynomial 40, [24, 33], ⟨234, true, (1057/6250)⟩⟩, ⟨.polynomial 84, [0], ⟨123, true, (1057/6250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 5,8, true⟩, [63, 80, 88, 34, 87, 3], ⟨578, true, (76707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [63, 34, 6, 14, 87, 23, 69], ⟨169, true, (2263/12500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [8, 77, 16, 15, 89, 50, 1], ⟨568, true, (209371/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 4,8, true⟩, [41, 70, 17, 91, 32, 74, 35], ⟨478, true, (141907/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,1, false⟩, [63, 73, 15, 8, 4, 59], ⟨137, false, (476103/1000000)⟩⟩]
def state61 : List Endpoint := [⟨137, false, (476103/1000000)⟩, ⟨478, true, (141907/1000000)⟩, ⟨568, true, (209371/1000000)⟩, ⟨169, true, (2263/12500)⟩, ⟨578, true, (76707/500000)⟩, ⟨123, true, (1057/6250)⟩, ⟨234, true, (1057/6250)⟩, ⟨469, true, (31147/100000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨137, false, (476103/1000000)⟩, ⟨478, true, (141907/1000000)⟩, ⟨568, true, (209371/1000000)⟩, ⟨169, true, (2263/12500)⟩, ⟨578, true, (76707/500000)⟩, ⟨469, true, (31147/100000)⟩, ⟨247, true, (289447/1000000)⟩, ⟨689, true, (21407/125000)⟩, ⟨157, true, (5891/50000)⟩, ⟨467, true, (103447/1000000)⟩, ⟨127, true, (128417/500000)⟩, ⟨167, true, (13149/125000)⟩, ⟨269, true, (106717/500000)⟩, ⟨268, true, (24329/200000)⟩, ⟨149, true, (125347/1000000)⟩, ⟨569, true, (39537/125000)⟩, ⟨148, true, (20493/62500)⟩, ⟨18, true, (338851/1000000)⟩, ⟨358, true, (116061/1000000)⟩, ⟨138, true, (301077/1000000)⟩, ⟨456, false, (273533/1000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 7, 9, 12, 13, 15, 16, 17, 20, 21, 22, 23, 26, 33, 53, 54, 57, 58, 61, 63, 64, 69, 70, 71, 72, 73, 74, 75, 79, 80, 81, 82, 86, 87, 88, 90, 91, 94] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [24, 30, 10, 6, 37, 14], ⟨479, true, (11503/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [24, 6, 13, 39, 25, 15], ⟨146, false, (556761/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [24, 9, 14, 15, 43, 19, 42], ⟨16, true, (76433/500000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,8, true⟩, [3, 14, 36, 37, 38, 19, 4], ⟨468, true, (29687/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 5,9, false⟩, [2, 15, 13, 34, 35, 33, 19], ⟨579, true, (65149/500000)⟩⟩, ⟨.polynomial 74, [2, 44, 32], ⟨18, true, (169433/500000)⟩⟩, ⟨.polynomial 55, [15, 5, 31], ⟨469, true, (311477/1000000)⟩⟩, ⟨.polynomial 56, [15, 11, 33], ⟨158, true, (182117/500000)⟩⟩]
def state62 : List Endpoint := [⟨158, true, (182117/500000)⟩, ⟨469, true, (311477/1000000)⟩, ⟨18, true, (169433/500000)⟩, ⟨579, true, (65149/500000)⟩, ⟨468, true, (29687/200000)⟩, ⟨16, true, (76433/500000)⟩, ⟨146, false, (556761/1000000)⟩, ⟨479, true, (11503/100000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 57, [36, 3, 33], ⟨569, true, (158149/500000)⟩⟩, ⟨.polynomial 59, [47, 11, 45, 5, 29], ⟨268, true, (30413/250000)⟩⟩, ⟨.polynomial 60, [48, 1, 46, 3, 30], ⟨269, true, (667/3125)⟩⟩, ⟨.polynomial 66, [3, 43, 30, 2, 29, 14, 32], ⟨689, true, (42817/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [34, 0, 1, 2, 53, 6, 52], ⟨16, true, (19109/125000)⟩⟩, ⟨.polynomial 74, [0, 52, 40], ⟨18, true, (42359/125000)⟩⟩]
def state63 : List Endpoint := [⟨18, true, (42359/125000)⟩, ⟨16, true, (19109/125000)⟩, ⟨689, true, (42817/250000)⟩, ⟨269, true, (667/3125)⟩, ⟨268, true, (30413/250000)⟩, ⟨569, true, (158149/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def factor0 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-42359/125000),[])]

def coordinateFactors : List Polynomial := [factor0]
theorem coordinateFactors_hold (_p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_,List.forall_mem_nil _⟩
  · have he := hb (⟨18, true, (42359/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((42359/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(537623/1000000)), ((31/251),(88137/200000)), ((111863/200000),(220/251)), ((137553/250000),(220/251)), ((137553/250000),(220/251)), ((137553/250000),(220/251)), ((168471/500000),(692279/1000000)), ((43301/200000),(134121/250000)), ((39931/125000),(34457/50000)), ((115879/250000),(156699/200000)), ((181879/250000),1), ((31/251),(227593/500000)), ((31/251),(227593/500000)), ((743757/1000000),1)]

def cutGroup0 : List Cut := [⟨0,0,false,(537623/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmpmpmm.Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state63, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRppmmmpmpmm.Stage0.terminalBox.Holds (coords a h b c e f X))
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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  exact coordinate_bounds p hbox hs hstate63


end Stage0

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
    (hHPR : OrientHolds true (Bracket.eval W (1,6,8))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRppmmmpmpmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS
  exact Stage0.phaseOne_box p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hCPS hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.BoundsRppmmmpmpmmp
