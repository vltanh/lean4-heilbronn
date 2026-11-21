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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpmmpmmm

/-! The scalar contradiction of the BC/FS route Rpmmpmmpmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmmm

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

def facts : List SFact := [Bracket.fact (8,9,7) false, Bracket.fact (9,3,7) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) false, Bracket.fact (4,7,9) false, Bracket.fact (1,6,8) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) false :: Bracket.fact (4,7,9) false :: Bracket.fact (1,6,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) false hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,6,8) false hHPR, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((9950558372041/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-37845541379/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((12198507764169/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((2022078243/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-7696557/315005000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((33790046287/502000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-47142274751/1255000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-3157832940771/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((1615945759397/31375000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10380485843493/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb17 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,8) false) :: tb11
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht11 (by rfl)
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 1 9 false
          [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((172160817401463/251000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (9,3,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    apply Bracket.fact_intro (8,9,7) false
    change sarea (W 8) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,7) true) :: tb18
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,7) true hp,ht18⟩
    have hl := p.domain.triangle_checked (t := (1,8,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 1 8 9 true
          [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((171305031401463/251000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb19 := (Bracket.fact (8,9,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨189, false, (171305031401463/251000000000000)⟩, ⟨589, false, (21762150359/31500500000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨125, false, (523395203/630010000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨37, false, (11653351101/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨25, false, (1707836592523/2510000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (19645048192033/125500000000000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨128, true, (41176508542383/251000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (83871665636757/251000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294608209/625000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (171305031401463/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((171305031401463/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (21762150359/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((21762150359/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (52145641123/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((52145641123/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (43898356731/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((43898356731/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (8263715337/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((8263715337/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141355773/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141355773/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (172160817401463/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((172160817401463/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (523395203/630010000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((523395203/630010000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (10574340359/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((10574340359/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (52360443409/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((52360443409/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (11653351101/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((11653351101/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (1707836592523/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((1707836592523/2510000000000))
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (19645048192033/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-19645048192033/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (109644227/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109644227/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,8) false (41176508542383/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-41176508542383/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (83871665636757/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-83871665636757/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (294608209/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-294608209/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpmmpmmm.Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (5,1,8) 6
def clause : Clause := [[(1,[158]), (-1,[156]), (-1,[168]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(1,[245, 269]), (-1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (1,[356, 139]), (-1,[359, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,3,1,8⟩
def clause : Clause := [[(-1,[35, 158]), (-1,[15, 358]), (1,[58, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,3,1,6,8⟩
def clause : Clause := [[(1,[135, 568]), (-1,[356, 158]), (-1,[358, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,0,2,4,5⟩
def clause : Clause := [[(-1,[12, 145]), (1,[14, 125]), (-1,[15, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,0,2,5,8⟩
def clause : Clause := [[(-1,[12, 158]), (-1,[15, 128]), (1,[18, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(-1,[135, 168]), (1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (1,[17, 578]), (-1,[78, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨8,5,1,6,9⟩
def clause : Clause := [[(-1,[158, 689]), (1,[568, 189]), (-1,[589, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨9,2,4,7,8⟩
def clause : Clause := [[(-1,[249, 789]), (1,[279, 489]), (-1,[289, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 3 5 1 6 8
def clause : Clause := [[(-1,[156, 38]), (-1,[168, 35]), (-1,[568, 13]), (1,[158, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 5 4 7 8 9
def clause : Clause := [[(1,[478, 59]), (-1,[789, 45]), (-1,[489, 57]), (-1,[479, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 7 3 4 5 1
def clause : Clause := [[(-1,[345, 17]), (-1,[145, 37]), (1,[135, 47]), (-1,[134, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 3 1 6 9
def clause : Clause := [[(-1,[136, 259]), (1,[169, 235]), (-1,[369, 125]), (-1,[139, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 6 0 5 1 8
def clause : Clause := [[(-1,[15, 268]), (-1,[158, 26]), (-1,[18, 256]), (1,[58, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (1,[146, 35]), (-1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 6 4 1 8 9
def clause : Clause := [[(-1,[148, 369]), (1,[189, 346]), (-1,[489, 136]), (-1,[149, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 9 2 4 5 6
def clause : Clause := [[(-1,[245, 369]), (1,[456, 239]), (-1,[256, 349]), (-1,[246, 359])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 9 4 1 6 8
def clause : Clause := [[(-1,[146, 389]), (-1,[168, 349]), (1,[468, 139]), (-1,[148, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 9 5 1 6 8
def clause : Clause := [[(-1,[156, 389]), (-1,[168, 359]), (1,[568, 139]), (-1,[158, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 9 0 2 5 1
def clause : Clause := [[(-1,[25, 149]), (1,[125, 49]), (-1,[15, 249]), (-1,[12, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 5 1 3 7 8 9
def clause : Clause := [[(-1,[378, 159]), (-1,[789, 135]), (-1,[389, 157]), (1,[379, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 6 0 2 4 9
def clause : Clause := [[(-1,[24, 569]), (1,[249, 56]), (-1,[49, 256]), (-1,[29, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (-1,[249, 57]), (1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 1 8 0 5 6 9
def clause : Clause := [[(-1,[56, 189]), (-1,[569, 18]), (1,[69, 158]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 1 8 3 4 6 9
def clause : Clause := [[(1,[346, 189]), (-1,[469, 138]), (-1,[369, 148]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 1 8 3 5 6 9
def clause : Clause := [[(1,[356, 189]), (-1,[569, 138]), (-1,[369, 158]), (-1,[359, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(1,[135, 678]), (-1,[158, 367]), (-1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 8 0 3 5 1
def clause : Clause := [[(-1,[35, 168]), (1,[135, 68]), (-1,[15, 368]), (-1,[13, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 9 2 3 4 8
def clause : Clause := [[(1,[234, 689]), (-1,[348, 269]), (-1,[248, 369]), (-1,[238, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 6 9 3 5 1 8
def clause : Clause := [[(1,[135, 689]), (-1,[158, 369]), (-1,[138, 569]), (-1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 9 3 5 1 8
def clause : Clause := [[(-1,[135, 789]), (1,[158, 379]), (-1,[138, 579]), (-1,[358, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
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
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(-1,[478]), (1,[489]), (-1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (5,1,6,8)
def clause : Clause := [[(-1,[156]), (-1,[568]), (1,[158]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (1,6,7,8)
def clause : Clause := [[(-1,[167]), (1,[178]), (-1,[168]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (1,6,8,9)
def clause : Clause := [[(-1,[168]), (1,[189]), (-1,[169]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (2,0,1,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (3,1,9) 6
def clause : Clause := [[(1,[139]), (-1,[136]), (-1,[169]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (4,8,9) 7
def clause : Clause := [[(1,[489]), (-1,[478]), (-1,[789]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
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
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,4,6,8,9⟩
def clause : Clause := [[(1,[346, 389]), (-1,[348, 369]), (-1,[349, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨5,1,6,7,8⟩
def clause : Clause := [[(1,[156, 578]), (-1,[157, 568]), (-1,[158, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,0,3,5,6⟩
def clause : Clause := [[(-1,[13, 156]), (-1,[15, 136]), (1,[16, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,0,3,5,8⟩
def clause : Clause := [[(-1,[13, 158]), (-1,[15, 138]), (1,[18, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,0,5,7,8⟩
def clause : Clause := [[(-1,[15, 178]), (1,[17, 158]), (-1,[18, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨6,3,5,1,7⟩
def clause : Clause := [[(1,[356, 167]), (-1,[136, 567]), (-1,[367, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(1,[356, 169]), (-1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 3 2 5 1 8
def clause : Clause := [[(-1,[125, 38]), (-1,[158, 23]), (1,[128, 35]), (-1,[258, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 2 3 5 1 6 8
def clause : Clause := [[(-1,[156, 238]), (-1,[168, 235]), (-1,[568, 123]), (1,[158, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (-1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (-1,[467, 13]), (1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 3 1 0 4 6 9
def clause : Clause := [[(-1,[46, 139]), (-1,[469, 13]), (1,[69, 134]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 3 6 0 5 1 7
def clause : Clause := [[(-1,[15, 367]), (-1,[157, 36]), (1,[17, 356]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 5 1 0 3 7 9
def clause : Clause := [[(-1,[37, 159]), (-1,[379, 15]), (1,[79, 135]), (-1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 5 1 3 6 8 9
def clause : Clause := [[(-1,[368, 159]), (1,[689, 135]), (-1,[389, 156]), (-1,[369, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 1 7 0 2 4 9
def clause : Clause := [[(-1,[24, 179]), (-1,[249, 17]), (1,[49, 127]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 1 8 2 5 6 9
def clause : Clause := [[(-1,[256, 189]), (-1,[569, 128]), (1,[269, 158]), (-1,[259, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 6 8 2 3 5 1
def clause : Clause := [[(-1,[235, 168]), (1,[135, 268]), (-1,[125, 368]), (-1,[123, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨1,0,4,5,8⟩
def clause : Clause := [[(1,[14, 158]), (-1,[15, 148]), (-1,[18, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨6,3,4,8,9⟩
def clause : Clause := [[(1,[346, 689]), (-1,[368, 469]), (-1,[369, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,3,5,1,8⟩
def clause : Clause := [[(-1,[356, 168]), (1,[136, 568]), (-1,[368, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (1,[568, 169]), (-1,[569, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨7,2,3,4,9⟩
def clause : Clause := [[(-1,[237, 479]), (-1,[247, 379]), (1,[279, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(1,[347, 179]), (-1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 0 5 1 6 7 8
def clause : Clause := [[(1,[167, 58]), (-1,[678, 15]), (-1,[178, 56]), (-1,[168, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 3 1 0 2 4 6
def clause : Clause := [[(-1,[24, 136]), (-1,[246, 13]), (-1,[46, 123]), (1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 3 6 0 4 8 9
def clause : Clause := [[(-1,[48, 369]), (-1,[489, 36]), (1,[89, 346]), (-1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 4 6 0 2 3 8
def clause : Clause := [[(-1,[23, 468]), (-1,[238, 46]), (-1,[38, 246]), (1,[28, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (1,[134, 79]), (-1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 0 7 4 5 1 8
def clause : Clause := [[(-1,[145, 78]), (1,[158, 47]), (-1,[148, 57]), (-1,[458, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 2 4 0 3 1 9
def clause : Clause := [[(-1,[13, 249]), (-1,[139, 24]), (-1,[19, 234]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [[(1,[35, 128]), (-1,[135, 28]), (-1,[15, 238]), (-1,[13, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 3 6 0 5 8 9
def clause : Clause := [[(-1,[58, 369]), (-1,[589, 36]), (1,[89, 356]), (-1,[59, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(-1,[34, 168]), (1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.six 6 8 0 5 1 7
def clause : Clause := [[(-1,[15, 678]), (-1,[157, 68]), (1,[17, 568]), (-1,[57, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(-1,[234, 168]), (1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.affine (3,5,1,6)
def clause : Clause := [[(1,[135]), (-1,[136]), (-1,[356]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (-1,[369]), (1,[139]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨8,0,3,5,1⟩
def clause : Clause := [[(-1,[38, 158]), (1,[58, 138]), (-1,[18, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(1,[136, 58]), (-1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 3 4 0 5 1 8
def clause : Clause := [[(-1,[15, 348]), (-1,[158, 34]), (-1,[18, 345]), (1,[58, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 3 1 0 4 5 6
def clause : Clause := [[(-1,[45, 136]), (-1,[456, 13]), (1,[56, 134]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 4 8 0 3 6 9
def clause : Clause := [[(-1,[36, 489]), (-1,[369, 48]), (-1,[69, 348]), (1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 6 7 4 5 1 8
def clause : Clause := [[(-1,[145, 678]), (1,[158, 467]), (-1,[148, 567]), (-1,[458, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 8 9 2 4 5 6
def clause : Clause := [[(-1,[245, 689]), (1,[456, 289]), (-1,[256, 489]), (-1,[246, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨3,0,4,6,9⟩
def clause : Clause := [[(-1,[34, 369]), (-1,[36, 349]), (1,[39, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.plucker ⟨5,0,1,6,7⟩
def clause : Clause := [[(1,[15, 567]), (-1,[56, 157]), (-1,[57, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.plucker ⟨1,0,5,6,8⟩
def clause : Clause := [[(-1,[15, 168]), (1,[16, 158]), (-1,[18, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.plucker ⟨6,0,3,4,9⟩
def clause : Clause := [[(-1,[36, 469]), (-1,[46, 369]), (1,[69, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.plucker ⟨6,0,4,5,1⟩
def clause : Clause := [[(-1,[46, 156]), (1,[56, 146]), (-1,[16, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C180

namespace C181
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (1,[67, 568]), (-1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C181

namespace C182
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (-1,[67, 168]), (1,[68, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C182

namespace C183
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(-1,[157, 678]), (-1,[567, 178]), (1,[578, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C183

namespace C184
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C184

namespace C185
def rel : Relation := Relation.plucker ⟨8,0,4,6,9⟩
def clause : Clause := [[(-1,[48, 689]), (-1,[68, 489]), (1,[89, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C185

namespace C186
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (-1,[78, 689]), (1,[89, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C186

namespace C187
def rel : Relation := Relation.plucker ⟨8,3,5,6,7⟩
def clause : Clause := [[(-1,[358, 678]), (-1,[368, 578]), (1,[378, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C187

namespace C188
def rel : Relation := Relation.plucker ⟨8,3,6,7,9⟩
def clause : Clause := [[(-1,[368, 789]), (-1,[378, 689]), (1,[389, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C188

namespace C189
def rel : Relation := Relation.plucker ⟨8,4,5,6,7⟩
def clause : Clause := [[(-1,[458, 678]), (-1,[468, 578]), (1,[478, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C189

namespace C190
def rel : Relation := Relation.plucker ⟨8,4,6,7,9⟩
def clause : Clause := [[(-1,[468, 789]), (-1,[478, 689]), (1,[489, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C190

namespace C191
def rel : Relation := Relation.plucker ⟨8,5,1,6,7⟩
def clause : Clause := [[(-1,[158, 678]), (1,[568, 178]), (-1,[578, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C191

namespace C192
def rel : Relation := Relation.plucker ⟨8,1,6,7,9⟩
def clause : Clause := [[(-1,[168, 789]), (-1,[178, 689]), (1,[189, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C192

namespace C193
def rel : Relation := Relation.plucker ⟨9,0,3,4,8⟩
def clause : Clause := [[(-1,[39, 489]), (-1,[49, 389]), (1,[89, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C193

namespace C194
def rel : Relation := Relation.plucker ⟨9,0,4,7,8⟩
def clause : Clause := [[(-1,[49, 789]), (1,[79, 489]), (-1,[89, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C194

namespace C195
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(-1,[69, 789]), (-1,[79, 689]), (1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C195

namespace C196
def rel : Relation := Relation.plucker ⟨9,3,4,6,8⟩
def clause : Clause := [[(1,[349, 689]), (-1,[369, 489]), (-1,[389, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C196

namespace C197
def rel : Relation := Relation.plucker ⟨9,3,1,6,8⟩
def clause : Clause := [[(1,[139, 689]), (-1,[369, 189]), (-1,[389, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C197

namespace C198
def rel : Relation := Relation.plucker ⟨9,3,6,7,8⟩
def clause : Clause := [[(-1,[369, 789]), (1,[379, 689]), (-1,[389, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C198

namespace C199
def rel : Relation := Relation.plucker ⟨9,4,1,6,7⟩
def clause : Clause := [[(-1,[149, 679]), (1,[469, 179]), (-1,[479, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C199

namespace C200
def rel : Relation := Relation.six 0 3 4 1 6 8
def clause : Clause := [[(-1,[146, 38]), (-1,[168, 34]), (-1,[468, 13]), (1,[148, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C200

namespace C201
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C201

namespace C202
def rel : Relation := Relation.six 0 5 3 4 7 9
def clause : Clause := [[(1,[347, 59]), (-1,[479, 35]), (-1,[379, 45]), (-1,[349, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C202

namespace C203
def rel : Relation := Relation.six 0 5 3 1 6 7
def clause : Clause := [[(-1,[136, 57]), (1,[167, 35]), (-1,[367, 15]), (-1,[137, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C203

namespace C204
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (1,[169, 35]), (-1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C204

namespace C205
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C205

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause, C181.clause, C182.clause, C183.clause, C184.clause, C185.clause, C186.clause, C187.clause, C188.clause, C189.clause, C190.clause, C191.clause, C192.clause, C193.clause, C194.clause, C195.clause, C196.clause, C197.clause, C198.clause, C199.clause, C200.clause, C201.clause, C202.clause, C203.clause, C204.clause, C205.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,7,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C71.terms (by simpa [C71.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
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
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel true (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel false (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel false (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel true (by decide) (by decide +kernel)),
    (by rw [← C181.index_eq]; exact equation_clause hs C181.rel false (by decide) (by decide +kernel)),
    (by rw [← C182.index_eq]; exact equation_clause hs C182.rel false (by decide) (by decide +kernel)),
    (by rw [← C183.index_eq]; exact equation_clause hs C183.rel false (by decide) (by decide +kernel)),
    (by rw [← C184.index_eq]; exact equation_clause hs C184.rel true (by decide) (by decide +kernel)),
    (by rw [← C185.index_eq]; exact equation_clause hs C185.rel false (by decide) (by decide +kernel)),
    (by rw [← C186.index_eq]; exact equation_clause hs C186.rel true (by decide) (by decide +kernel)),
    (by rw [← C187.index_eq]; exact equation_clause hs C187.rel false (by decide) (by decide +kernel)),
    (by rw [← C188.index_eq]; exact equation_clause hs C188.rel true (by decide) (by decide +kernel)),
    (by rw [← C189.index_eq]; exact equation_clause hs C189.rel true (by decide) (by decide +kernel)),
    (by rw [← C190.index_eq]; exact equation_clause hs C190.rel false (by decide) (by decide +kernel)),
    (by rw [← C191.index_eq]; exact equation_clause hs C191.rel true (by decide) (by decide +kernel)),
    (by rw [← C192.index_eq]; exact equation_clause hs C192.rel true (by decide) (by decide +kernel)),
    (by rw [← C193.index_eq]; exact equation_clause hs C193.rel true (by decide) (by decide +kernel)),
    (by rw [← C194.index_eq]; exact equation_clause hs C194.rel true (by decide) (by decide +kernel)),
    (by rw [← C195.index_eq]; exact equation_clause hs C195.rel true (by decide) (by decide +kernel)),
    (by rw [← C196.index_eq]; exact equation_clause hs C196.rel true (by decide) (by decide +kernel)),
    (by rw [← C197.index_eq]; exact equation_clause hs C197.rel false (by decide) (by decide +kernel)),
    (by rw [← C198.index_eq]; exact equation_clause hs C198.rel false (by decide) (by decide +kernel)),
    (by rw [← C199.index_eq]; exact equation_clause hs C199.rel true (by decide) (by decide +kernel)),
    (by rw [← C200.index_eq]; exact equation_clause hs C200.rel false (by decide) (by decide +kernel)),
    (by rw [← C201.index_eq]; exact equation_clause hs C201.rel false (by decide) (by decide +kernel)),
    (by rw [← C202.index_eq]; exact equation_clause hs C202.rel true (by decide) (by decide +kernel)),
    (by rw [← C203.index_eq]; exact equation_clause hs C203.rel true (by decide) (by decide +kernel)),
    (by rw [← C204.index_eq]; exact equation_clause hs C204.rel true (by decide) (by decide +kernel)),
    (by rw [← C205.index_eq]; exact equation_clause hs C205.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [67, 56, 46], ⟨349, true, (171267/500000)⟩⟩, ⟨.polynomial 1, [3, 45, 36], ⟨568, false, (28481/62500)⟩⟩, ⟨.polynomial 2, [4, 45, 36], ⟨578, false, (28481/62500)⟩⟩, ⟨.polynomial 3, [104, 95, 101, 99, 32], ⟨13, true, (11053/100000)⟩⟩, ⟨.polynomial 4, [104, 76, 102, 81, 18], ⟨29, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [88, 82, 87, 83, 16], ⟨234, true, (103239/1000000)⟩⟩, ⟨.polynomial 6, [85, 80, 83, 81, 21], ⟨269, true, (131143/1000000)⟩⟩, ⟨.polynomial 7, [108, 72, 3, 92, 34], ⟨123, true, (108819/1000000)⟩⟩]
def state0 : List Endpoint := [⟨123, true, (108819/1000000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨234, true, (103239/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨13, true, (11053/100000)⟩, ⟨578, false, (28481/62500)⟩, ⟨568, false, (28481/62500)⟩, ⟨349, true, (171267/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 72, 91, 73, 26], ⟨138, true, (49577/500000)⟩⟩, ⟨.polynomial 9, [74, 67, 72, 71, 16], ⟨356, true, (131927/1000000)⟩⟩, ⟨.polynomial 10, [4, 55, 87, 76, 20], ⟨248, true, (28241/250000)⟩⟩, ⟨.polynomial 11, [107, 65, 103, 80, 20], ⟨45, true, (41583/200000)⟩⟩, ⟨.polynomial 12, [108, 55, 103, 77, 34], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 13, [109, 55, 105, 77, 22], ⟨58, true, (448991/1000000)⟩⟩, ⟨.polynomial 14, [105, 56, 0, 57, 36], ⟨578, true, (8053/50000)⟩⟩, ⟨.polynomial 15, [5, 57, 79, 59, 24], ⟨568, true, (134061/1000000)⟩⟩]
def state1 : List Endpoint := [⟨568, true, (134061/1000000)⟩, ⟨578, true, (8053/50000)⟩, ⟨58, true, (448991/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨248, true, (28241/250000)⟩, ⟨356, true, (131927/1000000)⟩, ⟨138, true, (49577/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [114, 81, 108, 8, 28], ⟨13, true, (114233/1000000)⟩⟩, ⟨.polynomial 17, [115, 71, 109, 97, 29], ⟨14, true, (94767/500000)⟩⟩, ⟨.polynomial 18, [116, 60, 110, 91, 30], ⟨18, true, (66391/500000)⟩⟩, ⟨.polynomial 19, [84, 54, 10, 63, 21], ⟨136, true, (557/5000)⟩⟩, ⟨.polynomial 20, [111, 54, 106, 63, 17], ⟨17, true, (56939/500000)⟩⟩, ⟨.polynomial 21, [87, 63, 12, 73, 26], ⟨358, true, (2449/25000)⟩⟩, ⟨.polynomial 22, [20, 22, 59, 57, 64], ⟨689, false, (410751/1000000)⟩⟩, ⟨.polynomial 23, [18, 71, 111, 100, 46], ⟨129, true, (111229/1000000)⟩⟩]
def state2 : List Endpoint := [⟨129, true, (111229/1000000)⟩, ⟨689, false, (410751/1000000)⟩, ⟨358, true, (2449/25000)⟩, ⟨17, true, (56939/500000)⟩, ⟨136, true, (557/5000)⟩, ⟨18, true, (66391/500000)⟩, ⟨14, true, (94767/500000)⟩, ⟨13, true, (114233/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [101, 54, 94, 70, 27], ⟨279, true, (25973/200000)⟩⟩, ⟨.polynomial 25, [69, 119, 60, 121, 9, 8, 27], ⟨36, true, (27341/250000)⟩⟩, ⟨.polynomial 26, [56, 14, 71, 117, 72, 12, 46], ⟨478, true, (131879/1000000)⟩⟩, ⟨.polynomial 27, [96, 6, 81, 122, 95, 118, 36], ⟨47, true, (30241/200000)⟩⟩, ⟨.polynomial 28, [8, 102, 86, 104, 89, 103, 46], ⟨169, true, (23401/200000)⟩⟩, ⟨.polynomial 29, [121, 100, 71, 126, 10, 104, 50], ⟨126, true, (7333/62500)⟩⟩, ⟨.polynomial 30, [12, 20, 119, 99, 123, 95, 57], ⟨146, true, (115269/1000000)⟩⟩, ⟨.polynomial 31, [80, 89, 76, 11, 79, 90, 31], ⟨346, true, (15197/125000)⟩⟩]
def state3 : List Endpoint := [⟨346, true, (15197/125000)⟩, ⟨146, true, (115269/1000000)⟩, ⟨126, true, (7333/62500)⟩, ⟨169, true, (23401/200000)⟩, ⟨47, true, (30241/200000)⟩, ⟨478, true, (131879/1000000)⟩, ⟨36, true, (27341/250000)⟩, ⟨279, true, (25973/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [113, 90, 107, 31, 111, 95, 48], ⟨456, true, (111223/1000000)⟩⟩, ⟨.polynomial 33, [2, 88, 68, 32, 82, 91, 40], ⟨468, true, (99901/1000000)⟩⟩, ⟨.polynomial 34, [78, 89, 69, 97, 76, 92, 41], ⟨568, true, (42439/250000)⟩⟩, ⟨.polynomial 35, [100, 128, 127, 3, 18, 2, 62], ⟨146, true, (126831/1000000)⟩⟩, ⟨.polynomial 36, [135, 84, 128, 113, 134, 87, 48], ⟨49, true, (301801/1000000)⟩⟩, ⟨.polynomial 37, [94, 78, 67, 102, 92, 80, 39], ⟨379, true, (24719/250000)⟩⟩, ⟨.polynomial 38, [138, 77, 1, 113, 33, 5, 51], ⟨56, true, (33483/250000)⟩⟩, ⟨.polynomial 39, [139, 77, 116, 130, 34, 92, 62], ⟨257, true, (23853/200000)⟩⟩]
def state4 : List Endpoint := [⟨257, true, (23853/200000)⟩, ⟨56, true, (33483/250000)⟩, ⟨379, true, (24719/250000)⟩, ⟨49, true, (301801/1000000)⟩, ⟨146, true, (126831/1000000)⟩, ⟨568, true, (42439/250000)⟩, ⟨468, true, (99901/1000000)⟩, ⟨456, true, (111223/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨257, true, (23853/200000)⟩, ⟨56, true, (33483/250000)⟩, ⟨379, true, (24719/250000)⟩, ⟨146, true, (126831/1000000)⟩, ⟨568, true, (42439/250000)⟩, ⟨468, true, (99901/1000000)⟩, ⟨456, true, (111223/1000000)⟩, ⟨126, true, (7333/62500)⟩, ⟨169, true, (23401/200000)⟩, ⟨47, true, (30241/200000)⟩, ⟨478, true, (131879/1000000)⟩, ⟨36, true, (27341/250000)⟩, ⟨279, true, (25973/200000)⟩, ⟨129, true, (111229/1000000)⟩, ⟨689, false, (410751/1000000)⟩, ⟨358, true, (2449/25000)⟩, ⟨17, true, (56939/500000)⟩, ⟨136, true, (557/5000)⟩, ⟨18, true, (66391/500000)⟩, ⟨13, true, (114233/1000000)⟩, ⟨578, true, (8053/50000)⟩, ⟨58, true, (448991/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨45, true, (41583/200000)⟩, ⟨248, true, (28241/250000)⟩, ⟨138, true, (49577/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨349, true, (171267/500000)⟩, ⟨189, false, (171305031401463/251000000000000)⟩, ⟨589, false, (21762150359/31500500000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨37, false, (11653351101/15750250000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52059629949/63001000000)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294608209/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 31, 33, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 98, 99, 100, 103, 105, 106, 108, 109, 111, 115, 117, 119, 120, 123, 124, 127, 128, 130, 131, 132, 133, 134, 136, 137, 138, 139, 140, 141] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [1, 58, 63, 18, 94, 60, 31], ⟨69, true, (30313/250000)⟩⟩, ⟨.polynomial 41, [70, 26, 78, 72, 29, 61, 30], ⟨346, true, (125227/1000000)⟩⟩, ⟨.polynomial 42, [65, 27, 79, 68, 82, 62, 31], ⟨356, true, (541/3125)⟩⟩, ⟨.polynomial 43, [69, 82, 28, 67, 18, 64, 41], ⟨678, true, (94551/1000000)⟩⟩, ⟨.polynomial 44, [103, 64, 100, 82, 23, 8, 42], ⟨68, true, (107927/1000000)⟩⟩, ⟨.polynomial 45, [87, 31, 29, 82, 95, 74, 19], ⟨234, true, (118439/1000000)⟩⟩, ⟨.polynomial 46, [72, 83, 31, 69, 21, 14, 44], ⟨689, true, (4731/40000)⟩⟩, ⟨.polynomial 47, [106, 66, 103, 9, 26, 69, 45], ⟨79, true, (49897/500000)⟩⟩]
def state5 : List Endpoint := [⟨79, true, (49897/500000)⟩, ⟨689, true, (4731/40000)⟩, ⟨234, true, (118439/1000000)⟩, ⟨68, true, (107927/1000000)⟩, ⟨678, true, (94551/1000000)⟩, ⟨356, true, (541/3125)⟩, ⟨346, true, (125227/1000000)⟩, ⟨69, true, (30313/250000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [89, 64, 33, 70, 23, 67, 39], ⟨379, true, (801/8000)⟩⟩, ⟨.polynomial 49, [20, 106, 7], ⟨34, true, (327591/1000000)⟩⟩, ⟨.polynomial 50, [21, 102, 89], ⟨37, true, (73841/250000)⟩⟩, ⟨.polynomial 51, [22, 10, 88], ⟨39, true, (10113/31250)⟩⟩, ⟨.polynomial 52, [109, 7, 17], ⟨48, true, (75207/250000)⟩⟩, ⟨.polynomial 53, [22, 5, 81], ⟨49, true, (343999/1000000)⟩⟩, ⟨.polynomial 54, [109, 30, 81], ⟨15, true, (149939/500000)⟩⟩, ⟨.polynomial 55, [110, 7, 77], ⟨59, true, (142897/500000)⟩⟩]
def state6 : List Endpoint := [⟨59, true, (142897/500000)⟩, ⟨15, true, (149939/500000)⟩, ⟨49, true, (343999/1000000)⟩, ⟨48, true, (75207/250000)⟩, ⟨39, true, (10113/31250)⟩, ⟨37, true, (73841/250000)⟩, ⟨34, true, (327591/1000000)⟩, ⟨379, true, (801/8000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [107, 102, 13], ⟨235, true, (4489/12500)⟩⟩, ⟨.polynomial 57, [105, 103, 23], ⟨245, true, (297223/1000000)⟩⟩, ⟨.polynomial 58, [58, 30, 86], ⟨247, false, (65363/100000)⟩⟩, ⟨.polynomial 59, [19, 31, 81], ⟨259, true, (34213/100000)⟩⟩, ⟨.polynomial 60, [105, 46, 13], ⟨289, true, (171209/500000)⟩⟩, ⟨.polynomial 61, [43, 12, 83], ⟨359, true, (182777/500000)⟩⟩, ⟨.polynomial 62, [39, 101, 83], ⟨137, true, (1487/5000)⟩⟩, ⟨.polynomial 63, [26, 28, 83], ⟨148, true, (79933/250000)⟩⟩]
def state7 : List Endpoint := [⟨148, true, (79933/250000)⟩, ⟨137, true, (1487/5000)⟩, ⟨359, true, (182777/500000)⟩, ⟨289, true, (171209/500000)⟩, ⟨259, true, (34213/100000)⟩, ⟨247, false, (65363/100000)⟩, ⟨245, true, (297223/1000000)⟩, ⟨235, true, (4489/12500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [34, 92, 80], ⟨489, true, (317879/1000000)⟩⟩, ⟨.polynomial 65, [56, 29, 85], ⟨156, false, (28247/50000)⟩⟩, ⟨.polynomial 66, [46, 88, 82], ⟨589, true, (17353/50000)⟩⟩, ⟨.polynomial 67, [88, 87, 23], ⟨178, true, (280551/1000000)⟩⟩, ⟨.polynomial 68, [88, 36, 21], ⟨189, true, (8207/25000)⟩⟩, ⟨.polynomial 69, [132, 10], ⟨27, true, (100737/1000000)⟩⟩, ⟨.polynomial 70, [99, 63], ⟨146, true, (3369/25000)⟩⟩, ⟨.polynomial 71, [25], ⟨123, true, (118439/1000000)⟩⟩]
def state8 : List Endpoint := [⟨123, true, (118439/1000000)⟩, ⟨146, true, (3369/25000)⟩, ⟨27, true, (100737/1000000)⟩, ⟨189, true, (8207/25000)⟩, ⟨178, true, (280551/1000000)⟩, ⟨589, true, (17353/50000)⟩, ⟨156, false, (28247/50000)⟩, ⟨489, true, (317879/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 72, [17], ⟨13, true, (149939/500000)⟩⟩, ⟨.polynomial 73, [109], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 74, [115], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [90, 33, 132, 46, 130, 57, 110], ⟨567, true, (101939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [89, 115, 128, 47, 59, 120, 111], ⟨456, true, (55639/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [89, 114, 36, 48, 24, 119, 12], ⟨468, true, (145847/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [90, 115, 37, 49, 59, 53, 11], ⟨568, true, (85009/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [90, 1, 34, 136, 24, 115, 105], ⟨156, true, (334299/1000000)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (334299/1000000)⟩, ⟨568, true, (85009/500000)⟩, ⟨468, true, (145847/1000000)⟩, ⟨456, true, (55639/500000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (149939/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨156, true, (334299/1000000)⟩, ⟨568, true, (85009/500000)⟩, ⟨468, true, (145847/1000000)⟩, ⟨456, true, (55639/500000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (149939/500000)⟩, ⟨123, true, (118439/1000000)⟩, ⟨146, true, (3369/25000)⟩, ⟨27, true, (100737/1000000)⟩, ⟨189, true, (8207/25000)⟩, ⟨178, true, (280551/1000000)⟩, ⟨589, true, (17353/50000)⟩, ⟨156, false, (28247/50000)⟩, ⟨489, true, (317879/1000000)⟩, ⟨148, true, (79933/250000)⟩, ⟨137, true, (1487/5000)⟩, ⟨359, true, (182777/500000)⟩, ⟨289, true, (171209/500000)⟩, ⟨259, true, (34213/100000)⟩, ⟨245, true, (297223/1000000)⟩, ⟨235, true, (4489/12500)⟩, ⟨59, true, (142897/500000)⟩, ⟨15, true, (149939/500000)⟩, ⟨49, true, (343999/1000000)⟩, ⟨48, true, (75207/250000)⟩, ⟨39, true, (10113/31250)⟩, ⟨37, true, (73841/250000)⟩, ⟨34, true, (327591/1000000)⟩, ⟨379, true, (801/8000)⟩, ⟨79, true, (49897/500000)⟩, ⟨689, true, (4731/40000)⟩, ⟨68, true, (107927/1000000)⟩, ⟨356, true, (541/3125)⟩, ⟨346, true, (125227/1000000)⟩, ⟨257, true, (23853/200000)⟩, ⟨56, true, (33483/250000)⟩, ⟨126, true, (7333/62500)⟩, ⟨129, true, (111229/1000000)⟩, ⟨358, true, (2449/25000)⟩, ⟨17, true, (56939/500000)⟩, ⟨136, true, (557/5000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨248, true, (28241/250000)⟩, ⟨138, true, (49577/500000)⟩, ⟨269, true, (131143/1000000)⟩, ⟨29, true, (103239/1000000)⟩, ⟨189, false, (171305031401463/251000000000000)⟩, ⟨589, false, (21762150359/31500500000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (141355773/251000000)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294608209/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 40, 41, 47, 53, 55, 56, 57, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 99, 100, 102, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 133, 135, 137, 138, 139, 140, 141, 142, 143, 144] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [70, 2, 33, 103, 41, 84, 12], ⟨167, true, (120207/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [71, 3, 34, 104, 102, 84, 12], ⟨169, true, (74359/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [70, 82, 43, 104, 31, 96, 95], ⟨347, true, (98207/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,8, false⟩, [71, 83, 44, 105, 107, 43, 48], ⟨378, true, (47361/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [72, 84, 45, 106, 30, 90, 20], ⟨478, true, (77117/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [72, 6, 38, 42, 115, 27, 105], ⟨236, true, (15721/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,6, false⟩, [72, 83, 37, 108, 112, 102, 52], ⟨267, true, (49187/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [73, 84, 38, 109, 110, 10, 89], ⟨467, true, (121973/1000000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (121973/1000000)⟩, ⟨267, true, (49187/500000)⟩, ⟨236, true, (15721/125000)⟩, ⟨478, true, (77117/500000)⟩, ⟨378, true, (47361/500000)⟩, ⟨347, true, (98207/500000)⟩, ⟨169, true, (74359/500000)⟩, ⟨167, true, (120207/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [72, 42, 104, 2, 18, 36, 110], ⟨67, true, (29943/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,9, true⟩, [73, 43, 105, 3, 56, 36, 32], ⟨69, true, (40237/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [73, 100, 3, 4, 31, 104, 97], ⟨456, true, (31581/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 2,9, true⟩, [72, 0, 107, 109, 108, 31], ⟨269, true, (34913/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 3,8, false⟩, [73, 1, 108, 110, 112, 104, 52], ⟨368, true, (23417/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [19, 22, 55, 48, 123, 122, 120], ⟨26, true, (60869/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 1,8, true⟩, [71, 94, 31, 57, 59, 64], ⟨178, false, (141631/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [71, 92, 45, 58, 22, 39, 116], ⟨17, true, (146059/1000000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (146059/1000000)⟩, ⟨178, false, (141631/250000)⟩, ⟨26, true, (60869/500000)⟩, ⟨368, true, (23417/250000)⟩, ⟨269, true, (34913/250000)⟩, ⟨456, true, (31581/250000)⟩, ⟨69, true, (40237/250000)⟩, ⟨67, true, (29943/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,9,1), 6, 4,8, true⟩, [71, 14, 105, 58, 108, 32, 31], ⟨468, true, (32053/200000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [72, 15, 106, 59, 57, 96, 30], ⟨568, true, (219233/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 7,8, true⟩, [73, 16, 107, 60, 14, 30, 91], ⟨678, true, (118803/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [73, 99, 103, 106, 128, 127, 126], ⟨27, true, (34259/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,9, true⟩, [73, 96, 3, 29, 72, 71], ⟨469, false, (35937/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,1, true⟩, [0, 95, 102, 13, 120, 59, 60], ⟨127, true, (34093/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [73, 95, 103, 17, 119, 41], ⟨279, true, (13833/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,8, false⟩, [37, 22, 27, 103, 63, 68, 10], ⟨378, true, (95571/1000000)⟩⟩]
def state12 : List Endpoint := [⟨378, true, (95571/1000000)⟩, ⟨279, true, (13833/100000)⟩, ⟨127, true, (34093/200000)⟩, ⟨469, false, (35937/62500)⟩, ⟨27, true, (34259/250000)⟩, ⟨678, true, (118803/1000000)⟩, ⟨568, true, (219233/1000000)⟩, ⟨468, true, (32053/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨378, true, (95571/1000000)⟩, ⟨279, true, (13833/100000)⟩, ⟨127, true, (34093/200000)⟩, ⟨27, true, (34259/250000)⟩, ⟨678, true, (118803/1000000)⟩, ⟨568, true, (219233/1000000)⟩, ⟨468, true, (32053/200000)⟩, ⟨17, true, (146059/1000000)⟩, ⟨178, false, (141631/250000)⟩, ⟨26, true, (60869/500000)⟩, ⟨368, true, (23417/250000)⟩, ⟨269, true, (34913/250000)⟩, ⟨69, true, (40237/250000)⟩, ⟨67, true, (29943/250000)⟩, ⟨467, true, (121973/1000000)⟩, ⟨478, true, (77117/500000)⟩, ⟨347, true, (98207/500000)⟩, ⟨169, true, (74359/500000)⟩, ⟨167, true, (120207/1000000)⟩, ⟨156, true, (334299/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (149939/500000)⟩, ⟨123, true, (118439/1000000)⟩, ⟨146, true, (3369/25000)⟩, ⟨589, true, (17353/50000)⟩, ⟨156, false, (28247/50000)⟩, ⟨359, true, (182777/500000)⟩, ⟨235, true, (4489/12500)⟩, ⟨49, true, (343999/1000000)⟩, ⟨379, true, (801/8000)⟩, ⟨689, true, (4731/40000)⟩, ⟨356, true, (541/3125)⟩, ⟨257, true, (23853/200000)⟩, ⟨129, true, (111229/1000000)⟩, ⟨358, true, (2449/25000)⟩, ⟨248, true, (28241/250000)⟩, ⟨138, true, (49577/500000)⟩, ⟨189, false, (171305031401463/251000000000000)⟩, ⟨589, false, (21762150359/31500500000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨149, false, (8263715337/15625000000)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294608209/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 21, 22, 23, 24, 28, 29, 30, 31, 32, 33, 37, 38, 42, 46, 49, 54, 56, 58, 60, 63, 64, 68, 69, 72, 73, 74, 75, 76, 79, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131, 134] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [27, 18, 20, 66, 65, 5], ⟨578, true, (40329/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [42, 63, 6, 20, 90, 24, 89], ⟨36, true, (9843/50000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [43, 64, 7, 21, 31, 26, 86], ⟨236, true, (129639/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [44, 65, 8, 22, 24, 25, 79], ⟨346, false, (86401/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,5, true⟩, [45, 66, 9, 23, 49, 40], ⟨356, false, (192219/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,1, true⟩, [46, 67, 10, 24, 80, 43], ⟨136, true, (4721/40000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 4,9, true⟩, [47, 68, 11, 25, 76, 49, 48], ⟨469, false, (563573/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [48, 69, 12, 26, 48], ⟨156, false, (515463/1000000)⟩⟩]
def state13 : List Endpoint := [⟨156, false, (515463/1000000)⟩, ⟨469, false, (563573/1000000)⟩, ⟨136, true, (4721/40000)⟩, ⟨356, false, (192219/500000)⟩, ⟨346, false, (86401/250000)⟩, ⟨236, true, (129639/1000000)⟩, ⟨36, true, (9843/50000)⟩, ⟨578, true, (40329/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [49, 70, 13, 27, 34, 47], ⟨689, false, (145579/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 68, 72, 8, 42, 19, 83], ⟨367, true, (831/8000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 4,5, false⟩, [18, 14, 72, 28, 83, 82, 81], ⟨456, true, (26401/200000)⟩⟩, ⟨.polynomial 75, [20, 98, 93], ⟨24, true, (153869/500000)⟩⟩, ⟨.polynomial 76, [10, 25, 2], ⟨37, true, (420507/1000000)⟩⟩, ⟨.polynomial 77, [11, 25, 87], ⟨39, true, (56351/125000)⟩⟩, ⟨.polynomial 78, [100, 21, 80], ⟨15, true, (332059/1000000)⟩⟩, ⟨.polynomial 79, [12, 95, 48], ⟨235, true, (395759/1000000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (395759/1000000)⟩, ⟨15, true, (332059/1000000)⟩, ⟨39, true, (56351/125000)⟩, ⟨37, true, (420507/1000000)⟩, ⟨24, true, (153869/500000)⟩, ⟨456, true, (26401/200000)⟩, ⟨367, true, (831/8000)⟩, ⟨689, false, (145579/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [13, 27, 90], ⟨239, true, (362291/1000000)⟩⟩, ⟨.polynomial 81, [99, 97, 6], ⟨245, true, (63601/200000)⟩⟩, ⟨.polynomial 82, [52, 20, 84], ⟨125, true, (38273/100000)⟩⟩, ⟨.polynomial 83, [99, 98, 24], ⟨258, true, (405233/1000000)⟩⟩, ⟨.polynomial 84, [54, 21, 83], ⟨259, true, (70119/200000)⟩⟩, ⟨.polynomial 85, [100, 32, 53], ⟨289, true, (350927/1000000)⟩⟩, ⟨.polynomial 0, [38, 53, 89], ⟨349, true, (389539/1000000)⟩⟩, ⟨.polynomial 86, [17, 13, 41], ⟨137, true, (342107/1000000)⟩⟩]
def state15 : List Endpoint := [⟨137, true, (342107/1000000)⟩, ⟨349, true, (389539/1000000)⟩, ⟨289, true, (350927/1000000)⟩, ⟨259, true, (70119/200000)⟩, ⟨258, true, (405233/1000000)⟩, ⟨125, true, (38273/100000)⟩, ⟨245, true, (63601/200000)⟩, ⟨239, true, (362291/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 87, [18, 98, 41], ⟨139, true, (359743/1000000)⟩⟩, ⟨.polynomial 88, [50, 31, 87], ⟨148, true, (15521/40000)⟩⟩, ⟨.polynomial 89, [40, 93, 86], ⟨469, true, (307973/1000000)⟩⟩, ⟨.polynomial 90, [42, 94, 86], ⟨489, true, (170117/500000)⟩⟩, ⟨.polynomial 91, [48, 91, 88], ⟨569, true, (287939/1000000)⟩⟩, ⟨.polynomial 92, [47, 91, 33], ⟨178, true, (33201/100000)⟩⟩, ⟨.polynomial 93, [92, 47, 62], ⟨189, true, (359993/1000000)⟩⟩, ⟨.polynomial 4, [19, 66, 121, 112, 79], ⟨29, true, (112689/1000000)⟩⟩]
def state16 : List Endpoint := [⟨29, true, (112689/1000000)⟩, ⟨189, true, (359993/1000000)⟩, ⟨178, true, (33201/100000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨489, true, (170117/500000)⟩, ⟨469, true, (307973/1000000)⟩, ⟨148, true, (15521/40000)⟩, ⟨139, true, (359743/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 5, [116, 113, 15, 69, 78], ⟨234, true, (120329/1000000)⟩⟩, ⟨.polynomial 7, [124, 108, 56, 17, 91], ⟨123, true, (104519/500000)⟩⟩, ⟨.polynomial 8, [0, 70, 118, 109, 84], ⟨138, true, (112909/1000000)⟩⟩, ⟨.polynomial 94, [113, 0, 111, 110, 57], ⟨358, true, (54429/500000)⟩⟩, ⟨.polynomial 95, [112, 110, 13, 46, 32], ⟨389, true, (130601/1000000)⟩⟩, ⟨.polynomial 96, [4, 108, 19, 113, 58], ⟨248, true, (133219/1000000)⟩⟩, ⟨.polynomial 97, [104, 43, 103, 58, 30], ⟨578, true, (221/1250)⟩⟩, ⟨.polynomial 98, [62, 58, 24, 33, 84], ⟨16, true, (9943/62500)⟩⟩]
def state17 : List Endpoint := [⟨16, true, (9943/62500)⟩, ⟨578, true, (221/1250)⟩, ⟨248, true, (133219/1000000)⟩, ⟨389, true, (130601/1000000)⟩, ⟨358, true, (54429/500000)⟩, ⟨138, true, (112909/1000000)⟩, ⟨123, true, (104519/500000)⟩, ⟨234, true, (120329/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨16, true, (9943/62500)⟩, ⟨578, true, (221/1250)⟩, ⟨248, true, (133219/1000000)⟩, ⟨389, true, (130601/1000000)⟩, ⟨358, true, (54429/500000)⟩, ⟨138, true, (112909/1000000)⟩, ⟨123, true, (104519/500000)⟩, ⟨29, true, (112689/1000000)⟩, ⟨189, true, (359993/1000000)⟩, ⟨178, true, (33201/100000)⟩, ⟨569, true, (287939/1000000)⟩, ⟨489, true, (170117/500000)⟩, ⟨469, true, (307973/1000000)⟩, ⟨148, true, (15521/40000)⟩, ⟨139, true, (359743/1000000)⟩, ⟨137, true, (342107/1000000)⟩, ⟨349, true, (389539/1000000)⟩, ⟨289, true, (350927/1000000)⟩, ⟨259, true, (70119/200000)⟩, ⟨258, true, (405233/1000000)⟩, ⟨125, true, (38273/100000)⟩, ⟨245, true, (63601/200000)⟩, ⟨235, true, (395759/1000000)⟩, ⟨15, true, (332059/1000000)⟩, ⟨39, true, (56351/125000)⟩, ⟨37, true, (420507/1000000)⟩, ⟨24, true, (153869/500000)⟩, ⟨367, true, (831/8000)⟩, ⟨689, false, (145579/500000)⟩, ⟨156, false, (515463/1000000)⟩, ⟨469, false, (563573/1000000)⟩, ⟨356, false, (192219/500000)⟩, ⟨36, true, (9843/50000)⟩, ⟨378, true, (95571/1000000)⟩, ⟨27, true, (34259/250000)⟩, ⟨678, true, (118803/1000000)⟩, ⟨568, true, (219233/1000000)⟩, ⟨468, true, (32053/200000)⟩, ⟨26, true, (60869/500000)⟩, ⟨368, true, (23417/250000)⟩, ⟨467, true, (121973/1000000)⟩, ⟨156, true, (334299/1000000)⟩, ⟨567, true, (101939/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨13, true, (149939/500000)⟩, ⟨359, true, (182777/500000)⟩, ⟨49, true, (343999/1000000)⟩, ⟨379, true, (801/8000)⟩, ⟨189, false, (171305031401463/251000000000000)⟩, ⟨589, false, (21762150359/31500500000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109644227/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294608209/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 38, 40, 43, 44, 45, 46, 49, 50, 54, 59, 60, 61, 62, 63, 68, 70, 71, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 99, [45, 74, 23, 5, 54], ⟨18, true, (35027/125000)⟩⟩, ⟨.polynomial 100, [24, 10, 0, 76, 52], ⟨17, true, (82341/500000)⟩⟩, ⟨.polynomial 19, [85, 73, 7, 43, 53], ⟨136, true, (6179/50000)⟩⟩, ⟨.polynomial 101, [0, 45, 30, 44, 34], ⟨167, true, (15387/125000)⟩⟩, ⟨.polynomial 102, [1, 14, 86, 45, 35], ⟨169, true, (17343/100000)⟩⟩, ⟨.polynomial 23, [12, 82, 97, 93, 69], ⟨129, true, (11437/100000)⟩⟩, ⟨.polynomial 24, [94, 74, 23, 82, 58], ⟨279, true, (27893/200000)⟩⟩, ⟨.polynomial 103, [27, 102, 81, 105, 26, 52, 74], ⟨128, true, (252889/1000000)⟩⟩]
def state18 : List Endpoint := [⟨128, true, (252889/1000000)⟩, ⟨279, true, (27893/200000)⟩, ⟨129, true, (11437/100000)⟩, ⟨169, true, (17343/100000)⟩, ⟨167, true, (15387/125000)⟩, ⟨136, true, (6179/50000)⟩, ⟨17, true, (82341/500000)⟩, ⟨18, true, (35027/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 104, [94, 8, 89, 40, 91, 102, 52], ⟨56, true, (96473/500000)⟩⟩, ⟨.polynomial 27, [95, 7, 90, 34, 94, 102, 63], ⟨47, true, (203407/1000000)⟩⟩, ⟨.polynomial 105, [51, 101, 81, 32, 46, 16, 61], ⟨236, true, (137397/1000000)⟩⟩, ⟨.polynomial 106, [94, 49, 34, 0, 56, 98, 78], ⟨126, true, (90131/500000)⟩⟩, ⟨.polynomial 107, [106, 27, 52, 57, 2, 9, 56], ⟨67, true, (64861/500000)⟩⟩, ⟨.polynomial 108, [107, 27, 25, 58, 60, 10, 57], ⟨69, true, (14591/62500)⟩⟩, ⟨.polynomial 109, [37, 41, 89, 46, 107, 11, 45], ⟨17, true, (4181/25000)⟩⟩, ⟨.polynomial 31, [28, 97, 26, 12, 92, 54, 64], ⟨346, true, (38193/250000)⟩⟩]
def state19 : List Endpoint := [⟨346, true, (38193/250000)⟩, ⟨17, true, (4181/25000)⟩, ⟨69, true, (14591/62500)⟩, ⟨67, true, (64861/500000)⟩, ⟨126, true, (90131/500000)⟩, ⟨236, true, (137397/1000000)⟩, ⟨47, true, (203407/1000000)⟩, ⟨56, true, (96473/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 32, [37, 98, 103, 32, 105, 62, 74], ⟨456, true, (16567/125000)⟩⟩, ⟨.polynomial 35, [100, 111, 40, 1, 62, 0, 84], ⟨146, true, (176859/1000000)⟩⟩, ⟨.polynomial 110, [43, 91, 66, 41, 42, 93, 72], ⟨79, true, (65191/500000)⟩⟩, ⟨.polynomial 111, [58, 92, 22, 60, 101, 93, 73], ⟨689, true, (66693/500000)⟩⟩, ⟨.polynomial 37, [53, 93, 88, 103, 23, 95, 71], ⟨379, true, (10339/100000)⟩⟩, ⟨.polynomial 39, [47, 93, 109, 114, 28, 101, 85], ⟨257, true, (123497/1000000)⟩⟩, ⟨.polynomial 112, [48, 92, 110, 7, 29, 100, 86], ⟨127, true, (184891/1000000)⟩⟩, ⟨.polynomial 113, [110, 31, 33, 15, 41, 94, 74], ⟨269, true, (20977/125000)⟩⟩]
def state20 : List Endpoint := [⟨269, true, (20977/125000)⟩, ⟨127, true, (184891/1000000)⟩, ⟨257, true, (123497/1000000)⟩, ⟨379, true, (10339/100000)⟩, ⟨689, true, (66693/500000)⟩, ⟨79, true, (65191/500000)⟩, ⟨146, true, (176859/1000000)⟩, ⟨456, true, (16567/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 41, [36, 29, 106, 37, 40, 95, 73], ⟨346, true, (31381/200000)⟩⟩, ⟨.polynomial 42, [35, 30, 107, 99, 71, 96, 74], ⟨356, true, (12001/62500)⟩⟩, ⟨.polynomial 44, [122, 97, 49, 65, 71, 62, 80], ⟨68, true, (166693/1000000)⟩⟩, ⟨.polynomial 114, [49, 98, 47, 66, 33, 63, 81], ⟨268, true, (67589/500000)⟩⟩, ⟨.polynomial 45, [112, 4, 30, 110, 119, 40, 56], ⟨234, true, (7781/40000)⟩⟩, ⟨.polynomial 49, [61, 123, 4], ⟨34, true, (89353/200000)⟩⟩, ⟨.polynomial 115, [62, 21, 4], ⟨35, true, (290911/500000)⟩⟩, ⟨.polynomial 50, [63, 18, 58], ⟨37, true, (430457/1000000)⟩⟩]
def state21 : List Endpoint := [⟨37, true, (430457/1000000)⟩, ⟨35, true, (290911/500000)⟩, ⟨34, true, (89353/200000)⟩, ⟨234, true, (7781/40000)⟩, ⟨268, true, (67589/500000)⟩, ⟨68, true, (166693/1000000)⟩, ⟨356, true, (12001/62500)⟩, ⟨346, true, (31381/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨37, true, (430457/1000000)⟩, ⟨35, true, (290911/500000)⟩, ⟨34, true, (89353/200000)⟩, ⟨234, true, (7781/40000)⟩, ⟨268, true, (67589/500000)⟩, ⟨68, true, (166693/1000000)⟩, ⟨356, true, (12001/62500)⟩, ⟨346, true, (31381/200000)⟩, ⟨269, true, (20977/125000)⟩, ⟨127, true, (184891/1000000)⟩, ⟨257, true, (123497/1000000)⟩, ⟨379, true, (10339/100000)⟩, ⟨689, true, (66693/500000)⟩, ⟨79, true, (65191/500000)⟩, ⟨146, true, (176859/1000000)⟩, ⟨456, true, (16567/125000)⟩, ⟨17, true, (4181/25000)⟩, ⟨69, true, (14591/62500)⟩, ⟨67, true, (64861/500000)⟩, ⟨126, true, (90131/500000)⟩, ⟨236, true, (137397/1000000)⟩, ⟨47, true, (203407/1000000)⟩, ⟨56, true, (96473/500000)⟩, ⟨128, true, (252889/1000000)⟩, ⟨279, true, (27893/200000)⟩, ⟨129, true, (11437/100000)⟩, ⟨169, true, (17343/100000)⟩, ⟨167, true, (15387/125000)⟩, ⟨136, true, (6179/50000)⟩, ⟨578, true, (221/1250)⟩, ⟨389, true, (130601/1000000)⟩, ⟨358, true, (54429/500000)⟩, ⟨138, true, (112909/1000000)⟩, ⟨123, true, (104519/500000)⟩, ⟨29, true, (112689/1000000)⟩, ⟨489, true, (170117/500000)⟩, ⟨469, true, (307973/1000000)⟩, ⟨24, true, (153869/500000)⟩, ⟨367, true, (831/8000)⟩, ⟨156, false, (515463/1000000)⟩, ⟨469, false, (563573/1000000)⟩, ⟨36, true, (9843/50000)⟩, ⟨378, true, (95571/1000000)⟩, ⟨27, true, (34259/250000)⟩, ⟨678, true, (118803/1000000)⟩, ⟨568, true, (219233/1000000)⟩, ⟨468, true, (32053/200000)⟩, ⟨26, true, (60869/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (171305031401463/251000000000000)⟩, ⟨589, false, (21762150359/31500500000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294608209/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 33, 35, 36, 37, 38, 39, 43, 44, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 75, 76, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 52, [93, 5, 46], ⟨48, true, (209979/500000)⟩⟩, ⟨.polynomial 53, [22, 14, 77], ⟨49, true, (426789/1000000)⟩⟩, ⟨.polynomial 54, [94, 18, 77], ⟨15, true, (8831/25000)⟩⟩, ⟨.polynomial 116, [25, 8, 48], ⟨58, true, (72359/125000)⟩⟩, ⟨.polynomial 117, [22, 9, 48], ⟨78, true, (207609/500000)⟩⟩, ⟨.polynomial 56, [25, 91, 11], ⟨235, true, (422413/1000000)⟩⟩, ⟨.polynomial 57, [94, 92, 21], ⟨245, true, (39817/125000)⟩⟩, ⟨.polynomial 118, [17, 16, 82], ⟨125, true, (100347/250000)⟩⟩]
def state22 : List Endpoint := [⟨125, true, (100347/250000)⟩, ⟨245, true, (39817/125000)⟩, ⟨235, true, (422413/1000000)⟩, ⟨78, true, (207609/500000)⟩, ⟨58, true, (72359/125000)⟩, ⟨15, true, (8831/25000)⟩, ⟨49, true, (426789/1000000)⟩, ⟨48, true, (209979/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [12, 16, 20], ⟨289, true, (21819/50000)⟩⟩, ⟨.polynomial 119, [16, 37, 23], ⟨134, true, (7146/15625)⟩⟩, ⟨.polynomial 62, [38, 48, 37], ⟨137, true, (350551/1000000)⟩⟩, ⟨.polynomial 63, [25, 57, 82], ⟨148, true, (107531/250000)⟩⟩, ⟨.polynomial 66, [41, 84, 81], ⟨589, true, (907/2500)⟩⟩, ⟨.polynomial 67, [40, 84, 57], ⟨178, true, (334899/1000000)⟩⟩, ⟨.polynomial 68, [85, 40, 26], ⟨189, true, (49977/125000)⟩⟩, ⟨.polynomial 72, [12], ⟨13, true, (8831/25000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (8831/25000)⟩, ⟨189, true, (49977/125000)⟩, ⟨178, true, (334899/1000000)⟩, ⟨589, true, (907/2500)⟩, ⟨148, true, (107531/250000)⟩, ⟨137, true, (350551/1000000)⟩, ⟨134, true, (7146/15625)⟩, ⟨289, true, (21819/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [83, 98, 33, 57, 15, 100, 51], ⟨468, true, (188147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [84, 99, 34, 58, 13, 48, 4], ⟨568, true, (110801/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [85, 100, 35, 59, 13, 60, 87], ⟨678, true, (64889/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [85, 2, 24, 112, 16, 100, 93], ⟨156, true, (69761/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [86, 3, 25, 113, 112, 100, 49], ⟨567, true, (103349/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [87, 4, 26, 114, 37, 99, 7], ⟨167, true, (70713/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [86, 97, 38, 114, 69, 108, 41], ⟨267, true, (21869/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [87, 98, 39, 115, 25, 108, 13], ⟨347, true, (108049/500000)⟩⟩]
def state24 : List Endpoint := [⟨347, true, (108049/500000)⟩, ⟨267, true, (21869/200000)⟩, ⟨167, true, (70713/500000)⟩, ⟨567, true, (103349/1000000)⟩, ⟨156, true, (69761/200000)⟩, ⟨678, true, (64889/500000)⟩, ⟨568, true, (110801/500000)⟩, ⟨468, true, (188147/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [88, 99, 40, 116, 25, 107], ⟨357, true, (179777/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [89, 100, 41, 117, 9, 80], ⟨137, false, (579703/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [90, 101, 42, 118, 25, 105, 14], ⟨478, true, (11661/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [90, 9, 32, 49, 123, 21, 117], ⟨236, true, (2432/15625)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [90, 100, 41, 120, 65, 21, 115], ⟨247, true, (364299/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [91, 101, 42, 121, 122, 44, 65], ⟨467, true, (65551/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [90, 36, 116, 2, 73, 30, 122], ⟨67, true, (36477/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [88, 67, 39, 119, 121, 115, 61], ⟨368, true, (96989/1000000)⟩⟩]
def state25 : List Endpoint := [⟨368, true, (96989/1000000)⟩, ⟨67, true, (36477/250000)⟩, ⟨467, true, (65551/500000)⟩, ⟨247, true, (364299/1000000)⟩, ⟨236, true, (2432/15625)⟩, ⟨478, true, (11661/62500)⟩, ⟨137, false, (579703/1000000)⟩, ⟨357, true, (179777/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [89, 108, 56, 3, 122, 116, 62], ⟨378, true, (27157/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [82, 47, 61, 40, 129, 70, 128], ⟨26, true, (64903/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [89, 109, 23, 9, 18, 31], ⟨17, true, (178757/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [9, 13, 73, 63, 84, 113], ⟨146, false, (10457/25000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [90, 62, 118, 64, 67, 110, 23], ⟨568, true, (233949/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,2, false⟩, [77, 107, 113, 7, 74, 3, 71], ⟨27, true, (1477/10000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [91, 107, 114, 11, 125, 29], ⟨279, true, (150871/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [78, 17, 18, 114, 113, 2], ⟨578, true, (90677/500000)⟩⟩]
def state26 : List Endpoint := [⟨578, true, (90677/500000)⟩, ⟨279, true, (150871/1000000)⟩, ⟨27, true, (1477/10000)⟩, ⟨568, true, (233949/1000000)⟩, ⟨146, false, (10457/25000)⟩, ⟨17, true, (178757/1000000)⟩, ⟨26, true, (64903/500000)⟩, ⟨378, true, (27157/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨578, true, (90677/500000)⟩, ⟨279, true, (150871/1000000)⟩, ⟨27, true, (1477/10000)⟩, ⟨568, true, (233949/1000000)⟩, ⟨146, false, (10457/25000)⟩, ⟨17, true, (178757/1000000)⟩, ⟨26, true, (64903/500000)⟩, ⟨378, true, (27157/250000)⟩, ⟨368, true, (96989/1000000)⟩, ⟨67, true, (36477/250000)⟩, ⟨467, true, (65551/500000)⟩, ⟨247, true, (364299/1000000)⟩, ⟨478, true, (11661/62500)⟩, ⟨357, true, (179777/1000000)⟩, ⟨347, true, (108049/500000)⟩, ⟨267, true, (21869/200000)⟩, ⟨167, true, (70713/500000)⟩, ⟨567, true, (103349/1000000)⟩, ⟨156, true, (69761/200000)⟩, ⟨678, true, (64889/500000)⟩, ⟨468, true, (188147/1000000)⟩, ⟨13, true, (8831/25000)⟩, ⟨189, true, (49977/125000)⟩, ⟨178, true, (334899/1000000)⟩, ⟨589, true, (907/2500)⟩, ⟨125, true, (100347/250000)⟩, ⟨235, true, (422413/1000000)⟩, ⟨49, true, (426789/1000000)⟩, ⟨35, true, (290911/500000)⟩, ⟨234, true, (7781/40000)⟩, ⟨268, true, (67589/500000)⟩, ⟨68, true, (166693/1000000)⟩, ⟨356, true, (12001/62500)⟩, ⟨346, true, (31381/200000)⟩, ⟨257, true, (123497/1000000)⟩, ⟨379, true, (10339/100000)⟩, ⟨689, true, (66693/500000)⟩, ⟨146, true, (176859/1000000)⟩, ⟨56, true, (96473/500000)⟩, ⟨128, true, (252889/1000000)⟩, ⟨129, true, (11437/100000)⟩, ⟨358, true, (54429/500000)⟩, ⟨138, true, (112909/1000000)⟩, ⟨123, true, (104519/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (171305031401463/251000000000000)⟩, ⟨589, false, (21762150359/31500500000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (294608209/625000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 32, 34, 38, 41, 43, 44, 45, 46, 47, 50, 51, 52, 54, 62, 63, 65, 71, 72, 73, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [48, 67, 3, 18, 28, 21, 90], ⟨36, true, (221481/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 2,3, false⟩, [49, 68, 4, 19, 27, 44, 87], ⟨236, true, (162811/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [50, 69, 5, 20, 46, 47, 82], ⟨346, false, (165669/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,5, true⟩, [51, 70, 6, 21, 54, 44], ⟨356, false, (362767/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,1, true⟩, [52, 71, 7, 22, 83, 46], ⟨136, true, (125559/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [53, 72, 8, 23, 53], ⟨156, false, (500747/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,8, false⟩, [54, 73, 9, 24, 54], ⟨568, false, (385891/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 1,9, true⟩, [55, 74, 10, 25, 76, 29], ⟨169, true, (89469/500000)⟩⟩]
def state27 : List Endpoint := [⟨169, true, (89469/500000)⟩, ⟨568, false, (385891/1000000)⟩, ⟨156, false, (500747/1000000)⟩, ⟨136, true, (125559/1000000)⟩, ⟨356, false, (362767/1000000)⟩, ⟨346, false, (165669/500000)⟩, ⟨236, true, (162811/1000000)⟩, ⟨36, true, (221481/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 8,9, true⟩, [56, 75, 11, 26, 32, 54], ⟨689, false, (277429/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 2,1, true⟩, [57, 32, 9, 80, 34, 48], ⟨127, true, (95411/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [58, 33, 10, 81, 54, 55, 90], ⟨347, false, (57703/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [59, 34, 11, 82, 59], ⟨178, false, (276671/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [59, 77, 80, 12, 44, 20, 90], ⟨367, true, (53433/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 4,5, false⟩, [1, 32, 80, 29, 90, 89, 88], ⟨456, true, (136623/1000000)⟩⟩, ⟨.polynomial 75, [20, 103, 98], ⟨24, true, (157903/500000)⟩⟩, ⟨.polynomial 120, [14, 104, 48], ⟨34, true, (235693/500000)⟩⟩]
def state28 : List Endpoint := [⟨34, true, (235693/500000)⟩, ⟨24, true, (157903/500000)⟩, ⟨456, true, (136623/1000000)⟩, ⟨367, true, (53433/500000)⟩, ⟨178, false, (276671/500000)⟩, ⟨347, false, (57703/125000)⟩, ⟨127, true, (95411/500000)⟩, ⟨689, false, (277429/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 121, [15, 54, 48], ⟨35, true, (606443/1000000)⟩⟩, ⟨.polynomial 76, [16, 26, 4], ⟨37, true, (94851/200000)⟩⟩, ⟨.polynomial 122, [107, 49, 38], ⟨48, true, (2799/6250)⟩⟩, ⟨.polynomial 78, [107, 24, 90], ⟨15, true, (364757/1000000)⟩⟩, ⟨.polynomial 79, [18, 102, 52], ⟨235, true, (447827/1000000)⟩⟩, ⟨.polynomial 123, [19, 36, 8], ⟨237, true, (189511/500000)⟩⟩, ⟨.polynomial 81, [106, 104, 8], ⟨245, true, (322623/1000000)⟩⟩, ⟨.polynomial 82, [57, 13, 94], ⟨125, true, (407319/1000000)⟩⟩]
def state29 : List Endpoint := [⟨125, true, (407319/1000000)⟩, ⟨245, true, (322623/1000000)⟩, ⟨237, true, (189511/500000)⟩, ⟨235, true, (447827/1000000)⟩, ⟨15, true, (364757/1000000)⟩, ⟨48, true, (2799/6250)⟩, ⟨37, true, (94851/200000)⟩, ⟨35, true, (606443/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 83, [106, 54, 27], ⟨258, true, (462127/1000000)⟩⟩, ⟨.polynomial 84, [59, 26, 93], ⟨259, true, (45921/125000)⟩⟩, ⟨.polynomial 124, [59, 21, 63], ⟨134, true, (459323/1000000)⟩⟩, ⟨.polynomial 0, [41, 62, 99], ⟨349, true, (51561/125000)⟩⟩, ⟨.polynomial 125, [41, 63, 96], ⟨359, true, (376167/1000000)⟩⟩, ⟨.polynomial 86, [24, 16, 45], ⟨137, true, (373851/1000000)⟩⟩, ⟨.polynomial 87, [25, 108, 22], ⟨139, true, (397497/1000000)⟩⟩, ⟨.polynomial 88, [68, 51, 98], ⟨148, true, (229003/500000)⟩⟩]
def state30 : List Endpoint := [⟨148, true, (229003/500000)⟩, ⟨139, true, (397497/1000000)⟩, ⟨137, true, (373851/1000000)⟩, ⟨359, true, (376167/1000000)⟩, ⟨349, true, (51561/125000)⟩, ⟨134, true, (459323/1000000)⟩, ⟨259, true, (45921/125000)⟩, ⟨258, true, (462127/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 89, [42, 104, 98], ⟨469, true, (158551/500000)⟩⟩, ⟨.polynomial 90, [45, 105, 98], ⟨489, true, (11643/31250)⟩⟩, ⟨.polynomial 91, [51, 102, 100], ⟨569, true, (289349/1000000)⟩⟩, ⟨.polynomial 92, [51, 102, 54], ⟨178, true, (91051/250000)⟩⟩, ⟨.polynomial 93, [103, 28, 72], ⟨189, true, (101331/250000)⟩⟩, ⟨.polynomial 4, [22, 77, 128, 120, 91], ⟨29, true, (28711/250000)⟩⟩, ⟨.polynomial 7, [130, 117, 59, 17, 102], ⟨123, true, (254117/1000000)⟩⟩, ⟨.polynomial 8, [0, 80, 125, 118, 95], ⟨138, true, (122451/1000000)⟩⟩]
def state31 : List Endpoint := [⟨138, true, (122451/1000000)⟩, ⟨123, true, (254117/1000000)⟩, ⟨29, true, (28711/250000)⟩, ⟨189, true, (101331/250000)⟩, ⟨178, true, (91051/250000)⟩, ⟨569, true, (289349/1000000)⟩, ⟨489, true, (11643/31250)⟩, ⟨469, true, (158551/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 94, [121, 0, 120, 119, 85], ⟨358, true, (27623/250000)⟩⟩, ⟨.polynomial 95, [121, 119, 13, 49, 38], ⟨389, true, (73423/500000)⟩⟩, ⟨.polynomial 126, [71, 10, 127, 122, 87], ⟨248, true, (18437/100000)⟩⟩, ⟨.polynomial 97, [114, 46, 113, 60, 37], ⟨578, true, (46671/250000)⟩⟩, ⟨.polynomial 98, [65, 62, 24, 39, 95], ⟨16, true, (7713/40000)⟩⟩, ⟨.polynomial 99, [66, 115, 25, 5, 96], ⟨18, true, (6613/20000)⟩⟩, ⟨.polynomial 127, [26, 14, 0, 123, 94], ⟨14, true, (156647/500000)⟩⟩, ⟨.polynomial 100, [27, 11, 1, 118, 95], ⟨17, true, (49413/250000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (49413/250000)⟩, ⟨14, true, (156647/500000)⟩, ⟨18, true, (6613/20000)⟩, ⟨16, true, (7713/40000)⟩, ⟨578, true, (46671/250000)⟩, ⟨248, true, (18437/100000)⟩, ⟨389, true, (73423/500000)⟩, ⟨358, true, (27623/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨17, true, (49413/250000)⟩, ⟨14, true, (156647/500000)⟩, ⟨16, true, (7713/40000)⟩, ⟨578, true, (46671/250000)⟩, ⟨248, true, (18437/100000)⟩, ⟨389, true, (73423/500000)⟩, ⟨358, true, (27623/250000)⟩, ⟨138, true, (122451/1000000)⟩, ⟨123, true, (254117/1000000)⟩, ⟨29, true, (28711/250000)⟩, ⟨189, true, (101331/250000)⟩, ⟨178, true, (91051/250000)⟩, ⟨569, true, (289349/1000000)⟩, ⟨489, true, (11643/31250)⟩, ⟨469, true, (158551/500000)⟩, ⟨139, true, (397497/1000000)⟩, ⟨137, true, (373851/1000000)⟩, ⟨359, true, (376167/1000000)⟩, ⟨349, true, (51561/125000)⟩, ⟨134, true, (459323/1000000)⟩, ⟨259, true, (45921/125000)⟩, ⟨258, true, (462127/1000000)⟩, ⟨125, true, (407319/1000000)⟩, ⟨245, true, (322623/1000000)⟩, ⟨237, true, (189511/500000)⟩, ⟨235, true, (447827/1000000)⟩, ⟨15, true, (364757/1000000)⟩, ⟨48, true, (2799/6250)⟩, ⟨37, true, (94851/200000)⟩, ⟨35, true, (606443/1000000)⟩, ⟨34, true, (235693/500000)⟩, ⟨24, true, (157903/500000)⟩, ⟨367, true, (53433/500000)⟩, ⟨347, false, (57703/125000)⟩, ⟨689, false, (277429/1000000)⟩, ⟨568, false, (385891/1000000)⟩, ⟨156, false, (500747/1000000)⟩, ⟨356, false, (362767/1000000)⟩, ⟨346, false, (165669/500000)⟩, ⟨236, true, (162811/1000000)⟩, ⟨36, true, (221481/1000000)⟩, ⟨27, true, (1477/10000)⟩, ⟨568, true, (233949/1000000)⟩, ⟨146, false, (10457/25000)⟩, ⟨26, true, (64903/500000)⟩, ⟨378, true, (27157/250000)⟩, ⟨368, true, (96989/1000000)⟩, ⟨467, true, (65551/500000)⟩, ⟨247, true, (364299/1000000)⟩, ⟨156, true, (69761/200000)⟩, ⟨678, true, (64889/500000)⟩, ⟨468, true, (188147/1000000)⟩, ⟨13, true, (8831/25000)⟩, ⟨49, true, (426789/1000000)⟩, ⟨356, true, (12001/62500)⟩, ⟨379, true, (10339/100000)⟩, ⟨56, true, (96473/500000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨189, false, (171305031401463/251000000000000)⟩, ⟨589, false, (21762150359/31500500000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 39, 41, 42, 44, 45, 46, 47, 50, 51, 52, 54, 55, 56, 58, 59, 66, 67, 68, 69, 75, 80, 83, 86, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 128, [46, 14, 90, 51, 38], ⟨689, true, (14563/100000)⟩⟩, ⟨.polynomial 129, [55, 80, 47, 50, 36], ⟨136, true, (133943/1000000)⟩⟩, ⟨.polynomial 130, [51, 1, 14, 81, 37], ⟨169, true, (201367/1000000)⟩⟩, ⟨.polynomial 131, [27, 87, 51, 58, 36], ⟨279, true, (3159/20000)⟩⟩, ⟨.polynomial 132, [20, 88, 59, 90, 37], ⟨179, true, (48073/500000)⟩⟩, ⟨.polynomial 23, [14, 90, 103, 100, 78], ⟨129, true, (115087/1000000)⟩⟩, ⟨.polynomial 103, [28, 107, 88, 109, 27, 58, 82], ⟨128, true, (151549/500000)⟩⟩, ⟨.polynomial 133, [57, 33, 18, 63, 86, 106, 78], ⟨167, true, (144049/1000000)⟩⟩]
def state33 : List Endpoint := [⟨167, true, (144049/1000000)⟩, ⟨128, true, (151549/500000)⟩, ⟨129, true, (115087/1000000)⟩, ⟨179, true, (48073/500000)⟩, ⟨279, true, (3159/20000)⟩, ⟨169, true, (201367/1000000)⟩, ⟨136, true, (133943/1000000)⟩, ⟨689, true, (14563/100000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 104, [101, 10, 97, 48, 99, 108, 66], ⟨56, true, (52063/250000)⟩⟩, ⟨.polynomial 27, [102, 9, 98, 37, 28, 108, 73], ⟨47, true, (227549/1000000)⟩⟩, ⟨.polynomial 106, [101, 54, 36, 49, 62, 104, 86], ⟨126, true, (104007/500000)⟩⟩, ⟨.polynomial 134, [42, 9, 107, 63, 111, 19, 69], ⟨26, true, (137009/1000000)⟩⟩, ⟨.polynomial 107, [112, 28, 59, 64, 2, 10, 70], ⟨67, true, (6189/40000)⟩⟩, ⟨.polynomial 108, [113, 28, 27, 65, 66, 11, 71], ⟨69, true, (71479/250000)⟩⟩, ⟨.polynomial 135, [41, 104, 27, 54, 67, 60, 83], ⟨346, true, (18889/100000)⟩⟩, ⟨.polynomial 109, [41, 47, 98, 55, 114, 13, 52], ⟨17, true, (198569/1000000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (198569/1000000)⟩, ⟨346, true, (18889/100000)⟩, ⟨69, true, (71479/250000)⟩, ⟨67, true, (6189/40000)⟩, ⟨26, true, (137009/1000000)⟩, ⟨126, true, (104007/500000)⟩, ⟨47, true, (227549/1000000)⟩, ⟨56, true, (52063/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 32, [39, 106, 110, 34, 112, 33, 83], ⟨456, true, (137251/1000000)⟩⟩, ⟨.polynomial 136, [120, 68, 114, 117, 118, 113, 55], ⟨28, true, (21003/200000)⟩⟩, ⟨.polynomial 137, [120, 32, 12, 118, 116, 114, 61], ⟨29, true, (11677/100000)⟩⟩, ⟨.polynomial 35, [110, 119, 45, 4, 71, 2, 95], ⟨146, true, (103779/500000)⟩⟩, ⟨.polynomial 37, [65, 101, 97, 111, 25, 103, 81], ⟨379, true, (106683/1000000)⟩⟩, ⟨.polynomial 39, [52, 101, 116, 120, 2, 109, 94], ⟨257, true, (124843/1000000)⟩⟩, ⟨.polynomial 113, [116, 32, 34, 15, 42, 101, 83], ⟨269, true, (192777/1000000)⟩⟩, ⟨.polynomial 42, [35, 30, 113, 105, 40, 102, 82], ⟨356, true, (197741/1000000)⟩⟩]
def state35 : List Endpoint := [⟨356, true, (197741/1000000)⟩, ⟨269, true, (192777/1000000)⟩, ⟨257, true, (124843/1000000)⟩, ⟨379, true, (106683/1000000)⟩, ⟨146, true, (103779/500000)⟩, ⟨29, true, (11677/100000)⟩, ⟨28, true, (21003/200000)⟩, ⟨456, true, (137251/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨356, true, (197741/1000000)⟩, ⟨269, true, (192777/1000000)⟩, ⟨257, true, (124843/1000000)⟩, ⟨379, true, (106683/1000000)⟩, ⟨146, true, (103779/500000)⟩, ⟨29, true, (11677/100000)⟩, ⟨28, true, (21003/200000)⟩, ⟨456, true, (137251/1000000)⟩, ⟨17, true, (198569/1000000)⟩, ⟨346, true, (18889/100000)⟩, ⟨69, true, (71479/250000)⟩, ⟨67, true, (6189/40000)⟩, ⟨26, true, (137009/1000000)⟩, ⟨126, true, (104007/500000)⟩, ⟨47, true, (227549/1000000)⟩, ⟨56, true, (52063/250000)⟩, ⟨167, true, (144049/1000000)⟩, ⟨179, true, (48073/500000)⟩, ⟨279, true, (3159/20000)⟩, ⟨169, true, (201367/1000000)⟩, ⟨136, true, (133943/1000000)⟩, ⟨689, true, (14563/100000)⟩, ⟨14, true, (156647/500000)⟩, ⟨578, true, (46671/250000)⟩, ⟨248, true, (18437/100000)⟩, ⟨389, true, (73423/500000)⟩, ⟨358, true, (27623/250000)⟩, ⟨123, true, (254117/1000000)⟩, ⟨489, true, (11643/31250)⟩, ⟨469, true, (158551/500000)⟩, ⟨125, true, (407319/1000000)⟩, ⟨237, true, (189511/500000)⟩, ⟨235, true, (447827/1000000)⟩, ⟨15, true, (364757/1000000)⟩, ⟨35, true, (606443/1000000)⟩, ⟨34, true, (235693/500000)⟩, ⟨367, true, (53433/500000)⟩, ⟨689, false, (277429/1000000)⟩, ⟨156, false, (500747/1000000)⟩, ⟨236, true, (162811/1000000)⟩, ⟨36, true, (221481/1000000)⟩, ⟨27, true, (1477/10000)⟩, ⟨568, true, (233949/1000000)⟩, ⟨378, true, (27157/250000)⟩, ⟨368, true, (96989/1000000)⟩, ⟨678, true, (64889/500000)⟩, ⟨468, true, (188147/1000000)⟩, ⟨13, true, (8831/25000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21762150359/31500500000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 32, 37, 38, 46, 48, 49, 50, 53, 54, 56, 58, 60, 63, 64, 65, 66, 69, 70, 74, 75, 76, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 44, [34, 69, 33, 44, 47, 42, 54], ⟨68, true, (198993/1000000)⟩⟩, ⟨.polynomial 114, [33, 70, 31, 45, 28, 43, 55], ⟨268, true, (5013/31250)⟩⟩, ⟨.polynomial 45, [83, 3, 26, 81, 88, 31, 39], ⟨234, true, (116363/500000)⟩⟩, ⟨.polynomial 138, [38, 20, 25, 6, 50, 77, 52], ⟨79, true, (154779/1000000)⟩⟩, ⟨.polynomial 139, [16, 93, 89], ⟨24, true, (323009/1000000)⟩⟩, ⟨.polynomial 49, [45, 94, 14], ⟨34, true, (503371/1000000)⟩⟩, ⟨.polynomial 115, [46, 21, 6], ⟨35, true, (313737/500000)⟩⟩, ⟨.polynomial 50, [47, 18, 43], ⟨37, true, (7548/15625)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (7548/15625)⟩, ⟨35, true, (313737/500000)⟩, ⟨34, true, (503371/1000000)⟩, ⟨24, true, (323009/1000000)⟩, ⟨79, true, (154779/1000000)⟩, ⟨234, true, (116363/500000)⟩, ⟨268, true, (5013/31250)⟩, ⟨68, true, (198993/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 52, [97, 7, 54], ⟨48, true, (24007/50000)⟩⟩, ⟨.polynomial 53, [23, 5, 83], ⟨49, true, (7427/15625)⟩⟩, ⟨.polynomial 54, [98, 18, 83], ⟨15, true, (384569/1000000)⟩⟩, ⟨.polynomial 116, [26, 10, 53], ⟨58, true, (320597/500000)⟩⟩, ⟨.polynomial 55, [100, 8, 82], ⟨59, true, (340779/1000000)⟩⟩, ⟨.polynomial 117, [24, 12, 58], ⟨78, true, (60437/125000)⟩⟩, ⟨.polynomial 56, [53, 97, 14], ⟨235, true, (28347/62500)⟩⟩, ⟨.polynomial 57, [100, 98, 22], ⟨245, true, (323251/1000000)⟩⟩]
def state37 : List Endpoint := [⟨245, true, (323251/1000000)⟩, ⟨235, true, (28347/62500)⟩, ⟨78, true, (60437/125000)⟩, ⟨59, true, (340779/1000000)⟩, ⟨58, true, (320597/500000)⟩, ⟨15, true, (384569/1000000)⟩, ⟨49, true, (7427/15625)⟩, ⟨48, true, (24007/50000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [14, 17, 37], ⟨289, true, (498823/1000000)⟩⟩, ⟨.polynomial 119, [26, 37, 21], ⟨134, true, (530391/1000000)⟩⟩, ⟨.polynomial 62, [38, 54, 34], ⟨137, true, (192429/500000)⟩⟩, ⟨.polynomial 63, [23, 65, 88], ⟨148, true, (97741/200000)⟩⟩, ⟨.polynomial 140, [95, 94, 37], ⟨149, true, (141073/500000)⟩⟩, ⟨.polynomial 66, [44, 91, 88], ⟨589, true, (93171/250000)⟩⟩, ⟨.polynomial 67, [38, 91, 67], ⟨178, true, (366827/1000000)⟩⟩, ⟨.polynomial 68, [92, 42, 44], ⟨189, true, (439997/1000000)⟩⟩]
def state38 : List Endpoint := [⟨189, true, (439997/1000000)⟩, ⟨178, true, (366827/1000000)⟩, ⟨589, true, (93171/250000)⟩, ⟨149, true, (141073/500000)⟩, ⟨148, true, (97741/200000)⟩, ⟨137, true, (192429/500000)⟩, ⟨134, true, (530391/1000000)⟩, ⟨289, true, (498823/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 72, [13], ⟨13, true, (384569/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [90, 104, 35, 65, 16, 106, 53], ⟨468, true, (26353/125000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [91, 105, 36, 66, 14, 52, 4], ⟨568, true, (59937/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [92, 106, 37, 67, 13, 70, 94], ⟨678, true, (17759/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [92, 2, 27, 117, 17, 106, 100], ⟨156, true, (359813/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [93, 3, 28, 118, 117, 106, 52], ⟨567, true, (10457/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [94, 4, 29, 119, 38, 105, 7], ⟨167, true, (156377/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [93, 104, 39, 119, 43, 114, 44], ⟨267, true, (7213/62500)⟩⟩]
def state39 : List Endpoint := [⟨267, true, (7213/62500)⟩, ⟨167, true, (156377/1000000)⟩, ⟨567, true, (10457/100000)⟩, ⟨156, true, (359813/1000000)⟩, ⟨678, true, (17759/125000)⟩, ⟨568, true, (59937/250000)⟩, ⟨468, true, (26353/125000)⟩, ⟨13, true, (384569/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [94, 105, 40, 120, 26, 114, 14], ⟨347, true, (234367/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [95, 106, 41, 121, 26, 113], ⟨357, true, (18621/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,1, false⟩, [96, 107, 42, 122, 9, 88], ⟨137, false, (575289/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [97, 108, 43, 123, 26, 111, 15], ⟨478, true, (203311/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [97, 9, 35, 51, 128, 21, 122], ⟨236, true, (174857/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [97, 107, 33, 125, 32, 21, 121], ⟨247, true, (187671/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [98, 108, 34, 126, 127, 45, 67], ⟨467, true, (33739/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [97, 39, 122, 2, 80, 31, 127], ⟨67, true, (155541/1000000)⟩⟩]
def state40 : List Endpoint := [⟨67, true, (155541/1000000)⟩, ⟨467, true, (33739/250000)⟩, ⟨247, true, (187671/500000)⟩, ⟨236, true, (174857/1000000)⟩, ⟨478, true, (203311/1000000)⟩, ⟨137, false, (575289/1000000)⟩, ⟨357, true, (18621/100000)⟩, ⟨347, true, (234367/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨67, true, (155541/1000000)⟩, ⟨467, true, (33739/250000)⟩, ⟨247, true, (187671/500000)⟩, ⟨478, true, (203311/1000000)⟩, ⟨137, false, (575289/1000000)⟩, ⟨357, true, (18621/100000)⟩, ⟨347, true, (234367/1000000)⟩, ⟨267, true, (7213/62500)⟩, ⟨167, true, (156377/1000000)⟩, ⟨567, true, (10457/100000)⟩, ⟨156, true, (359813/1000000)⟩, ⟨678, true, (17759/125000)⟩, ⟨468, true, (26353/125000)⟩, ⟨13, true, (384569/1000000)⟩, ⟨189, true, (439997/1000000)⟩, ⟨178, true, (366827/1000000)⟩, ⟨589, true, (93171/250000)⟩, ⟨149, true, (141073/500000)⟩, ⟨137, true, (192429/500000)⟩, ⟨289, true, (498823/1000000)⟩, ⟨59, true, (340779/1000000)⟩, ⟨15, true, (384569/1000000)⟩, ⟨49, true, (7427/15625)⟩, ⟨35, true, (313737/500000)⟩, ⟨24, true, (323009/1000000)⟩, ⟨234, true, (116363/500000)⟩, ⟨268, true, (5013/31250)⟩, ⟨68, true, (198993/1000000)⟩, ⟨356, true, (197741/1000000)⟩, ⟨269, true, (192777/1000000)⟩, ⟨257, true, (124843/1000000)⟩, ⟨379, true, (106683/1000000)⟩, ⟨146, true, (103779/500000)⟩, ⟨29, true, (11677/100000)⟩, ⟨28, true, (21003/200000)⟩, ⟨346, true, (18889/100000)⟩, ⟨69, true, (71479/250000)⟩, ⟨56, true, (52063/250000)⟩, ⟨279, true, (3159/20000)⟩, ⟨169, true, (201367/1000000)⟩, ⟨136, true, (133943/1000000)⟩, ⟨689, true, (14563/100000)⟩, ⟨389, true, (73423/500000)⟩, ⟨358, true, (27623/250000)⟩, ⟨123, true, (254117/1000000)⟩, ⟨469, true, (158551/500000)⟩, ⟨237, true, (189511/500000)⟩, ⟨367, true, (53433/500000)⟩, ⟨156, false, (500747/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨134, false, (721/1000)⟩, ⟨589, false, (21762150359/31500500000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨139, false, (172160817401463/251000000000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 23, 27, 29, 30, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 55, 58, 59, 60, 61, 65, 66, 67, 69, 71, 76, 78, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [57, 45, 29, 86, 87, 82, 42], ⟨368, true, (98713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [58, 76, 39, 3, 88, 83, 43], ⟨378, true, (58029/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [57, 76, 20, 7, 15, 23], ⟨17, true, (3276/15625)⟩⟩, ⟨.barycentric ⟨(3,7,1), 6, 4,1, true⟩, [7, 11, 50, 43, 53, 79], ⟨146, false, (198773/500000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 6, 5,8, true⟩, [58, 43, 84, 44, 47, 77, 20], ⟨568, true, (240809/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 2,9, true⟩, [58, 73, 80, 8, 90, 24], ⟨279, true, (31841/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,9, true⟩, [59, 74, 81, 9, 23, 20], ⟨179, true, (1506/15625)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [55, 15, 16, 81, 80, 2], ⟨578, true, (3793/20000)⟩⟩]
def state41 : List Endpoint := [⟨578, true, (3793/20000)⟩, ⟨179, true, (1506/15625)⟩, ⟨279, true, (31841/200000)⟩, ⟨568, true, (240809/1000000)⟩, ⟨146, false, (198773/500000)⟩, ⟨17, true, (3276/15625)⟩, ⟨378, true, (58029/500000)⟩, ⟨368, true, (98713/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(5,1,8), 6, 0,3, false⟩, [60, 78, 3, 18, 31, 21, 99], ⟨36, true, (118941/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [61, 79, 4, 19, 58, 59, 91], ⟨346, false, (5008/15625)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [62, 80, 5, 20, 62], ⟨156, false, (493887/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,8, false⟩, [63, 81, 6, 21, 63], ⟨568, false, (374883/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 1,9, true⟩, [64, 82, 7, 22, 84, 26], ⟨169, true, (201723/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [65, 28, 5, 87, 62, 63, 95], ⟨347, false, (89123/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 1,8, true⟩, [66, 29, 6, 88, 66], ⟨178, false, (272523/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [66, 83, 86, 7, 43, 14, 95], ⟨367, true, (26967/250000)⟩⟩]
def state42 : List Endpoint := [⟨367, true, (26967/250000)⟩, ⟨178, false, (272523/500000)⟩, ⟨347, false, (89123/200000)⟩, ⟨169, true, (201723/1000000)⟩, ⟨568, false, (374883/1000000)⟩, ⟨156, false, (493887/1000000)⟩, ⟨346, false, (5008/15625)⟩, ⟨36, true, (118941/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 2,3, false⟩, [1, 27, 86, 24, 60, 62, 103], ⟨236, true, (919/5000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 4,5, false⟩, [2, 28, 87, 25, 96, 95, 94], ⟨456, true, (70741/500000)⟩⟩, ⟨.polynomial 120, [9, 108, 53], ⟨34, true, (129943/250000)⟩⟩, ⟨.polynomial 77, [10, 55, 99], ⟨39, true, (308399/500000)⟩⟩, ⟨.polynomial 122, [110, 47, 32], ⟨48, true, (502817/1000000)⟩⟩, ⟨.polynomial 78, [110, 18, 95], ⟨15, true, (24729/62500)⟩⟩, ⟨.polynomial 141, [59, 49, 17], ⟨58, true, (324027/500000)⟩⟩, ⟨.polynomial 142, [23, 50, 34], ⟨78, true, (248303/500000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (248303/500000)⟩, ⟨58, true, (324027/500000)⟩, ⟨15, true, (24729/62500)⟩, ⟨48, true, (502817/1000000)⟩, ⟨39, true, (308399/500000)⟩, ⟨34, true, (129943/250000)⟩, ⟨456, true, (70741/500000)⟩, ⟨236, true, (919/5000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 79, [7, 108, 52], ⟨235, true, (474541/1000000)⟩⟩, ⟨.polynomial 123, [8, 32, 9], ⟨237, true, (101769/250000)⟩⟩, ⟨.polynomial 81, [112, 110, 8], ⟨245, true, (163741/500000)⟩⟩, ⟨.polynomial 83, [111, 53, 22], ⟨258, true, (19769/40000)⟩⟩, ⟨.polynomial 84, [58, 22, 99], ⟨259, true, (47131/125000)⟩⟩, ⟨.polynomial 0, [35, 60, 104], ⟨349, true, (8681/20000)⟩⟩, ⟨.polynomial 125, [35, 61, 101], ⟨359, true, (385893/1000000)⟩⟩, ⟨.polynomial 86, [71, 15, 39], ⟨137, true, (99547/250000)⟩⟩]
def state44 : List Endpoint := [⟨137, true, (99547/250000)⟩, ⟨359, true, (385893/1000000)⟩, ⟨349, true, (8681/20000)⟩, ⟨259, true, (47131/125000)⟩, ⟨258, true, (19769/40000)⟩, ⟨245, true, (163741/500000)⟩, ⟨237, true, (101769/250000)⟩, ⟨235, true, (474541/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨137, true, (99547/250000)⟩, ⟨359, true, (385893/1000000)⟩, ⟨349, true, (8681/20000)⟩, ⟨259, true, (47131/125000)⟩, ⟨258, true, (19769/40000)⟩, ⟨245, true, (163741/500000)⟩, ⟨237, true, (101769/250000)⟩, ⟨235, true, (474541/1000000)⟩, ⟨78, true, (248303/500000)⟩, ⟨58, true, (324027/500000)⟩, ⟨15, true, (24729/62500)⟩, ⟨48, true, (502817/1000000)⟩, ⟨39, true, (308399/500000)⟩, ⟨34, true, (129943/250000)⟩, ⟨367, true, (26967/250000)⟩, ⟨347, false, (89123/200000)⟩, ⟨169, true, (201723/1000000)⟩, ⟨568, false, (374883/1000000)⟩, ⟨156, false, (493887/1000000)⟩, ⟨346, false, (5008/15625)⟩, ⟨36, true, (118941/500000)⟩, ⟨578, true, (3793/20000)⟩, ⟨179, true, (1506/15625)⟩, ⟨568, true, (240809/1000000)⟩, ⟨146, false, (198773/500000)⟩, ⟨378, true, (58029/500000)⟩, ⟨368, true, (98713/1000000)⟩, ⟨467, true, (33739/250000)⟩, ⟨247, true, (187671/500000)⟩, ⟨478, true, (203311/1000000)⟩, ⟨167, true, (156377/1000000)⟩, ⟨567, true, (10457/100000)⟩, ⟨156, true, (359813/1000000)⟩, ⟨678, true, (17759/125000)⟩, ⟨468, true, (26353/125000)⟩, ⟨13, true, (384569/1000000)⟩, ⟨59, true, (340779/1000000)⟩, ⟨49, true, (7427/15625)⟩, ⟨24, true, (323009/1000000)⟩, ⟨234, true, (116363/500000)⟩, ⟨356, true, (197741/1000000)⟩, ⟨379, true, (106683/1000000)⟩, ⟨146, true, (103779/500000)⟩, ⟨29, true, (11677/100000)⟩, ⟨28, true, (21003/200000)⟩, ⟨56, true, (52063/250000)⟩, ⟨136, true, (133943/1000000)⟩, ⟨689, true, (14563/100000)⟩, ⟨389, true, (73423/500000)⟩, ⟨358, true, (27623/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (347/500)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 33, 34, 35, 40, 41, 42, 43, 44, 45, 52, 54, 56, 57, 60, 63, 64, 65, 66, 69, 72, 73, 74, 75, 82, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 87, [46, 78, 16], ⟨139, true, (214333/500000)⟩⟩, ⟨.polynomial 88, [43, 35, 69], ⟨148, true, (255691/500000)⟩⟩, ⟨.polynomial 143, [76, 75, 24], ⟨149, true, (17649/62500)⟩⟩, ⟨.polynomial 89, [30, 76, 70], ⟨469, true, (80239/250000)⟩⟩, ⟨.polynomial 90, [33, 77, 70], ⟨489, true, (389311/1000000)⟩⟩, ⟨.polynomial 91, [36, 74, 72], ⟨569, true, (29057/100000)⟩⟩, ⟨.polynomial 144, [27, 75, 72], ⟨589, true, (7513/20000)⟩⟩, ⟨.polynomial 92, [37, 75, 40], ⟨178, true, (391449/1000000)⟩⟩]
def state45 : List Endpoint := [⟨178, true, (391449/1000000)⟩, ⟨589, true, (7513/20000)⟩, ⟨569, true, (29057/100000)⟩, ⟨489, true, (389311/1000000)⟩, ⟨469, true, (80239/250000)⟩, ⟨149, true, (17649/62500)⟩, ⟨148, true, (255691/500000)⟩, ⟨139, true, (214333/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 93, [76, 24, 55], ⟨189, true, (440353/1000000)⟩⟩, ⟨.polynomial 7, [99, 88, 44, 16, 74], ⟨123, true, (56369/200000)⟩⟩, ⟨.polynomial 145, [100, 58, 22, 95, 66], ⟨38, true, (23579/250000)⟩⟩, ⟨.polynomial 8, [1, 60, 96, 90, 68], ⟨138, true, (127071/1000000)⟩⟩, ⟨.polynomial 94, [93, 0, 92, 91, 62], ⟨358, true, (27821/250000)⟩⟩, ⟨.polynomial 95, [93, 91, 15, 39, 32], ⟨389, true, (32133/200000)⟩⟩, ⟨.polynomial 146, [24, 89, 23, 91, 65], ⟨45, true, (262903/1000000)⟩⟩, ⟨.polynomial 97, [87, 38, 86, 46, 33], ⟨578, true, (48071/250000)⟩⟩]
def state46 : List Endpoint := [⟨578, true, (48071/250000)⟩, ⟨45, true, (262903/1000000)⟩, ⟨389, true, (32133/200000)⟩, ⟨358, true, (27821/250000)⟩, ⟨138, true, (127071/1000000)⟩, ⟨38, true, (23579/250000)⟩, ⟨123, true, (56369/200000)⟩, ⟨189, true, (440353/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 98, [51, 48, 26, 62, 69], ⟨16, true, (43667/200000)⟩⟩, ⟨.polynomial 99, [52, 88, 27, 5, 70], ⟨18, true, (18093/50000)⟩⟩, ⟨.polynomial 127, [28, 16, 0, 95, 69], ⟨14, true, (11451/31250)⟩⟩, ⟨.polynomial 100, [29, 11, 1, 91, 70], ⟨17, true, (227783/1000000)⟩⟩, ⟨.polynomial 128, [46, 16, 98, 54, 39], ⟨689, true, (80011/500000)⟩⟩, ⟨.polynomial 129, [61, 89, 47, 53, 38], ⟨136, true, (143799/1000000)⟩⟩, ⟨.polynomial 130, [54, 1, 16, 90, 39], ⟨169, true, (225673/1000000)⟩⟩, ⟨.polynomial 131, [29, 96, 51, 64, 38], ⟨279, true, (5463/31250)⟩⟩]
def state47 : List Endpoint := [⟨279, true, (5463/31250)⟩, ⟨169, true, (225673/1000000)⟩, ⟨136, true, (143799/1000000)⟩, ⟨689, true, (80011/500000)⟩, ⟨17, true, (227783/1000000)⟩, ⟨14, true, (11451/31250)⟩, ⟨18, true, (18093/50000)⟩, ⟨16, true, (43667/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 132, [24, 97, 65, 98, 39], ⟨179, true, (52683/500000)⟩⟩, ⟨.polynomial 23, [68, 22, 111, 108, 87], ⟨129, true, (58099/500000)⟩⟩, ⟨.polynomial 133, [59, 36, 18, 71, 94, 113, 86], ⟨167, true, (5219/31250)⟩⟩, ⟨.polynomial 104, [108, 10, 104, 47, 106, 115, 77], ⟨56, true, (218969/1000000)⟩⟩, ⟨.polynomial 147, [105, 36, 26, 115, 103, 8, 79], ⟨47, true, (15653/62500)⟩⟩, ⟨.polynomial 148, [64, 112, 28, 67, 115, 68, 93], ⟨124, true, (51377/100000)⟩⟩, ⟨.polynomial 149, [109, 74, 40, 115, 65, 34, 95], ⟨128, true, (42747/125000)⟩⟩, ⟨.polynomial 134, [69, 9, 115, 66, 119, 21, 81], ⟨26, true, (150381/1000000)⟩⟩]
def state48 : List Endpoint := [⟨26, true, (150381/1000000)⟩, ⟨128, true, (42747/125000)⟩, ⟨124, true, (51377/100000)⟩, ⟨47, true, (15653/62500)⟩, ⟨56, true, (218969/1000000)⟩, ⟨167, true, (5219/31250)⟩, ⟨129, true, (58099/500000)⟩, ⟨179, true, (52683/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 107, [120, 32, 59, 67, 3, 10, 82], ⟨67, true, (86647/500000)⟩⟩, ⟨.polynomial 108, [121, 32, 29, 68, 70, 11, 83], ⟨69, true, (160643/500000)⟩⟩, ⟨.polynomial 135, [45, 112, 29, 54, 71, 60, 92], ⟨346, true, (212543/1000000)⟩⟩, ⟨.polynomial 150, [44, 113, 28, 55, 71, 61, 93], ⟨356, true, (52273/250000)⟩⟩, ⟨.polynomial 32, [41, 114, 118, 38, 120, 37, 92], ⟨456, true, (35429/250000)⟩⟩, ⟨.polynomial 136, [127, 71, 122, 125, 26, 121, 56], ⟨28, true, (28881/250000)⟩⟩, ⟨.polynomial 137, [127, 34, 12, 126, 124, 122, 62], ⟨29, true, (124021/1000000)⟩⟩, ⟨.polynomial 35, [118, 127, 49, 4, 74, 2, 104], ⟨146, true, (231761/1000000)⟩⟩]
def state49 : List Endpoint := [⟨146, true, (231761/1000000)⟩, ⟨29, true, (124021/1000000)⟩, ⟨28, true, (28881/250000)⟩, ⟨456, true, (35429/250000)⟩, ⟨356, true, (52273/250000)⟩, ⟨346, true, (212543/1000000)⟩, ⟨69, true, (160643/500000)⟩, ⟨67, true, (86647/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨146, true, (231761/1000000)⟩, ⟨29, true, (124021/1000000)⟩, ⟨28, true, (28881/250000)⟩, ⟨456, true, (35429/250000)⟩, ⟨356, true, (52273/250000)⟩, ⟨346, true, (212543/1000000)⟩, ⟨69, true, (160643/500000)⟩, ⟨67, true, (86647/500000)⟩, ⟨26, true, (150381/1000000)⟩, ⟨128, true, (42747/125000)⟩, ⟨124, true, (51377/100000)⟩, ⟨47, true, (15653/62500)⟩, ⟨56, true, (218969/1000000)⟩, ⟨167, true, (5219/31250)⟩, ⟨179, true, (52683/500000)⟩, ⟨279, true, (5463/31250)⟩, ⟨169, true, (225673/1000000)⟩, ⟨136, true, (143799/1000000)⟩, ⟨689, true, (80011/500000)⟩, ⟨14, true, (11451/31250)⟩, ⟨578, true, (48071/250000)⟩, ⟨45, true, (262903/1000000)⟩, ⟨389, true, (32133/200000)⟩, ⟨358, true, (27821/250000)⟩, ⟨38, true, (23579/250000)⟩, ⟨123, true, (56369/200000)⟩, ⟨189, true, (440353/1000000)⟩, ⟨569, true, (29057/100000)⟩, ⟨489, true, (389311/1000000)⟩, ⟨469, true, (80239/250000)⟩, ⟨259, true, (47131/125000)⟩, ⟨15, true, (24729/62500)⟩, ⟨34, true, (129943/250000)⟩, ⟨367, true, (26967/250000)⟩, ⟨568, false, (374883/1000000)⟩, ⟨156, false, (493887/1000000)⟩, ⟨36, true, (118941/500000)⟩, ⟨568, true, (240809/1000000)⟩, ⟨378, true, (58029/500000)⟩, ⟨368, true, (98713/1000000)⟩, ⟨567, true, (10457/100000)⟩, ⟨156, true, (359813/1000000)⟩, ⟨678, true, (17759/125000)⟩, ⟨468, true, (26353/125000)⟩, ⟨13, true, (384569/1000000)⟩, ⟨24, true, (323009/1000000)⟩, ⟨234, true, (116363/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (10574340359/12600200000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 24, 25, 26, 27, 29, 30, 31, 34, 35, 36, 43, 50, 53, 54, 57, 58, 60, 63, 65, 66, 71, 72, 73, 74, 75, 78, 79, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128, 130] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 37, [38, 66, 62, 74, 22, 67, 48], ⟨379, true, (10907/100000)⟩⟩, ⟨.polynomial 39, [46, 66, 79, 82, 2, 72, 59], ⟨257, true, (25289/200000)⟩⟩, ⟨.polynomial 113, [79, 28, 29, 11, 32, 66, 50], ⟨269, true, (211897/1000000)⟩⟩, ⟨.polynomial 151, [35, 67, 22, 42, 47, 46, 50], ⟨68, true, (114831/500000)⟩⟩, ⟨.polynomial 152, [35, 46, 71, 0, 85, 68, 38], ⟨17, true, (28749/125000)⟩⟩, ⟨.polynomial 153, [51, 69, 15, 44, 30, 48, 52], ⟨268, true, (45693/250000)⟩⟩, ⟨.polynomial 138, [38, 20, 25, 5, 50, 74, 53], ⟨79, true, (36199/200000)⟩⟩, ⟨.polynomial 139, [15, 89, 86], ⟨24, true, (336381/1000000)⟩⟩]
def state50 : List Endpoint := [⟨24, true, (336381/1000000)⟩, ⟨79, true, (36199/200000)⟩, ⟨268, true, (45693/250000)⟩, ⟨17, true, (28749/125000)⟩, ⟨68, true, (114831/500000)⟩, ⟨269, true, (211897/1000000)⟩, ⟨257, true, (25289/200000)⟩, ⟨379, true, (10907/100000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 49, [44, 90, 13], ⟨34, true, (21737/40000)⟩⟩, ⟨.polynomial 115, [45, 21, 13], ⟨35, true, (665943/1000000)⟩⟩, ⟨.polynomial 50, [46, 17, 43], ⟨37, true, (129761/250000)⟩⟩, ⟨.polynomial 52, [93, 7, 54], ⟨48, true, (266743/500000)⟩⟩, ⟨.polynomial 53, [23, 5, 80], ⟨49, true, (524443/1000000)⟩⟩, ⟨.polynomial 54, [94, 8, 80], ⟨15, true, (51999/125000)⟩⟩, ⟨.polynomial 116, [26, 10, 51], ⟨58, true, (4309/6250)⟩⟩, ⟨.polynomial 55, [96, 8, 80], ⟨59, true, (73399/200000)⟩⟩]
def state51 : List Endpoint := [⟨59, true, (73399/200000)⟩, ⟨58, true, (4309/6250)⟩, ⟨15, true, (51999/125000)⟩, ⟨49, true, (524443/1000000)⟩, ⟨48, true, (266743/500000)⟩, ⟨37, true, (129761/250000)⟩, ⟨35, true, (665943/1000000)⟩, ⟨34, true, (21737/40000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 117, [23, 12, 58], ⟨78, true, (136257/250000)⟩⟩, ⟨.polynomial 57, [96, 94, 20], ⟨245, true, (81929/250000)⟩⟩, ⟨.polynomial 59, [16, 33, 83], ⟨259, true, (394261/1000000)⟩⟩, ⟨.polynomial 119, [24, 36, 19], ⟨134, true, (588103/1000000)⟩⟩, ⟨.polynomial 154, [24, 37, 61], ⟨135, true, (11136/15625)⟩⟩, ⟨.polynomial 62, [38, 54, 34], ⟨137, true, (16747/40000)⟩⟩, ⟨.polynomial 155, [39, 95, 38], ⟨139, true, (57809/125000)⟩⟩, ⟨.polynomial 63, [23, 66, 87], ⟨148, true, (107117/200000)⟩⟩]
def state52 : List Endpoint := [⟨148, true, (107117/200000)⟩, ⟨139, true, (57809/125000)⟩, ⟨137, true, (16747/40000)⟩, ⟨135, true, (11136/15625)⟩, ⟨134, true, (588103/1000000)⟩, ⟨259, true, (394261/1000000)⟩, ⟨245, true, (81929/250000)⟩, ⟨78, true, (136257/250000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 156, [91, 64, 37], ⟨156, true, (182289/500000)⟩⟩, ⟨.polynomial 65, [0, 62, 89], ⟨158, true, (698387/1000000)⟩⟩, ⟨.polynomial 65, [1, 74, 63], ⟨168, false, (222309/1000000)⟩⟩, ⟨.polynomial 66, [47, 92, 89], ⟨589, true, (94571/250000)⟩⟩, ⟨.polynomial 67, [41, 92, 70], ⟨178, true, (2513/6250)⟩⟩, ⟨.polynomial 68, [93, 45, 47], ⟨189, true, (95739/200000)⟩⟩, ⟨.polynomial 72, [16], ⟨13, true, (51999/125000)⟩⟩, ⟨.polynomial 74, [10], ⟨345, false, (4489/15625)⟩⟩]
def state53 : List Endpoint := [⟨345, false, (4489/15625)⟩, ⟨13, true, (51999/125000)⟩, ⟨189, true, (95739/200000)⟩, ⟨178, true, (2513/6250)⟩, ⟨589, true, (94571/250000)⟩, ⟨168, false, (222309/1000000)⟩, ⟨158, true, (698387/1000000)⟩, ⟨156, true, (182289/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [92, 105, 38, 68, 20, 107, 60], ⟨468, true, (227101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [93, 106, 39, 69, 18, 56, 5], ⟨568, true, (631/2500)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [94, 107, 40, 70, 17, 72, 96], ⟨678, true, (30499/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [94, 2, 31, 117, 21, 107, 9], ⟨156, true, (186057/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [95, 3, 32, 118, 117, 107, 56], ⟨567, true, (52631/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [96, 4, 33, 119, 32, 106, 8], ⟨167, true, (17249/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [95, 105, 33, 119, 29, 114, 18], ⟨347, true, (15509/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [96, 106, 34, 120, 29, 18], ⟨357, true, (97133/500000)⟩⟩]
def state54 : List Endpoint := [⟨357, true, (97133/500000)⟩, ⟨347, true, (15509/62500)⟩, ⟨167, true, (17249/100000)⟩, ⟨567, true, (52631/500000)⟩, ⟨156, true, (186057/500000)⟩, ⟨678, true, (30499/200000)⟩, ⟨568, true, (631/2500)⟩, ⟨468, true, (227101/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨357, true, (97133/500000)⟩, ⟨347, true, (15509/62500)⟩, ⟨167, true, (17249/100000)⟩, ⟨567, true, (52631/500000)⟩, ⟨156, true, (186057/500000)⟩, ⟨678, true, (30499/200000)⟩, ⟨568, true, (631/2500)⟩, ⟨468, true, (227101/1000000)⟩, ⟨345, false, (4489/15625)⟩, ⟨13, true, (51999/125000)⟩, ⟨189, true, (95739/200000)⟩, ⟨178, true, (2513/6250)⟩, ⟨168, false, (222309/1000000)⟩, ⟨158, true, (698387/1000000)⟩, ⟨148, true, (107117/200000)⟩, ⟨139, true, (57809/125000)⟩, ⟨137, true, (16747/40000)⟩, ⟨134, true, (588103/1000000)⟩, ⟨259, true, (394261/1000000)⟩, ⟨245, true, (81929/250000)⟩, ⟨59, true, (73399/200000)⟩, ⟨15, true, (51999/125000)⟩, ⟨49, true, (524443/1000000)⟩, ⟨48, true, (266743/500000)⟩, ⟨37, true, (129761/250000)⟩, ⟨24, true, (336381/1000000)⟩, ⟨79, true, (36199/200000)⟩, ⟨268, true, (45693/250000)⟩, ⟨17, true, (28749/125000)⟩, ⟨68, true, (114831/500000)⟩, ⟨269, true, (211897/1000000)⟩, ⟨379, true, (10907/100000)⟩, ⟨146, true, (231761/1000000)⟩, ⟨28, true, (28881/250000)⟩, ⟨456, true, (35429/250000)⟩, ⟨356, true, (52273/250000)⟩, ⟨346, true, (212543/1000000)⟩, ⟨69, true, (160643/500000)⟩, ⟨67, true, (86647/500000)⟩, ⟨56, true, (218969/1000000)⟩, ⟨279, true, (5463/31250)⟩, ⟨136, true, (143799/1000000)⟩, ⟨45, true, (262903/1000000)⟩, ⟨389, true, (32133/200000)⟩, ⟨358, true, (27821/250000)⟩, ⟨38, true, (23579/250000)⟩, ⟨469, true, (80239/250000)⟩, ⟨156, false, (493887/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨489, false, (43898356731/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 21, 22, 24, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 44, 45, 46, 47, 52, 55, 57, 61, 62, 63, 64, 69, 75, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [58, 67, 28, 80, 23, 70, 14], ⟨478, true, (108717/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 2,4, false⟩, [57, 66, 27, 81, 26, 20, 78], ⟨247, true, (7611/20000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [58, 67, 28, 82, 83, 36, 48], ⟨467, true, (138481/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [56, 49, 33, 81, 82, 77, 46], ⟨368, true, (100179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 3,8, false⟩, [57, 72, 44, 2, 83, 78, 47], ⟨378, true, (61189/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [56, 72, 21, 5, 14, 26], ⟨17, true, (48569/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [56, 68, 74, 5, 42, 2, 79], ⟨367, true, (109913/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [54, 9, 10, 74, 20, 13], ⟨578, true, (98187/500000)⟩⟩]
def state55 : List Endpoint := [⟨578, true, (98187/500000)⟩, ⟨367, true, (109913/1000000)⟩, ⟨17, true, (48569/200000)⟩, ⟨378, true, (61189/500000)⟩, ⟨368, true, (100179/1000000)⟩, ⟨467, true, (138481/1000000)⟩, ⟨247, true, (7611/20000)⟩, ⟨478, true, (108717/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 1,8, true⟩, [55, 10, 11, 75, 57, 20], ⟨178, false, (268647/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [58, 73, 15, 13, 17, 57, 83], ⟨346, false, (306313/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,1, true⟩, [59, 74, 16, 14, 59], ⟨156, false, (60287/125000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,8, false⟩, [60, 75, 17, 15, 60], ⟨568, false, (181291/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [61, 23, 4, 79, 20, 60, 86], ⟨347, false, (418853/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,5, true⟩, [62, 24, 5, 80, 64, 57], ⟨357, false, (169861/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [63, 25, 6, 81, 63], ⟨578, false, (41577/125000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,3, false⟩, [6, 20, 79, 17, 24, 39, 60], ⟨36, true, (25913/100000)⟩⟩]
def state56 : List Endpoint := [⟨36, true, (25913/100000)⟩, ⟨578, false, (41577/125000)⟩, ⟨357, false, (169861/500000)⟩, ⟨347, false, (418853/1000000)⟩, ⟨568, false, (181291/500000)⟩, ⟨156, false, (60287/125000)⟩, ⟨346, false, (306313/1000000)⟩, ⟨178, false, (268647/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 4,5, false⟩, [7, 21, 80, 18, 88, 87, 86], ⟨456, true, (14579/100000)⟩⟩, ⟨.polynomial 120, [1, 98, 53], ⟨34, true, (564673/1000000)⟩⟩, ⟨.polynomial 121, [2, 57, 53], ⟨35, true, (687191/1000000)⟩⟩, ⟨.polynomial 77, [3, 56, 92], ⟨39, true, (84177/125000)⟩⟩, ⟨.polynomial 122, [101, 49, 27], ⟨48, true, (549763/1000000)⟩⟩, ⟨.polynomial 78, [101, 15, 88], ⟨15, true, (85769/200000)⟩⟩, ⟨.polynomial 141, [61, 51, 28], ⟨58, true, (701031/1000000)⟩⟩, ⟨.polynomial 142, [61, 52, 28], ⟨78, true, (555451/1000000)⟩⟩]
def state57 : List Endpoint := [⟨78, true, (555451/1000000)⟩, ⟨58, true, (701031/1000000)⟩, ⟨15, true, (85769/200000)⟩, ⟨48, true, (549763/1000000)⟩, ⟨39, true, (84177/125000)⟩, ⟨35, true, (687191/1000000)⟩, ⟨34, true, (564673/1000000)⟩, ⟨456, true, (14579/100000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 81, [102, 100, 7], ⟨245, true, (33179/100000)⟩⟩, ⟨.polynomial 83, [101, 52, 31], ⟨258, true, (132043/250000)⟩⟩, ⟨.polynomial 0, [27, 57, 94], ⟨349, true, (225107/500000)⟩⟩, ⟨.polynomial 157, [62, 68, 31], ⟨135, true, (145001/200000)⟩⟩, ⟨.polynomial 86, [69, 21, 30], ⟨137, true, (213101/500000)⟩⟩, ⟨.polynomial 88, [61, 36, 93], ⟨148, true, (275931/500000)⟩⟩, ⟨.polynomial 89, [27, 98, 93], ⟨469, true, (324481/1000000)⟩⟩, ⟨.polynomial 90, [30, 99, 93], ⟨489, true, (201717/500000)⟩⟩]
def state58 : List Endpoint := [⟨489, true, (201717/500000)⟩, ⟨469, true, (324481/1000000)⟩, ⟨148, true, (275931/500000)⟩, ⟨137, true, (213101/500000)⟩, ⟨135, true, (145001/200000)⟩, ⟨349, true, (225107/500000)⟩, ⟨258, true, (132043/250000)⟩, ⟨245, true, (33179/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨489, true, (201717/500000)⟩, ⟨469, true, (324481/1000000)⟩, ⟨148, true, (275931/500000)⟩, ⟨137, true, (213101/500000)⟩, ⟨135, true, (145001/200000)⟩, ⟨349, true, (225107/500000)⟩, ⟨258, true, (132043/250000)⟩, ⟨245, true, (33179/100000)⟩, ⟨78, true, (555451/1000000)⟩, ⟨58, true, (701031/1000000)⟩, ⟨15, true, (85769/200000)⟩, ⟨48, true, (549763/1000000)⟩, ⟨39, true, (84177/125000)⟩, ⟨35, true, (687191/1000000)⟩, ⟨34, true, (564673/1000000)⟩, ⟨456, true, (14579/100000)⟩, ⟨36, true, (25913/100000)⟩, ⟨578, false, (41577/125000)⟩, ⟨357, false, (169861/500000)⟩, ⟨347, false, (418853/1000000)⟩, ⟨568, false, (181291/500000)⟩, ⟨156, false, (60287/125000)⟩, ⟨346, false, (306313/1000000)⟩, ⟨578, true, (98187/500000)⟩, ⟨367, true, (109913/1000000)⟩, ⟨378, true, (61189/500000)⟩, ⟨368, true, (100179/1000000)⟩, ⟨467, true, (138481/1000000)⟩, ⟨167, true, (17249/100000)⟩, ⟨567, true, (52631/500000)⟩, ⟨156, true, (186057/500000)⟩, ⟨678, true, (30499/200000)⟩, ⟨568, true, (631/2500)⟩, ⟨468, true, (227101/1000000)⟩, ⟨13, true, (51999/125000)⟩, ⟨189, true, (95739/200000)⟩, ⟨139, true, (57809/125000)⟩, ⟨134, true, (588103/1000000)⟩, ⟨259, true, (394261/1000000)⟩, ⟨59, true, (73399/200000)⟩, ⟨49, true, (524443/1000000)⟩, ⟨379, true, (10907/100000)⟩, ⟨28, true, (28881/250000)⟩, ⟨56, true, (218969/1000000)⟩, ⟨45, true, (262903/1000000)⟩, ⟨389, true, (32133/200000)⟩, ⟨358, true, (27821/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 34, 35, 36, 37, 38, 39, 41, 42, 47, 49, 50, 52, 54, 63, 65, 71, 74, 75, 76, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 1, [30, 32, 62], ⟨158, true, (358757/500000)⟩⟩, ⟨.polynomial 91, [30, 64, 62], ⟨569, true, (145631/500000)⟩⟩, ⟨.polynomial 144, [25, 65, 62], ⟨589, true, (191187/500000)⟩⟩, ⟨.polynomial 92, [31, 65, 34], ⟨178, true, (83597/200000)⟩⟩, ⟨.polynomial 158, [18, 14, 38, 48, 63], ⟨14, true, (80211/200000)⟩⟩, ⟨.polynomial 145, [84, 50, 17, 81, 57], ⟨38, true, (20603/200000)⟩⟩, ⟨.polynomial 159, [40, 52, 0, 10, 65], ⟨138, true, (69013/500000)⟩⟩, ⟨.polynomial 94, [80, 0, 79, 11, 54], ⟨358, true, (2929/25000)⟩⟩]
def state59 : List Endpoint := [⟨358, true, (2929/25000)⟩, ⟨138, true, (69013/500000)⟩, ⟨38, true, (20603/200000)⟩, ⟨14, true, (80211/200000)⟩, ⟨178, true, (83597/200000)⟩, ⟨589, true, (191187/500000)⟩, ⟨569, true, (145631/500000)⟩, ⟨158, true, (358757/500000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 95, [80, 79, 13, 34, 30], ⟨389, true, (175477/1000000)⟩⟩, ⟨.polynomial 160, [23, 79, 4, 82, 56], ⟨45, true, (287207/1000000)⟩⟩, ⟨.polynomial 97, [75, 42, 9, 39, 31], ⟨578, true, (51317/250000)⟩⟩, ⟨.polynomial 99, [45, 10, 21, 4, 60], ⟨18, true, (408071/1000000)⟩⟩, ⟨.polynomial 128, [38, 13, 83, 45, 34], ⟨689, true, (175071/1000000)⟩⟩, ⟨.polynomial 130, [43, 0, 11, 75, 33], ⟨169, true, (12719/50000)⟩⟩, ⟨.polynomial 20, [91, 10, 22, 79, 31], ⟨17, true, (136087/500000)⟩⟩, ⟨.polynomial 132, [18, 81, 56, 82, 34], ⟨179, true, (118849/1000000)⟩⟩]
def state60 : List Endpoint := [⟨179, true, (118849/1000000)⟩, ⟨17, true, (136087/500000)⟩, ⟨169, true, (12719/50000)⟩, ⟨689, true, (175071/1000000)⟩, ⟨18, true, (408071/1000000)⟩, ⟨578, true, (51317/250000)⟩, ⟨45, true, (287207/1000000)⟩, ⟨389, true, (175477/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 161, [10, 15, 4, 8, 71], ⟨138, true, (34719/250000)⟩⟩, ⟨.polynomial 162, [79, 30, 43, 27, 0, 60, 72], ⟨136, true, (156623/1000000)⟩⟩, ⟨.polynomial 133, [49, 28, 14, 61, 80, 95, 73], ⟨167, true, (94451/500000)⟩⟩, ⟨.polynomial 147, [89, 27, 21, 96, 87, 4, 67], ⟨47, true, (13991/50000)⟩⟩, ⟨.polynomial 149, [24, 62, 30, 96, 54, 26, 79], ⟨128, true, (78347/200000)⟩⟩, ⟨.polynomial 163, [76, 68, 31, 93, 9, 94, 20], ⟨34, false, (754927/1000000)⟩⟩, ⟨.polynomial 164, [12, 4, 37, 56, 100, 26, 69], ⟨56, true, (120011/500000)⟩⟩, ⟨.polynomial 107, [101, 26, 50, 57, 3, 5, 70], ⟨67, true, (97829/500000)⟩⟩]
def state61 : List Endpoint := [⟨67, true, (97829/500000)⟩, ⟨56, true, (120011/500000)⟩, ⟨34, false, (754927/1000000)⟩, ⟨128, true, (78347/200000)⟩, ⟨47, true, (13991/50000)⟩, ⟨167, true, (94451/500000)⟩, ⟨136, true, (156623/1000000)⟩, ⟨138, true, (34719/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 108, [102, 60, 25, 58, 64, 6, 71], ⟨69, true, (45099/125000)⟩⟩, ⟨.polynomial 135, [78, 47, 36, 96, 65, 51, 41], ⟨489, false, (318017/500000)⟩⟩, ⟨.polynomial 135, [37, 97, 26, 42, 66, 52, 79], ⟨346, true, (118773/500000)⟩⟩, ⟨.polynomial 150, [36, 98, 24, 43, 66, 53, 80], ⟨356, true, (114687/500000)⟩⟩, ⟨.polynomial 35, [32, 106, 38, 1, 62, 43, 87], ⟨146, true, (32793/125000)⟩⟩, ⟨.polynomial 165, [45, 29, 100, 40, 4, 101, 87], ⟨468, true, (56919/250000)⟩⟩, ⟨.polynomial 37, [55, 94, 90, 34, 21, 95, 78], ⟨379, true, (7183/62500)⟩⟩, ⟨.polynomial 166, [45, 96, 68, 108, 65, 100, 49], ⟨14, true, (85891/200000)⟩⟩]
def state62 : List Endpoint := [⟨14, true, (85891/200000)⟩, ⟨379, true, (7183/62500)⟩, ⟨468, true, (56919/250000)⟩, ⟨146, true, (32793/125000)⟩, ⟨356, true, (114687/500000)⟩, ⟨346, true, (118773/500000)⟩, ⟨489, false, (318017/500000)⟩, ⟨69, true, (45099/125000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨14, true, (85891/200000)⟩, ⟨379, true, (7183/62500)⟩, ⟨468, true, (56919/250000)⟩, ⟨146, true, (32793/125000)⟩, ⟨356, true, (114687/500000)⟩, ⟨346, true, (118773/500000)⟩, ⟨489, false, (318017/500000)⟩, ⟨69, true, (45099/125000)⟩, ⟨67, true, (97829/500000)⟩, ⟨56, true, (120011/500000)⟩, ⟨34, false, (754927/1000000)⟩, ⟨128, true, (78347/200000)⟩, ⟨167, true, (94451/500000)⟩, ⟨136, true, (156623/1000000)⟩, ⟨138, true, (34719/250000)⟩, ⟨179, true, (118849/1000000)⟩, ⟨17, true, (136087/500000)⟩, ⟨169, true, (12719/50000)⟩, ⟨689, true, (175071/1000000)⟩, ⟨578, true, (51317/250000)⟩, ⟨45, true, (287207/1000000)⟩, ⟨389, true, (175477/1000000)⟩, ⟨358, true, (2929/25000)⟩, ⟨38, true, (20603/200000)⟩, ⟨589, true, (191187/500000)⟩, ⟨569, true, (145631/500000)⟩, ⟨489, true, (201717/500000)⟩, ⟨148, true, (275931/500000)⟩, ⟨245, true, (33179/100000)⟩, ⟨34, true, (564673/1000000)⟩, ⟨36, true, (25913/100000)⟩, ⟨367, true, (109913/1000000)⟩, ⟨378, true, (61189/500000)⟩, ⟨368, true, (100179/1000000)⟩, ⟨567, true, (52631/500000)⟩, ⟨156, true, (186057/500000)⟩, ⟨678, true, (30499/200000)⟩, ⟨568, true, (631/2500)⟩, ⟨13, true, (51999/125000)⟩, ⟨189, true, (95739/200000)⟩, ⟨259, true, (394261/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨289, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 29, 30, 32, 34, 39, 46, 48, 56, 57, 58, 61, 62, 63, 64, 66, 67, 70, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 113, [68, 39, 25, 11, 40, 56, 42], ⟨269, true, (47187/200000)⟩⟩, ⟨.polynomial 167, [65, 37, 28, 35, 63, 13, 43], ⟨467, true, (142811/1000000)⟩⟩, ⟨.polynomial 151, [31, 58, 2, 35, 40, 4, 43], ⟨68, true, (263867/1000000)⟩⟩, ⟨.polynomial 138, [32, 18, 3, 4, 41, 63, 44], ⟨79, true, (215193/1000000)⟩⟩, ⟨.polynomial 168, [32, 22, 72, 30, 73, 28, 48], ⟨456, true, (149649/1000000)⟩⟩, ⟨.polynomial 49, [35, 77, 10], ⟨34, true, (147419/250000)⟩⟩, ⟨.polynomial 115, [36, 15, 10], ⟨35, true, (364263/500000)⟩⟩, ⟨.polynomial 52, [79, 4, 9], ⟨48, true, (584543/1000000)⟩⟩]
def state63 : List Endpoint := [⟨48, true, (584543/1000000)⟩, ⟨35, true, (364263/500000)⟩, ⟨34, true, (147419/250000)⟩, ⟨456, true, (149649/1000000)⟩, ⟨79, true, (215193/1000000)⟩, ⟨68, true, (263867/1000000)⟩, ⟨467, true, (142811/1000000)⟩, ⟨269, true, (47187/200000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 54, [79, 24, 67], ⟨15, true, (229087/500000)⟩⟩, ⟨.polynomial 116, [18, 6, 46], ⟨58, true, (756289/1000000)⟩⟩, ⟨.polynomial 117, [18, 7, 46], ⟨78, true, (30601/50000)⟩⟩, ⟨.polynomial 119, [16, 24, 14], ⟨134, true, (656513/1000000)⟩⟩, ⟨.polynomial 119, [53, 17, 25], ⟨146, false, (326831/1000000)⟩⟩, ⟨.polynomial 154, [17, 26, 48], ⟨135, true, (758111/1000000)⟩⟩, ⟨.polynomial 62, [27, 45, 26], ⟨137, true, (227719/500000)⟩⟩, ⟨.polynomial 63, [18, 17, 71], ⟨148, true, (29151/50000)⟩⟩]
def state64 : List Endpoint := [⟨148, true, (29151/50000)⟩, ⟨137, true, (227719/500000)⟩, ⟨135, true, (758111/1000000)⟩, ⟨146, false, (326831/1000000)⟩, ⟨134, true, (656513/1000000)⟩, ⟨78, true, (30601/50000)⟩, ⟨58, true, (756289/1000000)⟩, ⟨15, true, (229087/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 140, [77, 76, 31], ⟨149, true, (304849/1000000)⟩⟩, ⟨.polynomial 169, [15, 77, 72], ⟨469, true, (328811/1000000)⟩⟩, ⟨.polynomial 156, [77, 52, 30], ⟨156, true, (96791/250000)⟩⟩, ⟨.polynomial 65, [0, 61, 75], ⟨568, false, (86883/250000)⟩⟩, ⟨.polynomial 65, [1, 57, 76], ⟨158, true, (183141/250000)⟩⟩, ⟨.polynomial 66, [40, 78, 75], ⟨589, true, (97817/250000)⟩⟩, ⟨.polynomial 67, [34, 78, 58], ⟨178, true, (434397/1000000)⟩⟩, ⟨.polynomial 68, [79, 40, 41], ⟨189, true, (522451/1000000)⟩⟩]
def state65 : List Endpoint := [⟨189, true, (522451/1000000)⟩, ⟨178, true, (434397/1000000)⟩, ⟨589, true, (97817/250000)⟩, ⟨158, true, (183141/250000)⟩, ⟨568, false, (86883/250000)⟩, ⟨156, true, (96791/250000)⟩, ⟨469, true, (328811/1000000)⟩, ⟨149, true, (304849/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 72, [15], ⟨13, true, (229087/500000)⟩⟩, ⟨.polynomial 73, [13], ⟨145, false, (343487/1000000)⟩⟩, ⟨.polynomial 74, [12], ⟨345, false, (241889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [37, 32, 99, 57, 18, 13, 91], ⟨156, true, (394401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [38, 33, 100, 58, 44, 13, 89], ⟨167, true, (48507/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [81, 94, 36, 59, 21, 95, 55], ⟨468, true, (244793/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [82, 95, 37, 60, 20, 52, 8], ⟨568, true, (137071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 7,8, true⟩, [83, 96, 38, 61, 20, 63, 85], ⟨678, true, (163831/1000000)⟩⟩]
def state66 : List Endpoint := [⟨678, true, (163831/1000000)⟩, ⟨568, true, (137071/500000)⟩, ⟨468, true, (244793/1000000)⟩, ⟨167, true, (48507/250000)⟩, ⟨156, true, (394401/1000000)⟩, ⟨345, false, (241889/1000000)⟩, ⟨145, false, (343487/1000000)⟩, ⟨13, true, (229087/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨678, true, (163831/1000000)⟩, ⟨568, true, (137071/500000)⟩, ⟨468, true, (244793/1000000)⟩, ⟨167, true, (48507/250000)⟩, ⟨156, true, (394401/1000000)⟩, ⟨345, false, (241889/1000000)⟩, ⟨145, false, (343487/1000000)⟩, ⟨13, true, (229087/500000)⟩, ⟨189, true, (522451/1000000)⟩, ⟨178, true, (434397/1000000)⟩, ⟨158, true, (183141/250000)⟩, ⟨568, false, (86883/250000)⟩, ⟨469, true, (328811/1000000)⟩, ⟨149, true, (304849/1000000)⟩, ⟨148, true, (29151/50000)⟩, ⟨137, true, (227719/500000)⟩, ⟨135, true, (758111/1000000)⟩, ⟨146, false, (326831/1000000)⟩, ⟨134, true, (656513/1000000)⟩, ⟨15, true, (229087/500000)⟩, ⟨48, true, (584543/1000000)⟩, ⟨35, true, (364263/500000)⟩, ⟨34, true, (147419/250000)⟩, ⟨456, true, (149649/1000000)⟩, ⟨79, true, (215193/1000000)⟩, ⟨68, true, (263867/1000000)⟩, ⟨269, true, (47187/200000)⟩, ⟨379, true, (7183/62500)⟩, ⟨146, true, (32793/125000)⟩, ⟨356, true, (114687/500000)⟩, ⟨346, true, (118773/500000)⟩, ⟨489, false, (318017/500000)⟩, ⟨69, true, (45099/125000)⟩, ⟨67, true, (97829/500000)⟩, ⟨56, true, (120011/500000)⟩, ⟨136, true, (156623/1000000)⟩, ⟨138, true, (34719/250000)⟩, ⟨17, true, (136087/500000)⟩, ⟨689, true, (175071/1000000)⟩, ⟨578, true, (51317/250000)⟩, ⟨45, true, (287207/1000000)⟩, ⟨389, true, (175477/1000000)⟩, ⟨38, true, (20603/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 31, 33, 35, 36, 37, 38, 39, 40, 41, 45, 46, 48, 50, 51, 52, 53, 55, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,7, false⟩, [52, 2, 25, 72, 71, 64, 39], ⟨567, true, (21373/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,5, false⟩, [52, 61, 38, 72, 22, 17], ⟨357, true, (209483/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [53, 62, 39, 73, 22, 65, 16], ⟨478, true, (231313/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,6, true⟩, [52, 61, 27, 74, 75, 26, 15], ⟨467, true, (144699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [50, 16, 30, 73, 74, 71, 45], ⟨368, true, (101751/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,1, true⟩, [48, 33, 40, 35, 50, 11], ⟨156, false, (471933/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 6, 1,8, true⟩, [51, 10, 41, 35, 42, 50], ⟨168, false, (176159/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,1, true⟩, [52, 67, 22, 5, 14, 26], ⟨17, true, (286687/1000000)⟩⟩]
def state67 : List Endpoint := [⟨17, true, (286687/1000000)⟩, ⟨168, false, (176159/1000000)⟩, ⟨156, false, (471933/1000000)⟩, ⟨368, true, (101751/1000000)⟩, ⟨467, true, (144699/1000000)⟩, ⟨478, true, (231313/1000000)⟩, ⟨357, true, (209483/1000000)⟩, ⟨567, true, (21373/200000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [14, 68, 70, 72, 30, 29, 15], ⟨37, true, (566977/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 5,1, true⟩, [15, 69, 71, 73, 15], ⟨157, false, (157487/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 3,6, true⟩, [41, 65, 71, 7, 40, 5, 76], ⟨367, true, (57707/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,9, true⟩, [42, 66, 72, 8, 24, 19], ⟨179, true, (60483/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 3,4, false⟩, [6, 15, 11, 72, 80, 30, 42], ⟨347, true, (266673/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 4,8, true⟩, [7, 16, 12, 73, 76, 27, 15], ⟨478, true, (233873/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 5,8, true⟩, [8, 17, 13, 74, 24, 15], ⟨578, true, (43981/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 1,8, true⟩, [9, 18, 14, 75, 59, 8], ⟨178, false, (511879/1000000)⟩⟩]
def state68 : List Endpoint := [⟨178, false, (511879/1000000)⟩, ⟨578, true, (43981/200000)⟩, ⟨478, true, (233873/1000000)⟩, ⟨347, true, (266673/1000000)⟩, ⟨179, true, (60483/500000)⟩, ⟨367, true, (57707/500000)⟩, ⟨157, false, (157487/1000000)⟩, ⟨37, true, (566977/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 6,8, true⟩, [10, 19, 15, 76, 27, 73], ⟨678, false, (179293/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 3,4, true⟩, [61, 74, 18, 21, 22, 60, 84], ⟨346, false, (69823/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 5,8, false⟩, [62, 75, 19, 22, 62], ⟨568, false, (68059/200000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 6, 1,9, true⟩, [63, 76, 20, 23, 78, 27], ⟨169, true, (259399/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,4, true⟩, [64, 29, 5, 80, 25, 63, 87], ⟨347, false, (378089/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 5,8, false⟩, [65, 30, 6, 81, 65], ⟨578, false, (300299/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,3, false⟩, [6, 22, 79, 25, 29, 13, 64], ⟨36, true, (15049/50000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 0,5, false⟩, [7, 23, 80, 26, 42, 94, 73], ⟨56, false, (136591/500000)⟩⟩]
def state69 : List Endpoint := [⟨56, false, (136591/500000)⟩, ⟨36, true, (15049/50000)⟩, ⟨578, false, (300299/1000000)⟩, ⟨347, false, (378089/1000000)⟩, ⟨169, true, (259399/1000000)⟩, ⟨568, false, (68059/200000)⟩, ⟨346, false, (69823/250000)⟩, ⟨678, false, (179293/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨56, false, (136591/500000)⟩, ⟨36, true, (15049/50000)⟩, ⟨578, false, (300299/1000000)⟩, ⟨347, false, (378089/1000000)⟩, ⟨169, true, (259399/1000000)⟩, ⟨568, false, (68059/200000)⟩, ⟨346, false, (69823/250000)⟩, ⟨678, false, (179293/1000000)⟩, ⟨178, false, (511879/1000000)⟩, ⟨578, true, (43981/200000)⟩, ⟨478, true, (233873/1000000)⟩, ⟨347, true, (266673/1000000)⟩, ⟨179, true, (60483/500000)⟩, ⟨367, true, (57707/500000)⟩, ⟨157, false, (157487/1000000)⟩, ⟨17, true, (286687/1000000)⟩, ⟨368, true, (101751/1000000)⟩, ⟨467, true, (144699/1000000)⟩, ⟨567, true, (21373/200000)⟩, ⟨678, true, (163831/1000000)⟩, ⟨468, true, (244793/1000000)⟩, ⟨167, true, (48507/250000)⟩, ⟨156, true, (394401/1000000)⟩, ⟨13, true, (229087/500000)⟩, ⟨158, true, (183141/250000)⟩, ⟨146, false, (326831/1000000)⟩, ⟨134, true, (656513/1000000)⟩, ⟨68, true, (263867/1000000)⟩, ⟨379, true, (7183/62500)⟩, ⟨146, true, (32793/125000)⟩, ⟨356, true, (114687/500000)⟩, ⟨346, true, (118773/500000)⟩, ⟨69, true, (45099/125000)⟩, ⟨67, true, (97829/500000)⟩, ⟨56, true, (120011/500000)⟩, ⟨136, true, (156623/1000000)⟩, ⟨689, true, (175071/1000000)⟩, ⟨45, true, (287207/1000000)⟩, ⟨389, true, (175477/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (52360443409/63001000000)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨238, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 23, 24, 26, 27, 28, 31, 34, 41, 42, 49, 51, 52, 53, 54, 56, 57, 58, 59, 62, 64, 65, 67, 68, 69, 71, 72, 74, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(1,8,7), 6, 4,5, false⟩, [8, 19, 49, 21, 56, 55, 54], ⟨456, true, (15253/100000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 5,1, true⟩, [9, 20, 50, 22, 15, 41], ⟨156, false, (441019/1000000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 5,7, true⟩, [10, 21, 51, 23, 53, 4], ⟨567, false, (59931/500000)⟩⟩, ⟨.barycentric ⟨(1,8,7), 6, 5,8, true⟩, [11, 22, 52, 24, 27, 12], ⟨568, true, (17151/62500)⟩⟩, ⟨.polynomial 120, [5, 66, 35], ⟨34, true, (315763/500000)⟩⟩, ⟨.polynomial 121, [6, 39, 35], ⟨35, true, (96297/125000)⟩⟩, ⟨.polynomial 77, [7, 38, 63], ⟨39, true, (188693/250000)⟩⟩, ⟨.polynomial 77, [52, 8, 64], ⟨69, false, (3497/8000)⟩⟩]
def state70 : List Endpoint := [⟨69, false, (3497/8000)⟩, ⟨39, true, (188693/250000)⟩, ⟨35, true, (96297/125000)⟩, ⟨34, true, (315763/500000)⟩, ⟨568, true, (17151/62500)⟩, ⟨567, false, (59931/500000)⟩, ⟨156, false, (441019/1000000)⟩, ⟨456, true, (15253/100000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 122, [70, 35, 28], ⟨48, true, (30083/50000)⟩⟩, ⟨.polynomial 78, [70, 24, 60], ⟨15, true, (472687/1000000)⟩⟩, ⟨.polynomial 142, [43, 37, 29], ⟨78, true, (155839/250000)⟩⟩, ⟨.polynomial 0, [22, 39, 63], ⟨349, true, (474601/1000000)⟩⟩, ⟨.polynomial 157, [42, 47, 34], ⟨135, true, (390199/500000)⟩⟩, ⟨.polynomial 86, [48, 26, 34], ⟨137, true, (93213/200000)⟩⟩, ⟨.polynomial 88, [43, 34, 63], ⟨148, true, (600137/1000000)⟩⟩, ⟨.polynomial 143, [68, 67, 27], ⟨149, true, (153483/500000)⟩⟩]
def state71 : List Endpoint := [⟨149, true, (153483/500000)⟩, ⟨148, true, (600137/1000000)⟩, ⟨137, true, (93213/200000)⟩, ⟨135, true, (390199/500000)⟩, ⟨349, true, (474601/1000000)⟩, ⟨78, true, (155839/250000)⟩, ⟨15, true, (472687/1000000)⟩, ⟨48, true, (30083/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 89, [33, 68, 64], ⟨469, true, (330699/1000000)⟩⟩, ⟨.polynomial 90, [27, 69, 64], ⟨489, true, (419873/1000000)⟩⟩, ⟨.polynomial 170, [16, 69, 36], ⟨167, false, (120577/500000)⟩⟩, ⟨.polynomial 1, [41, 15, 68], ⟨158, true, (761817/1000000)⟩⟩, ⟨.polynomial 91, [38, 70, 68], ⟨569, true, (58573/200000)⟩⟩, ⟨.polynomial 92, [42, 70, 40], ⟨178, true, (450859/1000000)⟩⟩, ⟨.polynomial 93, [71, 26, 58], ⟨189, true, (52747/100000)⟩⟩, ⟨.polynomial 158, [18, 13, 46, 60, 69], ⟨14, true, (49071/100000)⟩⟩]
def state72 : List Endpoint := [⟨14, true, (49071/100000)⟩, ⟨189, true, (52747/100000)⟩, ⟨178, true, (450859/1000000)⟩, ⟨569, true, (58573/200000)⟩, ⟨158, true, (761817/1000000)⟩, ⟨167, false, (120577/500000)⟩, ⟨489, true, (419873/1000000)⟩, ⟨469, true, (330699/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 145, [87, 62, 17, 84, 66], ⟨38, true, (114893/1000000)⟩⟩, ⟨.polynomial 171, [70, 64, 48, 13, 20], ⟨139, false, (604531/1000000)⟩⟩, ⟨.polynomial 172, [71, 32, 21, 83, 14], ⟨36, false, (365337/1000000)⟩⟩, ⟨.polynomial 172, [72, 33, 22, 84, 28], ⟨349, false, (288041/500000)⟩⟩, ⟨.polynomial 173, [51, 44, 3, 63, 1], ⟨138, true, (88431/500000)⟩⟩, ⟨.polynomial 94, [88, 0, 87, 16, 68], ⟨358, true, (130957/1000000)⟩⟩, ⟨.polynomial 95, [88, 87, 18, 46, 36], ⟨389, true, (203873/1000000)⟩⟩, ⟨.polynomial 160, [26, 87, 7, 90, 70], ⟨45, true, (164217/500000)⟩⟩]
def state73 : List Endpoint := [⟨45, true, (164217/500000)⟩, ⟨389, true, (203873/1000000)⟩, ⟨358, true, (130957/1000000)⟩, ⟨138, true, (88431/500000)⟩, ⟨349, false, (288041/500000)⟩, ⟨36, false, (365337/1000000)⟩, ⟨139, false, (604531/1000000)⟩, ⟨38, true, (114893/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨45, true, (164217/500000)⟩, ⟨389, true, (203873/1000000)⟩, ⟨358, true, (130957/1000000)⟩, ⟨138, true, (88431/500000)⟩, ⟨349, false, (288041/500000)⟩, ⟨139, false, (604531/1000000)⟩, ⟨38, true, (114893/1000000)⟩, ⟨14, true, (49071/100000)⟩, ⟨189, true, (52747/100000)⟩, ⟨178, true, (450859/1000000)⟩, ⟨569, true, (58573/200000)⟩, ⟨158, true, (761817/1000000)⟩, ⟨167, false, (120577/500000)⟩, ⟨489, true, (419873/1000000)⟩, ⟨469, true, (330699/1000000)⟩, ⟨149, true, (153483/500000)⟩, ⟨148, true, (600137/1000000)⟩, ⟨137, true, (93213/200000)⟩, ⟨135, true, (390199/500000)⟩, ⟨349, true, (474601/1000000)⟩, ⟨78, true, (155839/250000)⟩, ⟨48, true, (30083/50000)⟩, ⟨69, false, (3497/8000)⟩, ⟨39, true, (188693/250000)⟩, ⟨35, true, (96297/125000)⟩, ⟨34, true, (315763/500000)⟩, ⟨567, false, (59931/500000)⟩, ⟨456, true, (15253/100000)⟩, ⟨56, false, (136591/500000)⟩, ⟨36, true, (15049/50000)⟩, ⟨347, false, (378089/1000000)⟩, ⟨568, false, (68059/200000)⟩, ⟨346, false, (69823/250000)⟩, ⟨678, false, (179293/1000000)⟩, ⟨367, true, (57707/500000)⟩, ⟨368, true, (101751/1000000)⟩, ⟨567, true, (21373/200000)⟩, ⟨678, true, (163831/1000000)⟩, ⟨468, true, (244793/1000000)⟩, ⟨156, true, (394401/1000000)⟩, ⟨13, true, (229087/500000)⟩, ⟨146, false, (326831/1000000)⟩, ⟨134, true, (656513/1000000)⟩, ⟨68, true, (263867/1000000)⟩, ⟨56, true, (120011/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨158, false, (52145641123/63001000000)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 29, 31, 32, 33, 35, 37, 38, 39, 45, 48, 50, 51, 52, 54, 55, 57, 58, 59, 66, 71, 72, 73, 75, 76, 79, 81, 83, 84, 86, 88, 89, 90, 93, 94] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 174, [25, 15, 7, 19, 45], ⟨49, true, (147971/250000)⟩⟩, ⟨.polynomial 175, [45, 53, 59, 40, 27], ⟨15, true, (492243/1000000)⟩⟩, ⟨.polynomial 176, [42, 57, 0, 44, 49], ⟨14, true, (514543/1000000)⟩⟩, ⟨.polynomial 177, [43, 19, 0, 6, 48], ⟨18, true, (507587/1000000)⟩⟩, ⟨.polynomial 178, [2, 55, 0, 43, 50], ⟨16, true, (37147/125000)⟩⟩, ⟨.polynomial 19, [23, 56, 8, 44, 51], ⟨136, true, (171961/1000000)⟩⟩, ⟨.polynomial 179, [35, 20, 65, 62, 38], ⟨69, true, (193673/500000)⟩⟩, ⟨.polynomial 179, [29, 39, 66, 63, 21], ⟨36, false, (343021/1000000)⟩⟩]
def state74 : List Endpoint := [⟨36, false, (343021/1000000)⟩, ⟨69, true, (193673/500000)⟩, ⟨136, true, (171961/1000000)⟩, ⟨16, true, (37147/125000)⟩, ⟨18, true, (507587/1000000)⟩, ⟨14, true, (514543/1000000)⟩, ⟨15, true, (492243/1000000)⟩, ⟨49, true, (147971/250000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 180, [67, 47, 3, 35, 49], ⟨56, true, (250917/1000000)⟩⟩, ⟨.polynomial 180, [68, 48, 4, 36, 37], ⟨146, true, (300193/1000000)⟩⟩, ⟨.polynomial 181, [1, 47, 53, 46, 41], ⟨67, true, (12729/62500)⟩⟩, ⟨.polynomial 182, [6, 48, 0, 62, 23], ⟨68, true, (17527/62500)⟩⟩, ⟨.polynomial 128, [47, 26, 68, 50, 44], ⟨689, true, (201991/1000000)⟩⟩, ⟨.polynomial 101, [7, 49, 47, 52, 25], ⟨356, true, (264959/1000000)⟩⟩, ⟨.polynomial 129, [0, 65, 49, 53, 45], ⟨136, true, (9517/50000)⟩⟩, ⟨.polynomial 130, [54, 2, 25, 66, 46], ⟨169, true, (9817/31250)⟩⟩]
def state75 : List Endpoint := [⟨169, true, (9817/31250)⟩, ⟨136, true, (9517/50000)⟩, ⟨356, true, (264959/1000000)⟩, ⟨689, true, (201991/1000000)⟩, ⟨68, true, (17527/62500)⟩, ⟨67, true, (12729/62500)⟩, ⟨146, true, (300193/1000000)⟩, ⟨56, true, (250917/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 183, [68, 53, 52, 25, 28], ⟨578, true, (131487/500000)⟩⟩, ⟨.polynomial 184, [23, 25, 13, 18, 65], ⟨138, true, (187207/1000000)⟩⟩, ⟨.polynomial 185, [39, 5, 6, 31, 66], ⟨468, true, (272991/1000000)⟩⟩, ⟨.polynomial 186, [7, 69, 39, 6, 52], ⟨89, true, (211933/250000)⟩⟩, ⟨.polynomial 186, [8, 70, 40, 7, 68], ⟨678, true, (173409/1000000)⟩⟩, ⟨.polynomial 186, [69, 54, 9, 71, 41], ⟨689, false, (26283/125000)⟩⟩, ⟨.polynomial 187, [24, 1, 57, 5, 53], ⟨378, true, (29073/200000)⟩⟩, ⟨.polynomial 188, [58, 73, 0, 10, 56], ⟨389, true, (108273/500000)⟩⟩]
def state76 : List Endpoint := [⟨389, true, (108273/500000)⟩, ⟨378, true, (29073/200000)⟩, ⟨689, false, (26283/125000)⟩, ⟨678, true, (173409/1000000)⟩, ⟨89, true, (211933/250000)⟩, ⟨468, true, (272991/1000000)⟩, ⟨138, true, (187207/1000000)⟩, ⟨578, true, (131487/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨389, true, (108273/500000)⟩, ⟨689, false, (26283/125000)⟩, ⟨678, true, (173409/1000000)⟩, ⟨89, true, (211933/250000)⟩, ⟨468, true, (272991/1000000)⟩, ⟨138, true, (187207/1000000)⟩, ⟨578, true, (131487/500000)⟩, ⟨169, true, (9817/31250)⟩, ⟨136, true, (9517/50000)⟩, ⟨689, true, (201991/1000000)⟩, ⟨146, true, (300193/1000000)⟩, ⟨56, true, (250917/1000000)⟩, ⟨36, false, (343021/1000000)⟩, ⟨69, true, (193673/500000)⟩, ⟨15, true, (492243/1000000)⟩, ⟨49, true, (147971/250000)⟩, ⟨45, true, (164217/500000)⟩, ⟨349, false, (288041/500000)⟩, ⟨139, false, (604531/1000000)⟩, ⟨38, true, (114893/1000000)⟩, ⟨158, true, (761817/1000000)⟩, ⟨167, false, (120577/500000)⟩, ⟨469, true, (330699/1000000)⟩, ⟨149, true, (153483/500000)⟩, ⟨137, true, (93213/200000)⟩, ⟨39, true, (188693/250000)⟩, ⟨35, true, (96297/125000)⟩, ⟨34, true, (315763/500000)⟩, ⟨347, false, (378089/1000000)⟩, ⟨568, false, (68059/200000)⟩, ⟨678, false, (179293/1000000)⟩, ⟨367, true, (57707/500000)⟩, ⟨368, true, (101751/1000000)⟩, ⟨13, true, (229087/500000)⟩, ⟨134, false, (721/1000)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 22, 23, 24, 28, 29, 30, 35, 36, 38, 39, 41, 47, 48, 49, 54, 55, 57, 58, 59, 64, 69, 72, 73, 74, 75, 77, 78, 80, 81, 82] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 189, [40, 2, 4, 6, 29], ⟨478, true, (258353/1000000)⟩⟩, ⟨.polynomial 190, [5, 38, 0, 10, 31], ⟨489, true, (432661/1000000)⟩⟩, ⟨.polynomial 191, [22, 4, 8, 40, 31], ⟨178, true, (230039/500000)⟩⟩, ⟨.polynomial 192, [41, 40, 0, 12, 33], ⟨189, true, (283281/500000)⟩⟩, ⟨.polynomial 193, [39, 21, 19, 4, 29], ⟨489, false, (249587/500000)⟩⟩, ⟨.polynomial 194, [20, 42, 8, 44, 0], ⟨79, true, (268211/1000000)⟩⟩, ⟨.polynomial 195, [19, 43, 0, 15, 41], ⟨679, true, (102909/1000000)⟩⟩, ⟨.polynomial 196, [48, 5, 7, 29, 8], ⟨349, true, (106389/200000)⟩⟩]
def state77 : List Endpoint := [⟨349, true, (106389/200000)⟩, ⟨679, true, (102909/1000000)⟩, ⟨79, true, (268211/1000000)⟩, ⟨489, false, (249587/500000)⟩, ⟨189, true, (283281/500000)⟩, ⟨178, true, (230039/500000)⟩, ⟨489, true, (432661/1000000)⟩, ⟨478, true, (258353/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 196, [25, 9, 49, 6, 8], ⟨469, false, (74711/200000)⟩⟩, ⟨.polynomial 197, [50, 5, 9, 16, 10], ⟨139, true, (14353/25000)⟩⟩, ⟨.polynomial 197, [28, 11, 51, 6, 10], ⟨169, false, (343673/1000000)⟩⟩, ⟨.polynomial 198, [52, 48, 11, 4, 12], ⟨379, true, (147117/1000000)⟩⟩, ⟨.polynomial 199, [35, 5, 51, 19, 3], ⟨179, true, (162773/1000000)⟩⟩, ⟨.polynomial 200, [23, 32, 51, 40, 17, 46, 25], ⟨148, true, (318201/500000)⟩⟩, ⟨.polynomial 201, [48, 50, 19, 30, 56, 28, 0], ⟨35, false, (824461/1000000)⟩⟩, ⟨.polynomial 202, [54, 41, 3, 31, 7, 58, 43], ⟨59, true, (112033/250000)⟩⟩]
def state78 : List Endpoint := [⟨59, true, (112033/250000)⟩, ⟨35, false, (824461/1000000)⟩, ⟨148, true, (318201/500000)⟩, ⟨179, true, (162773/1000000)⟩, ⟨379, true, (147117/1000000)⟩, ⟨169, false, (343673/1000000)⟩, ⟨139, true, (14353/25000)⟩, ⟨469, false, (74711/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨59, true, (112033/250000)⟩, ⟨35, false, (824461/1000000)⟩, ⟨179, true, (162773/1000000)⟩, ⟨379, true, (147117/1000000)⟩, ⟨169, false, (343673/1000000)⟩, ⟨139, true, (14353/25000)⟩, ⟨138, true, (187207/1000000)⟩, ⟨136, true, (9517/50000)⟩, ⟨56, true, (250917/1000000)⟩, ⟨15, true, (492243/1000000)⟩, ⟨167, false, (120577/500000)⟩, ⟨137, true, (93213/200000)⟩, ⟨367, true, (57707/500000)⟩, ⟨368, true, (101751/1000000)⟩, ⟨58, false, (220/251)⟩, ⟨168, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 3, 4, 5, 6, 21, 24, 27, 30, 37, 40, 47, 48, 52, 54, 57, 59] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 203, [7, 17, 12, 9, 11, 8, 10], ⟨35, true, (2481/3125)⟩⟩, ⟨.polynomial 203, [11, 2, 8, 18, 13, 10, 9], ⟨137, false, (247709/500000)⟩⟩, ⟨.polynomial 162, [17, 1, 15, 11, 8, 10, 16], ⟨136, true, (97487/500000)⟩⟩, ⟨.polynomial 204, [7, 4, 19, 12, 8, 11, 0], ⟨59, false, (239801/500000)⟩⟩, ⟨.polynomial 204, [1, 4, 20, 13, 9, 12, 8], ⟨35, true, (806607/1000000)⟩⟩, ⟨.polynomial 205, [7, 0, 8, 14, 10, 22, 1], ⟨137, true, (268039/500000)⟩⟩]
def state79 : List Endpoint := [⟨137, true, (268039/500000)⟩, ⟨35, true, (806607/1000000)⟩, ⟨59, false, (239801/500000)⟩, ⟨136, true, (97487/500000)⟩, ⟨137, false, (247709/500000)⟩, ⟨35, true, (2481/3125)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpmmpmmm.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR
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
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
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
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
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
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  exact false_of_endpoints (index := areaIndex (3,1,7))
    (l := 0) (u := 4) (low := (268039/500000)) (high := (247709/500000))
    hstate79 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds false (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9)))
    (hHPR : OrientHolds false (Bracket.eval W (1,6,8))) : False := by
  have hbox := BoundsRpmmpmmpmmm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAPR hBEP hBFP hCPS hEQS hHPR

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmpmmpmmmm
