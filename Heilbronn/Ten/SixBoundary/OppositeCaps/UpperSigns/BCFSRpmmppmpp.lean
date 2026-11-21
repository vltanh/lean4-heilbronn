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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSBoundsRpmmpp

/-! The scalar contradiction of the BC/FS route Rpmmppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmpp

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

def facts : List SFact := [Bracket.fact (9,8,6) false, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,9) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,3,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (2,7,5) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,4) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,6,9) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,6,9) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,6,9) true hCPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((9534639477667/251000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-25480120757/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((46301164351/2750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-11016929/630010000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((4185221435021/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((389575201267/50200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-36147917717481/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10045433281403/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((10221571/125500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,3,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,4) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
  let tb20 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,9) false) :: tb17
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 5, .hull 6, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (9,8,6) false) := by
    apply Bracket.fact_intro (9,8,6) false
    change sarea (W 9) (W 8) (W 6) < 0
    by_contra! hn
    have hc := p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide)
    have hp : 0 < Bracket.eval W (9,8,6) := lt_of_le_of_ne hn hc.symm
    exact p.not_two_in_cap (p.interior 2).2.1 (p.interior 3).2.2.2 3
      ⟨Bracket.read_sound (b := (8,4,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,9,6)) (sg := true) ht20 (by decide), hp⟩ ⟨Bracket.read_sound (b := (8,4,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (5,9,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (9,8,7)) (sg := true) ht20 (by decide)⟩
  let tb21 := (Bracket.fact (9,8,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨379, false, (1591026237158693/3150050000000000)⟩, ⟨137, false, (2574940734943729/3937562500000000)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (10488655987/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨25, false, (34511302622267/50200000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (38354529695491/251000000000000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20437254596029/62750000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (2609133951091/15687500000000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (8822286327/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((8822286327/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (261514767/552200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((261514767/552200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,7,9) true (1591026237158693/3150050000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 7 9 true
              [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((1591026237158693/3150050000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,7) false (2574940734943729/3937562500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 1 7 false
              [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5])] ((2574940734943729/3937562500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (52059629949/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((52059629949/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (10488655987/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((10488655987/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (13038303009/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((13038303009/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (34511302622267/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((34511302622267/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (38354529695491/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-38354529695491/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (27200919/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27200919/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (20437254596029/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-20437254596029/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (252816474597/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-252816474597/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (2609133951091/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-2609133951091/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (529671/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-529671/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (10941370051/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-10941370051/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,4,5,1,9⟩
def clause : Clause := [[(-1,[345, 139]), (-1,[134, 359]), (1,[349, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,5,8,9⟩
def clause : Clause := [[(-1,[345, 389]), (-1,[348, 359]), (1,[349, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,4,6,7,9⟩
def clause : Clause := [[(1,[346, 379]), (-1,[347, 369]), (-1,[349, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,5,1,6,7⟩
def clause : Clause := [[(-1,[135, 367]), (1,[356, 137]), (-1,[357, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,6,7,9⟩
def clause : Clause := [[(1,[356, 379]), (-1,[357, 369]), (-1,[359, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,7,9⟩
def clause : Clause := [[(-1,[35, 579]), (-1,[57, 359]), (1,[59, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,3,5⟩
def clause : Clause := [[(-1,[12, 135]), (1,[13, 125]), (-1,[15, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 2 3 5 7 9
def clause : Clause := [[(-1,[357, 29]), (-1,[579, 23]), (-1,[379, 25]), (1,[359, 27])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 6
def clause : Clause := [[(-1,[235, 46]), (-1,[356, 24]), (-1,[256, 34]), (1,[236, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (-1,[156, 24]), (1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 3 5 9
def clause : Clause := [[(-1,[35, 129]), (-1,[359, 12]), (-1,[59, 123]), (1,[39, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 1 4 5 7 9
def clause : Clause := [[(-1,[457, 129]), (-1,[579, 124]), (-1,[479, 125]), (1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 4 1 6 9
def clause : Clause := [[(-1,[146, 359]), (-1,[169, 345]), (1,[469, 135]), (-1,[149, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 9 0 5 1 7
def clause : Clause := [[(-1,[15, 379]), (-1,[157, 39]), (1,[17, 359]), (-1,[57, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 9 5 1 6 7
def clause : Clause := [[(-1,[156, 479]), (1,[167, 459]), (-1,[567, 149]), (-1,[157, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 6 7 3 4 5 9
def clause : Clause := [[(-1,[345, 679]), (-1,[459, 367]), (1,[359, 467]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 8 3 4 5 9
def clause : Clause := [[(-1,[345, 689]), (-1,[459, 368]), (-1,[359, 468]), (1,[349, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,5,6,9)
def clause : Clause := [[(-1,[356]), (-1,[369]), (1,[359]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (-1,[367]), (1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.supportPent (5,6,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (9,0,2,6,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,4,8,6,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def terms : SignedPoly := earSupportTerms (9,3,8,4,5) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,4,5) 6
def clause : Clause := [[(1,[245]), (-1,[246]), (-1,[456]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,9) 6
def clause : Clause := [[(1,[359]), (-1,[356]), (-1,[569]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,7) 6
def clause : Clause := [[(1,[137]), (-1,[136]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,7,9) 6
def clause : Clause := [[(1,[379]), (-1,[367]), (-1,[679]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨3,0,5,1,9⟩
def clause : Clause := [[(-1,[35, 139]), (-1,[13, 359]), (1,[39, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,0,5,6,9⟩
def clause : Clause := [[(-1,[35, 369]), (1,[36, 359]), (-1,[39, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,2,6,9⟩
def clause : Clause := [[(-1,[25, 569]), (1,[56, 259]), (-1,[59, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,3,1,7,9⟩
def clause : Clause := [[(1,[135, 579]), (-1,[357, 159]), (-1,[359, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨9,3,4,1,7⟩
def clause : Clause := [[(-1,[349, 179]), (-1,[139, 479]), (1,[379, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (-1,[569, 24]), (1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 4 5 6 8 9
def clause : Clause := [[(1,[568, 49]), (-1,[689, 45]), (-1,[589, 46]), (-1,[569, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 1 3 5 7 9
def clause : Clause := [[(-1,[357, 19]), (-1,[579, 13]), (-1,[379, 15]), (1,[359, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(1,[345, 68]), (-1,[458, 36]), (-1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (1,[124, 56]), (-1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(1,[345, 178]), (-1,[458, 137]), (-1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 9 3 4 5 8
def clause : Clause := [[(1,[345, 789]), (-1,[458, 379]), (-1,[358, 479]), (-1,[348, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (3,4,5,9)
def clause : Clause := [[(1,[345]), (1,[359]), (-1,[349]), (-1,[459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (5,6,7,9)
def clause : Clause := [[(-1,[567]), (-1,[579]), (1,[569]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨3,0,1,8,9⟩
def clause : Clause := [[(-1,[13, 389]), (-1,[38, 139]), (1,[39, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨5,0,1,7,8⟩
def clause : Clause := [[(1,[15, 578]), (-1,[57, 158]), (-1,[58, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(-1,[19, 789]), (1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (-1,[468, 13]), (1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 5 6 0 2 3 1
def clause : Clause := [[(-1,[23, 156]), (1,[123, 56]), (-1,[13, 256]), (-1,[12, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(1,[36, 379]), (-1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨9,0,4,1,7⟩
def clause : Clause := [[(-1,[49, 179]), (-1,[19, 479]), (1,[79, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 0 5 4 1 7 9
def clause : Clause := [[(1,[147, 59]), (-1,[179, 45]), (-1,[479, 15]), (-1,[149, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,3,5,9)
def clause : Clause := [[(1,[35]), (1,[59]), (-1,[39]), (-1,[359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,0,2,6,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,6,9) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C42.terms (by
      have h := p.upper_area.1
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have h := p.upper_area.2
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 9 3 8 4 5 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,3,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 45, 30], ⟨357, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [85, 72, 82, 77, 26], ⟨13, true, (54697/500000)⟩⟩, ⟨.polynomial 2, [86, 55, 0, 69, 26], ⟨123, true, (54229/500000)⟩⟩, ⟨.polynomial 3, [60, 52, 59, 54, 8], ⟨349, true, (35633/100000)⟩⟩, ⟨.polynomial 4, [61, 48, 58, 55, 10], ⟨358, true, (119807/1000000)⟩⟩, ⟨.polynomial 5, [60, 51, 1, 53, 7], ⟨346, true, (93747/1000000)⟩⟩, ⟨.polynomial 6, [59, 54, 58, 56, 9], ⟨356, true, (55961/500000)⟩⟩, ⟨.polynomial 7, [60, 53, 0, 56, 11], ⟨136, true, (99537/1000000)⟩⟩]
def state0 : List Endpoint := [⟨136, true, (99537/1000000)⟩, ⟨356, true, (55961/500000)⟩, ⟨346, true, (93747/1000000)⟩, ⟨358, true, (119807/1000000)⟩, ⟨349, true, (35633/100000)⟩, ⟨123, true, (54229/500000)⟩, ⟨13, true, (54697/500000)⟩, ⟨357, false, (380989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 54, 59, 56, 10], ⟨356, true, (144909/1000000)⟩⟩, ⟨.polynomial 9, [85, 44, 79, 62, 8], ⟨15, true, (298699/1000000)⟩⟩, ⟨.polynomial 9, [86, 45, 80, 63, 29], ⟨357, true, (172429/1000000)⟩⟩, ⟨.polynomial 10, [87, 41, 81, 62, 10], ⟨59, true, (298699/1000000)⟩⟩, ⟨.polynomial 11, [7, 53, 63, 54, 12], ⟨345, true, (1749/12500)⟩⟩, ⟨.polynomial 12, [94, 66, 3, 10, 22], ⟨13, true, (116453/1000000)⟩⟩, ⟨.polynomial 13, [88, 48, 83, 65, 31], ⟨139, true, (30307/250000)⟩⟩, ⟨.polynomial 14, [4, 93, 45, 99, 60, 97, 19], ⟨27, true, (97131/1000000)⟩⟩]
def state1 : List Endpoint := [⟨27, true, (97131/1000000)⟩, ⟨139, true, (30307/250000)⟩, ⟨13, true, (116453/1000000)⟩, ⟨345, true, (1749/12500)⟩, ⟨59, true, (298699/1000000)⟩, ⟨357, true, (172429/1000000)⟩, ⟨15, true, (298699/1000000)⟩, ⟨356, true, (144909/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [83, 88, 7, 99, 77, 93, 37], ⟨236, true, (4379/40000)⟩⟩, ⟨.polynomial 16, [79, 89, 53, 100, 78, 90, 38], ⟨126, true, (36617/250000)⟩⟩, ⟨.polynomial 17, [94, 77, 69, 99, 6, 15, 27], ⟨39, true, (175629/1000000)⟩⟩, ⟨.polynomial 18, [62, 78, 49, 84, 56, 81, 20], ⟨127, true, (86243/500000)⟩⟩, ⟨.polynomial 19, [60, 71, 49, 7, 59, 11, 25], ⟨469, true, (51929/500000)⟩⟩, ⟨.polynomial 20, [49, 8, 58, 74, 60, 10, 25], ⟨147, true, (31073/250000)⟩⟩, ⟨.polynomial 21, [12, 67, 57, 3, 92, 7, 26], ⟨17, true, (147339/1000000)⟩⟩, ⟨.polynomial 22, [59, 60, 56, 62, 58, 2, 24], ⟨167, true, (18689/200000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (18689/200000)⟩, ⟨17, true, (147339/1000000)⟩, ⟨147, true, (31073/250000)⟩, ⟨469, true, (51929/500000)⟩, ⟨127, true, (86243/500000)⟩, ⟨39, true, (175629/1000000)⟩, ⟨126, true, (36617/250000)⟩, ⟨236, true, (4379/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [11, 51, 65, 72, 20, 57, 28], ⟨467, true, (95749/1000000)⟩⟩, ⟨.polynomial 24, [12, 51, 66, 72, 76, 63, 31], ⟨568, true, (62627/500000)⟩⟩, ⟨.polynomial 25, [102, 54, 16, 71, 12, 56, 31], ⟨79, true, (40909/250000)⟩⟩, ⟨.polynomial 26, [99, 95, 2], ⟨47, true, (281749/1000000)⟩⟩, ⟨.polynomial 27, [98, 5, 63], ⟨15, true, (333339/1000000)⟩⟩, ⟨.polynomial 28, [99, 2, 59], ⟨59, true, (87409/250000)⟩⟩, ⟨.polynomial 29, [13, 91, 21], ⟨235, true, (43423/125000)⟩⟩, ⟨.polynomial 30, [91, 11, 66], ⟨125, true, (179243/500000)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (179243/500000)⟩, ⟨235, true, (43423/125000)⟩, ⟨59, true, (87409/250000)⟩, ⟨15, true, (333339/1000000)⟩, ⟨47, true, (281749/1000000)⟩, ⟨79, true, (40909/250000)⟩, ⟨568, true, (62627/500000)⟩, ⟨467, true, (95749/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨125, true, (179243/500000)⟩, ⟨235, true, (43423/125000)⟩, ⟨59, true, (87409/250000)⟩, ⟨15, true, (333339/1000000)⟩, ⟨47, true, (281749/1000000)⟩, ⟨79, true, (40909/250000)⟩, ⟨568, true, (62627/500000)⟩, ⟨167, true, (18689/200000)⟩, ⟨17, true, (147339/1000000)⟩, ⟨147, true, (31073/250000)⟩, ⟨126, true, (36617/250000)⟩, ⟨27, true, (97131/1000000)⟩, ⟨139, true, (30307/250000)⟩, ⟨345, true, (1749/12500)⟩, ⟨357, true, (172429/1000000)⟩, ⟨356, true, (144909/1000000)⟩, ⟨136, true, (99537/1000000)⟩, ⟨346, true, (93747/1000000)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (252816474597/550000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 14, 16, 17, 19, 21, 23, 24, 26, 32, 33, 36, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 63, 64, 65, 66, 67, 69, 72, 73, 74, 75, 76, 77, 78, 80, 83, 85, 86, 88, 90, 91, 92, 93, 95, 96, 97, 98, 101, 102, 104, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [62, 59, 6], ⟨258, true, (155627/500000)⟩⟩, ⟨.polynomial 32, [16, 21, 54], ⟨569, false, (12877/25000)⟩⟩, ⟨.polynomial 33, [18, 56, 9], ⟨137, true, (142991/500000)⟩⟩, ⟨.polynomial 34, [53, 12, 48], ⟨145, true, (77573/250000)⟩⟩, ⟨.polynomial 35, [49, 47, 11], ⟨156, true, (55889/200000)⟩⟩, ⟨.polynomial 36, [0, 38], ⟨56, true, (2479/25000)⟩⟩, ⟨.polynomial 37, [8, 4], ⟨69, true, (86797/500000)⟩⟩, ⟨.polynomial 38, [8, 32], ⟨234, true, (56539/500000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (56539/500000)⟩, ⟨69, true, (86797/500000)⟩, ⟨56, true, (2479/25000)⟩, ⟨156, true, (55889/200000)⟩, ⟨145, true, (77573/250000)⟩, ⟨137, true, (142991/500000)⟩, ⟨569, false, (12877/25000)⟩, ⟨258, true, (155627/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [50, 27], ⟨469, true, (149839/1000000)⟩⟩, ⟨.polynomial 40, [57, 7], ⟨456, true, (138523/1000000)⟩⟩, ⟨.polynomial 41, [13], ⟨13, true, (333339/1000000)⟩⟩, ⟨.polynomial 42, [7], ⟨134, false, (172427/250000)⟩⟩, ⟨.polynomial 43, [25], ⟨135, false, (10751/12500)⟩⟩, ⟨.polynomial 43, [69], ⟨345, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [49, 4, 8, 83, 93, 6, 15], ⟨236, true, (130171/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,8, false⟩, [50, 5, 9, 84, 89, 78, 14], ⟨268, true, (7651/62500)⟩⟩]
def state5 : List Endpoint := [⟨268, true, (7651/62500)⟩, ⟨236, true, (130171/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (10751/12500)⟩, ⟨134, false, (172427/250000)⟩, ⟨13, true, (333339/1000000)⟩, ⟨456, true, (138523/1000000)⟩, ⟨469, true, (149839/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [50, 7, 9, 85, 86, 73, 67], ⟨368, true, (113609/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,3, true⟩, [50, 62, 25, 85, 55, 54], ⟨37, false, (722479/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,9, false⟩, [51, 63, 26, 86, 49, 85], ⟨79, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 2,6, false⟩, [52, 64, 27, 87, 94, 81, 29], ⟨267, true, (50267/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,4, false⟩, [53, 65, 28, 88, 92, 33, 78], ⟨347, true, (25179/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 1,9, true⟩, [48, 75, 1, 6, 81, 33, 61], ⟨169, true, (97299/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 0,7, true⟩, [47, 12, 84, 86, 33, 26, 90], ⟨67, true, (119269/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [11, 70, 39, 40, 75, 69, 63], ⟨679, true, (369/3125)⟩⟩]
def state6 : List Endpoint := [⟨679, true, (369/3125)⟩, ⟨67, true, (119269/1000000)⟩, ⟨169, true, (97299/1000000)⟩, ⟨347, true, (25179/125000)⟩, ⟨267, true, (50267/500000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨368, true, (113609/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [11, 69, 21, 38, 79, 68], ⟨579, true, (46843/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [45, 67, 78, 40, 14, 28, 92], ⟨16, true, (42347/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [46, 68, 79, 41, 82, 38], ⟨136, true, (27261/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [47, 2, 79, 41, 106, 104, 100], ⟨27, true, (12289/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [48, 3, 80, 42, 17, 31, 95], ⟨17, true, (105977/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 3,9, false⟩, [49, 4, 81, 43, 49], ⟨379, false, (243437/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [0, 6, 83, 84, 44, 85], ⟨356, true, (331/2000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,5, false⟩, [1, 7, 84, 85, 44, 81, 79], ⟨456, true, (34977/250000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (34977/250000)⟩, ⟨356, true, (331/2000)⟩, ⟨379, false, (243437/500000)⟩, ⟨17, true, (105977/500000)⟩, ⟨27, true, (12289/100000)⟩, ⟨136, true, (27261/250000)⟩, ⟨16, true, (42347/200000)⟩, ⟨579, true, (46843/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 2,1, true⟩, [51, 7, 78, 82, 97, 32, 92], ⟨127, true, (217669/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [52, 8, 79, 83, 80, 28, 11], ⟨167, true, (130457/1000000)⟩⟩, ⟨.polynomial 44, [89, 53], ⟨349, true, (87863/200000)⟩⟩, ⟨.polynomial 45, [104, 29, 3], ⟨45, true, (83017/250000)⟩⟩, ⟨.polynomial 46, [105, 10, 83], ⟨14, true, (79547/200000)⟩⟩, ⟨.polynomial 47, [106, 30, 28], ⟨49, true, (416433/1000000)⟩⟩, ⟨.polynomial 48, [106, 9, 83], ⟨15, true, (198977/500000)⟩⟩, ⟨.polynomial 49, [107, 44, 14], ⟨59, true, (175161/500000)⟩⟩]
def state8 : List Endpoint := [⟨59, true, (175161/500000)⟩, ⟨15, true, (198977/500000)⟩, ⟨49, true, (416433/1000000)⟩, ⟨14, true, (79547/200000)⟩, ⟨45, true, (83017/250000)⟩, ⟨349, true, (87863/200000)⟩, ⟨167, true, (130457/1000000)⟩, ⟨127, true, (217669/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨59, true, (175161/500000)⟩, ⟨15, true, (198977/500000)⟩, ⟨49, true, (416433/1000000)⟩, ⟨14, true, (79547/200000)⟩, ⟨45, true, (83017/250000)⟩, ⟨349, true, (87863/200000)⟩, ⟨167, true, (130457/1000000)⟩, ⟨127, true, (217669/1000000)⟩, ⟨456, true, (34977/250000)⟩, ⟨356, true, (331/2000)⟩, ⟨379, false, (243437/500000)⟩, ⟨27, true, (12289/100000)⟩, ⟨136, true, (27261/250000)⟩, ⟨579, true, (46843/500000)⟩, ⟨679, true, (369/3125)⟩, ⟨67, true, (119269/1000000)⟩, ⟨169, true, (97299/1000000)⟩, ⟨347, true, (25179/125000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨368, true, (113609/1000000)⟩, ⟨268, true, (7651/62500)⟩, ⟨236, true, (130171/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨135, false, (10751/12500)⟩, ⟨13, true, (333339/1000000)⟩, ⟨234, true, (56539/500000)⟩, ⟨145, true, (77573/250000)⟩, ⟨139, true, (30307/250000)⟩, ⟨345, true, (1749/12500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨349, false, (52059629949/63001000000)⟩, ⟨289, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 32, 36, 52, 53, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 93, 94, 95, 96, 97, 98, 101, 102, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [22, 65, 9], ⟨235, true, (388671/1000000)⟩⟩, ⟨.polynomial 51, [67, 66, 9], ⟨245, true, (81477/250000)⟩⟩, ⟨.polynomial 52, [66, 9, 55], ⟨125, true, (403669/1000000)⟩⟩, ⟨.polynomial 53, [35, 12, 61], ⟨569, false, (494489/1000000)⟩⟩, ⟨.polynomial 54, [16, 63, 10], ⟨137, true, (332501/1000000)⟩⟩, ⟨.polynomial 55, [64, 63, 19], ⟨379, true, (3801/12500)⟩⟩, ⟨.polynomial 56, [26, 64, 54], ⟨389, true, (299609/1000000)⟩⟩, ⟨.polynomial 57, [64, 61, 20], ⟨459, true, (139843/500000)⟩⟩]
def state9 : List Endpoint := [⟨459, true, (139843/500000)⟩, ⟨389, true, (299609/1000000)⟩, ⟨379, true, (3801/12500)⟩, ⟨137, true, (332501/1000000)⟩, ⟨569, false, (494489/1000000)⟩, ⟨125, true, (403669/1000000)⟩, ⟨245, true, (81477/250000)⟩, ⟨235, true, (388671/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 58, [61, 59, 14], ⟨156, true, (316457/1000000)⟩⟩, ⟨.polynomial 59, [60, 22, 23], ⟨569, true, (152383/500000)⟩⟩, ⟨.polynomial 60, [82, 38, 35, 70, 34], ⟨39, true, (85907/250000)⟩⟩, ⟨.polynomial 61, [83, 69, 0, 20, 43], ⟨36, true, (8809/62500)⟩⟩, ⟨.polynomial 4, [41, 5, 74, 72, 45], ⟨358, true, (64419/500000)⟩⟩, ⟨.polynomial 5, [30, 71, 18, 72, 23], ⟨346, true, (122391/1000000)⟩⟩, ⟨.polynomial 7, [75, 72, 23, 42, 46], ⟨136, true, (112359/1000000)⟩⟩, ⟨.polynomial 62, [88, 71, 19, 77, 38], ⟨48, true, (186899/1000000)⟩⟩]
def state10 : List Endpoint := [⟨48, true, (186899/1000000)⟩, ⟨136, true, (112359/1000000)⟩, ⟨346, true, (122391/1000000)⟩, ⟨358, true, (64419/500000)⟩, ⟨36, true, (8809/62500)⟩, ⟨39, true, (85907/250000)⟩, ⟨569, true, (152383/500000)⟩, ⟨156, true, (316457/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [42, 72, 14, 78, 39], ⟨248, true, (133417/1000000)⟩⟩, ⟨.polynomial 64, [80, 73, 79, 44, 40], ⟨148, true, (3532/15625)⟩⟩, ⟨.polynomial 65, [80, 10, 23, 74, 41], ⟨489, true, (218519/1000000)⟩⟩, ⟨.polynomial 66, [96, 9, 19, 84, 54], ⟨56, true, (113559/1000000)⟩⟩, ⟨.polynomial 10, [92, 33, 89, 80, 62], ⟨357, true, (172979/1000000)⟩⟩, ⟨.polynomial 67, [20, 73, 18, 81, 45], ⟨259, true, (367747/1000000)⟩⟩, ⟨.polynomial 11, [9, 14, 82, 78, 52], ⟨345, true, (28729/200000)⟩⟩, ⟨.polynomial 11, [10, 15, 83, 79, 46], ⟨589, true, (8217/25000)⟩⟩]
def state11 : List Endpoint := [⟨589, true, (8217/25000)⟩, ⟨345, true, (28729/200000)⟩, ⟨259, true, (367747/1000000)⟩, ⟨357, true, (172979/1000000)⟩, ⟨56, true, (113559/1000000)⟩, ⟨489, true, (218519/1000000)⟩, ⟨148, true, (3532/15625)⟩, ⟨248, true, (133417/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 68, [3, 76, 84, 77, 48], ⟨579, true, (18749/200000)⟩⟩, ⟨.polynomial 13, [14, 77, 93, 85, 67], ⟨139, true, (146213/1000000)⟩⟩, ⟨.polynomial 69, [31, 75, 0, 80, 36], ⟨149, true, (27961/250000)⟩⟩, ⟨.polynomial 70, [92, 29, 17, 105, 5, 97, 73], ⟨269, true, (8833/50000)⟩⟩, ⟨.polynomial 71, [76, 32, 4, 98, 18, 12, 73], ⟨568, true, (35269/250000)⟩⟩, ⟨.polynomial 72, [8, 97, 4, 54, 23, 30, 61], ⟨17, true, (22357/100000)⟩⟩, ⟨.polynomial 73, [86, 18, 17, 100, 92, 10, 53], ⟨68, true, (23301/200000)⟩⟩, ⟨.polynomial 20, [80, 8, 85, 92, 4, 10, 63], ⟨147, true, (32287/250000)⟩⟩]
def state12 : List Endpoint := [⟨147, true, (32287/250000)⟩, ⟨68, true, (23301/200000)⟩, ⟨17, true, (22357/100000)⟩, ⟨568, true, (35269/250000)⟩, ⟨269, true, (8833/50000)⟩, ⟨149, true, (27961/250000)⟩, ⟨139, true, (146213/1000000)⟩, ⟨579, true, (18749/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 74, [110, 23, 35, 97, 108, 40, 68], ⟨56, true, (7191/62500)⟩⟩, ⟨.polynomial 75, [89, 28, 20, 1, 95, 86, 56], ⟨178, true, (36739/200000)⟩⟩, ⟨.polynomial 76, [106, 50, 35, 92, 59, 24, 58], ⟨69, true, (55267/250000)⟩⟩, ⟨.polynomial 25, [107, 84, 36, 29, 60, 10, 59], ⟨79, true, (234301/1000000)⟩⟩, ⟨.polynomial 77, [92, 30, 23, 90, 98, 11, 59], ⟨789, true, (2501/15625)⟩⟩, ⟨.polynomial 78, [25, 52, 96], ⟨37, true, (353213/1000000)⟩⟩, ⟨.polynomial 79, [108, 5, 46], ⟨45, true, (86991/250000)⟩⟩, ⟨.polynomial 27, [108, 9, 92], ⟨15, true, (40957/100000)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (40957/100000)⟩, ⟨45, true, (86991/250000)⟩, ⟨37, true, (353213/1000000)⟩, ⟨789, true, (2501/15625)⟩, ⟨79, true, (234301/1000000)⟩, ⟨69, true, (55267/250000)⟩, ⟨178, true, (36739/200000)⟩, ⟨56, true, (7191/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨15, true, (40957/100000)⟩, ⟨45, true, (86991/250000)⟩, ⟨37, true, (353213/1000000)⟩, ⟨789, true, (2501/15625)⟩, ⟨79, true, (234301/1000000)⟩, ⟨69, true, (55267/250000)⟩, ⟨178, true, (36739/200000)⟩, ⟨56, true, (7191/62500)⟩, ⟨147, true, (32287/250000)⟩, ⟨68, true, (23301/200000)⟩, ⟨17, true, (22357/100000)⟩, ⟨568, true, (35269/250000)⟩, ⟨269, true, (8833/50000)⟩, ⟨139, true, (146213/1000000)⟩, ⟨579, true, (18749/200000)⟩, ⟨345, true, (28729/200000)⟩, ⟨489, true, (218519/1000000)⟩, ⟨148, true, (3532/15625)⟩, ⟨248, true, (133417/1000000)⟩, ⟨48, true, (186899/1000000)⟩, ⟨136, true, (112359/1000000)⟩, ⟨346, true, (122391/1000000)⟩, ⟨358, true, (64419/500000)⟩, ⟨36, true, (8809/62500)⟩, ⟨39, true, (85907/250000)⟩, ⟨156, true, (316457/1000000)⟩, ⟨459, true, (139843/500000)⟩, ⟨389, true, (299609/1000000)⟩, ⟨379, true, (3801/12500)⟩, ⟨569, false, (494489/1000000)⟩, ⟨245, true, (81477/250000)⟩, ⟨235, true, (388671/1000000)⟩, ⟨349, true, (87863/200000)⟩, ⟨167, true, (130457/1000000)⟩, ⟨356, true, (331/2000)⟩, ⟨27, true, (12289/100000)⟩, ⟨679, true, (369/3125)⟩, ⟨67, true, (119269/1000000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨268, true, (7651/62500)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨289, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 38, 39, 45, 46, 49, 51, 54, 55, 58, 59, 61, 63, 70, 71, 72, 74, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 80, [7, 9, 11], ⟨58, true, (372637/1000000)⟩⟩, ⟨.polynomial 81, [10, 6, 58], ⟨89, true, (430573/1000000)⟩⟩, ⟨.polynomial 82, [42, 14, 59], ⟨289, true, (98019/250000)⟩⟩, ⟨.polynomial 83, [44, 47, 29], ⟨349, false, (779303/1000000)⟩⟩, ⟨.polynomial 33, [24, 72, 37], ⟨137, true, (41977/125000)⟩⟩, ⟨.polynomial 34, [71, 13, 67], ⟨145, true, (78787/250000)⟩⟩, ⟨.polynomial 84, [72, 69, 20], ⟨459, true, (55949/200000)⟩⟩, ⟨.polynomial 85, [69, 66, 13], ⟨158, true, (73939/200000)⟩⟩]
def state14 : List Endpoint := [⟨158, true, (73939/200000)⟩, ⟨459, true, (55949/200000)⟩, ⟨145, true, (78787/250000)⟩, ⟨137, true, (41977/125000)⟩, ⟨349, false, (779303/1000000)⟩, ⟨289, true, (98019/250000)⟩, ⟨89, true, (430573/1000000)⟩, ⟨58, true, (372637/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 86, [68, 22, 44], ⟨569, true, (12193/40000)⟩⟩, ⟨.polynomial 87, [68, 23, 12], ⟨589, true, (346809/1000000)⟩⟩, ⟨.polynomial 38, [41, 56], ⟨234, true, (126517/1000000)⟩⟩, ⟨.polynomial 39, [2, 54], ⟨469, true, (163709/1000000)⟩⟩, ⟨.polynomial 40, [5, 41], ⟨456, true, (36131/250000)⟩⟩, ⟨.polynomial 41, [13], ⟨13, true, (40957/100000)⟩⟩, ⟨.polynomial 42, [8], ⟨134, false, (171213/250000)⟩⟩, ⟨.polynomial 43, [30], ⟨135, false, (171271/200000)⟩⟩]
def state15 : List Endpoint := [⟨135, false, (171271/200000)⟩, ⟨134, false, (171213/250000)⟩, ⟨13, true, (40957/100000)⟩, ⟨456, true, (36131/250000)⟩, ⟨469, true, (163709/1000000)⟩, ⟨234, true, (126517/1000000)⟩, ⟨589, true, (346809/1000000)⟩, ⟨569, true, (12193/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [55, 84, 53, 39, 91, 29, 74], ⟨169, true, (12723/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [72, 4, 24, 94, 102, 6, 48], ⟨236, true, (3461/25000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [72, 6, 23, 95, 100, 36, 15], ⟨268, true, (136783/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [73, 7, 24, 96, 97, 90, 46], ⟨368, true, (28973/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [73, 82, 30, 96, 44, 64, 33], ⟨379, false, (94351/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [74, 83, 31, 97, 22, 15], ⟨457, true, (93439/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [75, 84, 32, 98, 41, 87, 39], ⟨478, true, (124979/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [76, 85, 33, 99, 22, 15], ⟨578, true, (52301/500000)⟩⟩]
def state16 : List Endpoint := [⟨578, true, (52301/500000)⟩, ⟨478, true, (124979/1000000)⟩, ⟨457, true, (93439/1000000)⟩, ⟨379, false, (94351/200000)⟩, ⟨368, true, (28973/250000)⟩, ⟨268, true, (136783/1000000)⟩, ⟨236, true, (3461/25000)⟩, ⟨169, true, (12723/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [75, 38, 28, 100, 104, 39, 56], ⟨347, true, (102543/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [76, 39, 29, 101, 104, 94], ⟨357, true, (173027/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [75, 60, 99, 8, 61, 28, 102], ⟨67, true, (131707/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 4,5, false⟩, [72, 84, 39, 8, 57, 92, 20], ⟨456, true, (29371/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [13, 92, 48, 49, 56, 91, 86], ⟨679, true, (121663/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [13, 91, 24, 3, 98, 90], ⟨579, true, (47079/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 3,1, true⟩, [74, 21, 97, 64, 100, 43], ⟨136, true, (2357/20000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [75, 1, 59, 5, 116, 115, 112], ⟨27, true, (15697/125000)⟩⟩]
def state17 : List Endpoint := [⟨27, true, (15697/125000)⟩, ⟨136, true, (2357/20000)⟩, ⟨579, true, (47079/500000)⟩, ⟨679, true, (121663/1000000)⟩, ⟨456, true, (29371/200000)⟩, ⟨67, true, (131707/1000000)⟩, ⟨357, true, (173027/1000000)⟩, ⟨347, true, (102543/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨27, true, (15697/125000)⟩, ⟨136, true, (2357/20000)⟩, ⟨579, true, (47079/500000)⟩, ⟨679, true, (121663/1000000)⟩, ⟨456, true, (29371/200000)⟩, ⟨67, true, (131707/1000000)⟩, ⟨357, true, (173027/1000000)⟩, ⟨347, true, (102543/500000)⟩, ⟨578, true, (52301/500000)⟩, ⟨478, true, (124979/1000000)⟩, ⟨457, true, (93439/1000000)⟩, ⟨379, false, (94351/200000)⟩, ⟨368, true, (28973/250000)⟩, ⟨236, true, (3461/25000)⟩, ⟨169, true, (12723/125000)⟩, ⟨135, false, (171271/200000)⟩, ⟨134, false, (171213/250000)⟩, ⟨13, true, (40957/100000)⟩, ⟨589, true, (346809/1000000)⟩, ⟨349, false, (779303/1000000)⟩, ⟨89, true, (430573/1000000)⟩, ⟨15, true, (40957/100000)⟩, ⟨789, true, (2501/15625)⟩, ⟨178, true, (36739/200000)⟩, ⟨56, true, (7191/62500)⟩, ⟨147, true, (32287/250000)⟩, ⟨68, true, (23301/200000)⟩, ⟨139, true, (146213/1000000)⟩, ⟨345, true, (28729/200000)⟩, ⟨489, true, (218519/1000000)⟩, ⟨358, true, (64419/500000)⟩, ⟨156, true, (316457/1000000)⟩, ⟨379, true, (3801/12500)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 22, 28, 30, 32, 35, 38, 39, 40, 41, 45, 47, 48, 54, 57, 60, 64, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [39, 2, 32, 6, 17, 21, 67], ⟨17, true, (130213/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [12, 4, 60, 61, 8, 34], ⟨346, true, (63517/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [13, 5, 61, 62, 8, 63], ⟨356, true, (85461/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [14, 6, 62, 63, 66, 12, 32], ⟨468, true, (7753/62500)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,8, true⟩, [15, 7, 63, 64, 34, 12, 22], ⟨568, true, (793/5000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [43, 7, 61, 15, 62, 36, 19], ⟨167, true, (69307/500000)⟩⟩, ⟨.polynomial 45, [75, 30, 10], ⟨45, true, (354911/1000000)⟩⟩, ⟨.polynomial 48, [75, 6, 62], ⟨15, true, (223213/500000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (223213/500000)⟩, ⟨45, true, (354911/1000000)⟩, ⟨167, true, (69307/500000)⟩, ⟨568, true, (793/5000)⟩, ⟨468, true, (7753/62500)⟩, ⟨356, true, (85461/500000)⟩, ⟨346, true, (63517/500000)⟩, ⟨17, true, (130213/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 88, [32, 34, 3], ⟨58, true, (390161/1000000)⟩⟩, ⟨.polynomial 50, [22, 74, 6], ⟨235, true, (201181/500000)⟩⟩, ⟨.polynomial 53, [49, 7, 69], ⟨569, false, (489067/1000000)⟩⟩, ⟨.polynomial 54, [12, 71, 5], ⟨137, true, (43683/125000)⟩⟩, ⟨.polynomial 55, [72, 71, 15], ⟨379, true, (307663/1000000)⟩⟩, ⟨.polynomial 56, [25, 72, 64], ⟨389, true, (75473/250000)⟩⟩, ⟨.polynomial 89, [24, 39, 69], ⟨145, true, (315587/1000000)⟩⟩, ⟨.polynomial 57, [25, 71, 17], ⟨459, true, (280597/1000000)⟩⟩]
def state19 : List Endpoint := [⟨459, true, (280597/1000000)⟩, ⟨145, true, (315587/1000000)⟩, ⟨389, true, (75473/250000)⟩, ⟨379, true, (307663/1000000)⟩, ⟨137, true, (43683/125000)⟩, ⟨569, false, (489067/1000000)⟩, ⟨235, true, (201181/500000)⟩, ⟨58, true, (390161/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 58, [71, 69, 10], ⟨156, true, (162307/500000)⟩⟩, ⟨.polynomial 90, [72, 25, 40], ⟨158, true, (381297/1000000)⟩⟩, ⟨.polynomial 59, [71, 20, 21], ⟨569, true, (308821/1000000)⟩⟩, ⟨.polynomial 60, [90, 46, 36, 80, 34], ⟨39, true, (84471/200000)⟩⟩, ⟨.polynomial 61, [91, 79, 0, 17, 59], ⟨36, true, (161289/1000000)⟩⟩, ⟨.polynomial 91, [38, 7, 91, 48, 71], ⟨138, true, (16579/100000)⟩⟩, ⟨.polynomial 4, [50, 8, 85, 83, 41], ⟨358, true, (69233/500000)⟩⟩, ⟨.polynomial 7, [85, 82, 20, 50, 62], ⟨136, true, (118903/1000000)⟩⟩]
def state20 : List Endpoint := [⟨136, true, (118903/1000000)⟩, ⟨358, true, (69233/500000)⟩, ⟨138, true, (16579/100000)⟩, ⟨36, true, (161289/1000000)⟩, ⟨39, true, (84471/200000)⟩, ⟨569, true, (308821/1000000)⟩, ⟨158, true, (381297/1000000)⟩, ⟨156, true, (162307/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 62, [96, 82, 17, 87, 60], ⟨48, true, (193841/1000000)⟩⟩, ⟨.polynomial 64, [89, 83, 88, 10, 61], ⟨148, true, (227657/1000000)⟩⟩, ⟨.polynomial 65, [89, 10, 59, 84, 62], ⟨489, true, (54699/250000)⟩⟩, ⟨.polynomial 10, [98, 29, 95, 88, 72], ⟨357, true, (86679/500000)⟩⟩, ⟨.polynomial 92, [21, 83, 96, 13, 75], ⟨457, true, (1181/12500)⟩⟩, ⟨.polynomial 93, [97, 11, 20, 84, 76], ⟨578, true, (108707/1000000)⟩⟩, ⟨.polynomial 11, [7, 14, 91, 88, 67], ⟨345, true, (147671/1000000)⟩⟩, ⟨.polynomial 68, [3, 85, 92, 86, 46], ⟨579, true, (47097/500000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (47097/500000)⟩, ⟨345, true, (147671/1000000)⟩, ⟨578, true, (108707/1000000)⟩, ⟨457, true, (1181/12500)⟩, ⟨357, true, (86679/500000)⟩, ⟨489, true, (54699/250000)⟩, ⟨148, true, (227657/1000000)⟩, ⟨48, true, (193841/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [12, 86, 99, 93, 77], ⟨139, true, (157307/1000000)⟩⟩, ⟨.polynomial 94, [100, 55, 53, 85, 67], ⟨189, true, (59591/500000)⟩⟩, ⟨.polynomial 69, [67, 86, 1, 90, 45], ⟨149, true, (23523/200000)⟩⟩, ⟨.polynomial 20, [87, 4, 91, 97, 0, 7, 74], ⟨147, true, (131031/1000000)⟩⟩, ⟨.polynomial 95, [105, 14, 32, 53, 11, 12, 52], ⟨68, true, (130353/1000000)⟩⟩, ⟨.polynomial 96, [112, 20, 54, 102, 110, 34, 79], ⟨56, true, (127539/1000000)⟩⟩, ⟨.polynomial 75, [96, 26, 15, 2, 101, 93, 74], ⟨178, true, (96883/500000)⟩⟩, ⟨.polynomial 24, [8, 90, 23, 51, 100, 35, 58], ⟨568, true, (8491/50000)⟩⟩]
def state22 : List Endpoint := [⟨568, true, (8491/50000)⟩, ⟨178, true, (96883/500000)⟩, ⟨56, true, (127539/1000000)⟩, ⟨68, true, (130353/1000000)⟩, ⟨147, true, (131031/1000000)⟩, ⟨149, true, (23523/200000)⟩, ⟨189, true, (59591/500000)⟩, ⟨139, true, (157307/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨568, true, (8491/50000)⟩, ⟨178, true, (96883/500000)⟩, ⟨56, true, (127539/1000000)⟩, ⟨68, true, (130353/1000000)⟩, ⟨147, true, (131031/1000000)⟩, ⟨189, true, (59591/500000)⟩, ⟨139, true, (157307/1000000)⟩, ⟨579, true, (47097/500000)⟩, ⟨345, true, (147671/1000000)⟩, ⟨578, true, (108707/1000000)⟩, ⟨457, true, (1181/12500)⟩, ⟨489, true, (54699/250000)⟩, ⟨148, true, (227657/1000000)⟩, ⟨48, true, (193841/1000000)⟩, ⟨136, true, (118903/1000000)⟩, ⟨358, true, (69233/500000)⟩, ⟨36, true, (161289/1000000)⟩, ⟨39, true, (84471/200000)⟩, ⟨569, true, (308821/1000000)⟩, ⟨156, true, (162307/500000)⟩, ⟨459, true, (280597/1000000)⟩, ⟨389, true, (75473/250000)⟩, ⟨379, true, (307663/1000000)⟩, ⟨569, false, (489067/1000000)⟩, ⟨235, true, (201181/500000)⟩, ⟨15, true, (223213/500000)⟩, ⟨167, true, (69307/500000)⟩, ⟨356, true, (85461/500000)⟩, ⟨346, true, (63517/500000)⟩, ⟨17, true, (130213/500000)⟩, ⟨27, true, (15697/125000)⟩, ⟨679, true, (121663/1000000)⟩, ⟨456, true, (29371/200000)⟩, ⟨67, true, (131707/1000000)⟩, ⟨169, true, (12723/125000)⟩, ⟨135, false, (171271/200000)⟩, ⟨13, true, (40957/100000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 29, 30, 32, 34, 37, 38, 39, 40, 43, 44, 45, 54, 55, 57, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 76, [75, 34, 25, 63, 36, 18, 35], ⟨69, true, (259137/1000000)⟩⟩, ⟨.polynomial 25, [76, 57, 26, 23, 37, 8, 36], ⟨79, true, (3287/12500)⟩⟩, ⟨.polynomial 77, [64, 24, 17, 62, 69, 9, 42], ⟨789, true, (32843/200000)⟩⟩, ⟨.polynomial 78, [19, 36, 67], ⟨37, true, (96499/250000)⟩⟩, ⟨.polynomial 79, [77, 6, 36], ⟨45, true, (183697/500000)⟩⟩, ⟨.polynomial 80, [7, 8, 5], ⟨58, true, (6683/15625)⟩⟩, ⟨.polynomial 81, [9, 5, 61], ⟨89, true, (48249/100000)⟩⟩, ⟨.polynomial 83, [47, 50, 27], ⟨349, false, (97299/125000)⟩⟩]
def state23 : List Endpoint := [⟨349, false, (97299/125000)⟩, ⟨89, true, (48249/100000)⟩, ⟨58, true, (6683/15625)⟩, ⟨45, true, (183697/500000)⟩, ⟨37, true, (96499/250000)⟩, ⟨789, true, (32843/200000)⟩, ⟨79, true, (3287/12500)⟩, ⟨69, true, (259137/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 33, [22, 72, 34], ⟨137, true, (350517/1000000)⟩⟩, ⟨.polynomial 34, [19, 13, 68], ⟨145, true, (318511/1000000)⟩⟩, ⟨.polynomial 84, [20, 70, 17], ⟨459, true, (140837/500000)⟩⟩, ⟨.polynomial 85, [70, 20, 12], ⟨158, true, (395473/1000000)⟩⟩, ⟨.polynomial 86, [69, 19, 43], ⟨569, true, (308857/1000000)⟩⟩, ⟨.polynomial 87, [22, 20, 10], ⟨589, true, (91779/250000)⟩⟩, ⟨.polynomial 38, [38, 58], ⟨234, true, (65487/500000)⟩⟩, ⟨.polynomial 39, [2, 57], ⟨469, true, (82937/500000)⟩⟩]
def state24 : List Endpoint := [⟨469, true, (82937/500000)⟩, ⟨234, true, (65487/500000)⟩, ⟨589, true, (91779/250000)⟩, ⟨569, true, (308857/1000000)⟩, ⟨158, true, (395473/1000000)⟩, ⟨459, true, (140837/500000)⟩, ⟨145, true, (318511/1000000)⟩, ⟨137, true, (350517/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [5, 39], ⟨456, true, (147013/1000000)⟩⟩, ⟨.polynomial 41, [42], ⟨13, true, (223213/500000)⟩⟩, ⟨.polynomial 42, [8], ⟨134, false, (681489/1000000)⟩⟩, ⟨.polynomial 43, [27], ⟨135, false, (852329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [59, 84, 53, 36, 91, 26, 76], ⟨169, true, (104723/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 2,3, false⟩, [74, 4, 23, 94, 100, 6, 45], ⟨236, true, (28343/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [74, 6, 21, 95, 96, 89, 43], ⟨368, true, (23229/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [74, 82, 52, 95, 40, 66, 29], ⟨379, false, (459099/1000000)⟩⟩]
def state25 : List Endpoint := [⟨379, false, (459099/1000000)⟩, ⟨368, true, (23229/200000)⟩, ⟨236, true, (28343/200000)⟩, ⟨169, true, (104723/1000000)⟩, ⟨135, false, (852329/1000000)⟩, ⟨134, false, (681489/1000000)⟩, ⟨13, true, (223213/500000)⟩, ⟨456, true, (147013/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [75, 83, 53, 96, 19, 14], ⟨457, true, (96651/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [76, 84, 54, 97, 38, 87, 37], ⟨478, true, (15773/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [77, 85, 55, 98, 20, 14], ⟨578, true, (28999/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [76, 34, 25, 99, 103, 35, 64], ⟨347, true, (41613/200000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [77, 35, 26, 100, 103, 93], ⟨357, true, (173387/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [77, 84, 28, 32, 24, 91, 18], ⟨456, true, (75087/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [77, 57, 99, 8, 60, 26, 102], ⟨67, true, (136581/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [12, 92, 45, 59, 53, 91, 87], ⟨679, true, (61147/500000)⟩⟩]
def state26 : List Endpoint := [⟨679, true, (61147/500000)⟩, ⟨67, true, (136581/1000000)⟩, ⟨456, true, (75087/500000)⟩, ⟨357, true, (173387/1000000)⟩, ⟨347, true, (41613/200000)⟩, ⟨578, true, (28999/250000)⟩, ⟨478, true, (15773/125000)⟩, ⟨457, true, (96651/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨679, true, (61147/500000)⟩, ⟨67, true, (136581/1000000)⟩, ⟨456, true, (75087/500000)⟩, ⟨357, true, (173387/1000000)⟩, ⟨347, true, (41613/200000)⟩, ⟨578, true, (28999/250000)⟩, ⟨478, true, (15773/125000)⟩, ⟨457, true, (96651/1000000)⟩, ⟨379, false, (459099/1000000)⟩, ⟨368, true, (23229/200000)⟩, ⟨236, true, (28343/200000)⟩, ⟨169, true, (104723/1000000)⟩, ⟨135, false, (852329/1000000)⟩, ⟨134, false, (681489/1000000)⟩, ⟨13, true, (223213/500000)⟩, ⟨469, true, (82937/500000)⟩, ⟨589, true, (91779/250000)⟩, ⟨158, true, (395473/1000000)⟩, ⟨137, true, (350517/1000000)⟩, ⟨349, false, (97299/125000)⟩, ⟨89, true, (48249/100000)⟩, ⟨37, true, (96499/250000)⟩, ⟨789, true, (32843/200000)⟩, ⟨69, true, (259137/1000000)⟩, ⟨56, true, (127539/1000000)⟩, ⟨68, true, (130353/1000000)⟩, ⟨147, true, (131031/1000000)⟩, ⟨189, true, (59591/500000)⟩, ⟨139, true, (157307/1000000)⟩, ⟨345, true, (147671/1000000)⟩, ⟨489, true, (54699/250000)⟩, ⟨148, true, (227657/1000000)⟩, ⟨358, true, (69233/500000)⟩, ⟨39, true, (84471/200000)⟩, ⟨156, true, (162307/500000)⟩, ⟨379, true, (307663/1000000)⟩, ⟨15, true, (223213/500000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 23, 24, 25, 28, 29, 31, 34, 35, 36, 37, 38, 40, 43, 44, 47, 49, 51, 54, 57, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 57, 18, 3, 77, 76, 75], ⟨27, true, (5047/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [13, 58, 19, 4, 64, 57], ⟨579, true, (94643/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [45, 0, 37, 5, 16, 38, 71], ⟨17, true, (70457/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [11, 3, 64, 65, 24, 36], ⟨36, true, (40937/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [12, 4, 65, 66, 8, 41], ⟨346, true, (6557/50000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [13, 5, 66, 67, 8, 68], ⟨356, true, (175707/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [14, 6, 67, 68, 71, 12, 36], ⟨468, true, (31301/250000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,8, true⟩, [15, 7, 68, 69, 39, 12, 23], ⟨568, true, (172851/1000000)⟩⟩]
def state27 : List Endpoint := [⟨568, true, (172851/1000000)⟩, ⟨468, true, (31301/250000)⟩, ⟨356, true, (175707/1000000)⟩, ⟨346, true, (6557/50000)⟩, ⟨36, true, (40937/250000)⟩, ⟨17, true, (70457/250000)⟩, ⟨579, true, (94643/1000000)⟩, ⟨27, true, (5047/40000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [50, 6, 66, 15, 67, 42, 19], ⟨167, true, (1127/8000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [51, 7, 67, 16, 40, 26, 36], ⟨178, true, (48779/250000)⟩⟩, ⟨.polynomial 97, [6, 11, 72], ⟨37, true, (393329/1000000)⟩⟩, ⟨.polynomial 45, [82, 35, 13], ⟨45, true, (370713/1000000)⟩⟩, ⟨.polynomial 47, [83, 35, 27], ⟨49, true, (518011/1000000)⟩⟩, ⟨.polynomial 48, [83, 10, 70], ⟨15, true, (116957/250000)⟩⟩, ⟨.polynomial 88, [38, 39, 6], ⟨58, true, (430743/1000000)⟩⟩, ⟨.polynomial 50, [25, 82, 9], ⟨235, true, (205211/500000)⟩⟩]
def state28 : List Endpoint := [⟨235, true, (205211/500000)⟩, ⟨58, true, (430743/1000000)⟩, ⟨15, true, (116957/250000)⟩, ⟨49, true, (518011/1000000)⟩, ⟨45, true, (370713/1000000)⟩, ⟨37, true, (393329/1000000)⟩, ⟨178, true, (48779/250000)⟩, ⟨167, true, (1127/8000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 55, [78, 77, 16], ⟨379, true, (154147/500000)⟩⟩, ⟨.polynomial 56, [26, 78, 70], ⟨389, true, (60429/200000)⟩⟩, ⟨.polynomial 89, [25, 44, 75], ⟨145, true, (160341/500000)⟩⟩, ⟨.polynomial 57, [26, 77, 17], ⟨459, true, (142147/500000)⟩⟩, ⟨.polynomial 58, [77, 75, 11], ⟨156, true, (523/1600)⟩⟩, ⟨.polynomial 90, [78, 26, 11], ⟨158, true, (25257/62500)⟩⟩, ⟨.polynomial 59, [77, 20, 22], ⟨569, true, (309937/1000000)⟩⟩, ⟨.polynomial 60, [96, 51, 37, 86, 35], ⟨39, true, (230627/500000)⟩⟩]
def state29 : List Endpoint := [⟨39, true, (230627/500000)⟩, ⟨569, true, (309937/1000000)⟩, ⟨158, true, (25257/62500)⟩, ⟨156, true, (523/1600)⟩, ⟨459, true, (142147/500000)⟩, ⟨145, true, (160341/500000)⟩, ⟨389, true, (60429/200000)⟩, ⟨379, true, (154147/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 91, [38, 6, 96, 52, 76], ⟨138, true, (180613/1000000)⟩⟩, ⟨.polynomial 98, [14, 86, 1, 87, 33], ⟨36, true, (173113/1000000)⟩⟩, ⟨.polynomial 4, [55, 8, 91, 89, 45], ⟨358, true, (140237/1000000)⟩⟩, ⟨.polynomial 7, [91, 88, 21, 55, 70], ⟨136, true, (122421/1000000)⟩⟩, ⟨.polynomial 62, [102, 88, 16, 93, 68], ⟨48, true, (49661/250000)⟩⟩, ⟨.polynomial 64, [95, 89, 94, 10, 69], ⟨148, true, (114603/500000)⟩⟩, ⟨.polynomial 65, [95, 10, 67, 90, 70], ⟨489, true, (2749/12500)⟩⟩, ⟨.polynomial 10, [104, 29, 101, 94, 79], ⟨357, true, (173747/1000000)⟩⟩]
def state30 : List Endpoint := [⟨357, true, (173747/1000000)⟩, ⟨489, true, (2749/12500)⟩, ⟨148, true, (114603/500000)⟩, ⟨48, true, (49661/250000)⟩, ⟨136, true, (122421/1000000)⟩, ⟨358, true, (140237/1000000)⟩, ⟨36, true, (173113/1000000)⟩, ⟨138, true, (180613/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨357, true, (173747/1000000)⟩, ⟨489, true, (2749/12500)⟩, ⟨148, true, (114603/500000)⟩, ⟨48, true, (49661/250000)⟩, ⟨136, true, (122421/1000000)⟩, ⟨358, true, (140237/1000000)⟩, ⟨36, true, (173113/1000000)⟩, ⟨138, true, (180613/1000000)⟩, ⟨39, true, (230627/500000)⟩, ⟨569, true, (309937/1000000)⟩, ⟨158, true, (25257/62500)⟩, ⟨156, true, (523/1600)⟩, ⟨459, true, (142147/500000)⟩, ⟨145, true, (160341/500000)⟩, ⟨389, true, (60429/200000)⟩, ⟨379, true, (154147/500000)⟩, ⟨235, true, (205211/500000)⟩, ⟨58, true, (430743/1000000)⟩, ⟨15, true, (116957/250000)⟩, ⟨49, true, (518011/1000000)⟩, ⟨45, true, (370713/1000000)⟩, ⟨167, true, (1127/8000)⟩, ⟨568, true, (172851/1000000)⟩, ⟨468, true, (31301/250000)⟩, ⟨356, true, (175707/1000000)⟩, ⟨346, true, (6557/50000)⟩, ⟨17, true, (70457/250000)⟩, ⟨27, true, (5047/40000)⟩, ⟨679, true, (61147/500000)⟩, ⟨67, true, (136581/1000000)⟩, ⟨456, true, (75087/500000)⟩, ⟨169, true, (104723/1000000)⟩, ⟨135, false, (852329/1000000)⟩, ⟨134, false, (681489/1000000)⟩, ⟨13, true, (223213/500000)⟩, ⟨89, true, (48249/100000)⟩, ⟨789, true, (32843/200000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 29, 31, 32, 33, 34, 43, 44, 45, 46, 52, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 92, [20, 57, 70, 13, 50], ⟨457, true, (3897/40000)⟩⟩, ⟨.polynomial 93, [71, 11, 18, 58, 51], ⟨578, true, (2941/25000)⟩⟩, ⟨.polynomial 11, [7, 14, 65, 62, 43], ⟨345, true, (149121/1000000)⟩⟩, ⟨.polynomial 68, [3, 59, 66, 60, 35], ⟨579, true, (47341/500000)⟩⟩, ⟨.polynomial 13, [12, 60, 73, 67, 52], ⟨139, true, (40697/250000)⟩⟩, ⟨.polynomial 99, [24, 59, 74, 63, 43], ⟨149, true, (123293/1000000)⟩⟩, ⟨.polynomial 94, [75, 42, 41, 60, 44], ⟨189, true, (26099/200000)⟩⟩, ⟨.polynomial 100, [61, 27, 65, 25, 1, 77, 55], ⟨147, true, (135533/1000000)⟩⟩]
def state31 : List Endpoint := [⟨147, true, (135533/1000000)⟩, ⟨189, true, (26099/200000)⟩, ⟨149, true, (123293/1000000)⟩, ⟨139, true, (40697/250000)⟩, ⟨579, true, (47341/500000)⟩, ⟨345, true, (149121/1000000)⟩, ⟨578, true, (2941/25000)⟩, ⟨457, true, (3897/40000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 101, [44, 72, 1, 8, 62, 13, 51], ⟨178, true, (198781/1000000)⟩⟩, ⟨.polynomial 95, [80, 16, 32, 43, 12, 13, 42], ⟨68, true, (142349/1000000)⟩⟩, ⟨.polynomial 96, [87, 21, 44, 77, 85, 34, 55], ⟨56, true, (5349/40000)⟩⟩, ⟨.polynomial 76, [84, 42, 29, 72, 45, 20, 43], ⟨69, true, (278461/1000000)⟩⟩, ⟨.polynomial 25, [85, 66, 30, 27, 46, 8, 44], ⟨79, true, (138301/500000)⟩⟩, ⟨.polynomial 77, [73, 28, 18, 71, 78, 9, 53], ⟨789, true, (82547/500000)⟩⟩, ⟨.polynomial 78, [20, 43, 76], ⟨37, true, (201347/500000)⟩⟩, ⟨.polynomial 79, [86, 4, 45], ⟨45, true, (376899/1000000)⟩⟩]
def state32 : List Endpoint := [⟨45, true, (376899/1000000)⟩, ⟨37, true, (201347/500000)⟩, ⟨789, true, (82547/500000)⟩, ⟨79, true, (138301/500000)⟩, ⟨69, true, (278461/1000000)⟩, ⟨56, true, (5349/40000)⟩, ⟨68, true, (142349/1000000)⟩, ⟨178, true, (198781/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 80, [5, 6, 38], ⟨58, true, (17957/40000)⟩⟩, ⟨.polynomial 81, [7, 5, 70], ⟨89, true, (51381/100000)⟩⟩, ⟨.polynomial 83, [58, 61, 30], ⟨349, false, (154939/200000)⟩⟩, ⟨.polynomial 33, [23, 81, 40], ⟨137, true, (44537/125000)⟩⟩, ⟨.polynomial 34, [19, 12, 77], ⟨145, true, (162979/500000)⟩⟩, ⟨.polynomial 84, [20, 79, 17], ⟨459, true, (285107/1000000)⟩⟩, ⟨.polynomial 85, [79, 20, 13], ⟨158, true, (409421/1000000)⟩⟩, ⟨.polynomial 86, [78, 19, 51], ⟨569, true, (38747/125000)⟩⟩]
def state33 : List Endpoint := [⟨569, true, (38747/125000)⟩, ⟨158, true, (409421/1000000)⟩, ⟨459, true, (285107/1000000)⟩, ⟨145, true, (162979/500000)⟩, ⟨137, true, (44537/125000)⟩, ⟨349, false, (154939/200000)⟩, ⟨89, true, (51381/100000)⟩, ⟨58, true, (17957/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 87, [22, 20, 10], ⟨589, true, (47177/125000)⟩⟩, ⟨.polynomial 39, [1, 67], ⟨469, true, (6659/40000)⟩⟩, ⟨.polynomial 41, [44], ⟨13, true, (116957/250000)⟩⟩, ⟨.polynomial 42, [6], ⟨134, false, (337021/500000)⟩⟩, ⟨.polynomial 43, [25], ⟨135, false, (850879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [68, 91, 58, 35, 98, 24, 83], ⟨169, true, (106193/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [81, 4, 18, 101, 102, 95, 44], ⟨368, true, (116173/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [81, 88, 57, 101, 39, 74, 26], ⟨379, false, (90569/200000)⟩⟩]
def state34 : List Endpoint := [⟨379, false, (90569/200000)⟩, ⟨368, true, (116173/1000000)⟩, ⟨169, true, (106193/1000000)⟩, ⟨135, false, (850879/1000000)⟩, ⟨134, false, (337021/500000)⟩, ⟨13, true, (116957/250000)⟩, ⟨469, true, (6659/40000)⟩, ⟨589, true, (47177/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [82, 89, 58, 102, 16, 11], ⟨457, true, (619/6250)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [83, 90, 59, 103, 36, 93, 35], ⟨478, true, (127079/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [84, 91, 60, 104, 17, 11], ⟨578, true, (2419/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 57, 25, 24, 112, 51, 103], ⟨236, true, (144551/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [84, 32, 23, 106, 110, 33, 73], ⟨347, true, (209203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [85, 33, 24, 107, 110, 100], ⟨357, true, (86889/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [85, 91, 26, 28, 22, 98, 16], ⟨456, true, (77161/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [85, 63, 106, 3, 66, 24, 109], ⟨67, true, (13899/100000)⟩⟩]
def state35 : List Endpoint := [⟨67, true, (13899/100000)⟩, ⟨456, true, (77161/500000)⟩, ⟨357, true, (86889/500000)⟩, ⟨347, true, (209203/1000000)⟩, ⟨236, true, (144551/1000000)⟩, ⟨578, true, (2419/20000)⟩, ⟨478, true, (127079/1000000)⟩, ⟨457, true, (619/6250)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨67, true, (13899/100000)⟩, ⟨456, true, (77161/500000)⟩, ⟨357, true, (86889/500000)⟩, ⟨347, true, (209203/1000000)⟩, ⟨236, true, (144551/1000000)⟩, ⟨578, true, (2419/20000)⟩, ⟨478, true, (127079/1000000)⟩, ⟨457, true, (619/6250)⟩, ⟨379, false, (90569/200000)⟩, ⟨368, true, (116173/1000000)⟩, ⟨169, true, (106193/1000000)⟩, ⟨135, false, (850879/1000000)⟩, ⟨134, false, (337021/500000)⟩, ⟨13, true, (116957/250000)⟩, ⟨469, true, (6659/40000)⟩, ⟨589, true, (47177/125000)⟩, ⟨158, true, (409421/1000000)⟩, ⟨137, true, (44537/125000)⟩, ⟨349, false, (154939/200000)⟩, ⟨89, true, (51381/100000)⟩, ⟨37, true, (201347/500000)⟩, ⟨789, true, (82547/500000)⟩, ⟨69, true, (278461/1000000)⟩, ⟨56, true, (5349/40000)⟩, ⟨68, true, (142349/1000000)⟩, ⟨147, true, (135533/1000000)⟩, ⟨189, true, (26099/200000)⟩, ⟨139, true, (40697/250000)⟩, ⟨345, true, (149121/1000000)⟩, ⟨489, true, (2749/12500)⟩, ⟨148, true, (114603/500000)⟩, ⟨136, true, (122421/1000000)⟩, ⟨358, true, (140237/1000000)⟩, ⟨39, true, (230627/500000)⟩, ⟨156, true, (523/1600)⟩, ⟨379, true, (154147/500000)⟩, ⟨15, true, (116957/250000)⟩, ⟨346, true, (6557/50000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 25, 26, 28, 29, 30, 32, 33, 35, 37, 41, 42, 44, 45, 48, 51, 55, 58, 65, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [12, 60, 31, 37, 35, 59, 55], ⟨679, true, (7669/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 59, 18, 3, 78, 77, 76], ⟨27, true, (126779/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [13, 60, 19, 4, 66, 59], ⟨579, true, (94847/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [47, 0, 38, 5, 16, 39, 73], ⟨17, true, (146839/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [12, 3, 66, 67, 24, 37], ⟨36, true, (177427/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [13, 4, 67, 68, 8, 43], ⟨346, true, (26637/200000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [14, 5, 68, 69, 8, 70], ⟨356, true, (89107/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [15, 6, 69, 70, 73, 13, 36], ⟨468, true, (7879/62500)⟩⟩]
def state36 : List Endpoint := [⟨468, true, (7879/62500)⟩, ⟨356, true, (89107/500000)⟩, ⟨346, true, (26637/200000)⟩, ⟨36, true, (177427/1000000)⟩, ⟨17, true, (146839/500000)⟩, ⟨579, true, (94847/1000000)⟩, ⟨27, true, (126779/1000000)⟩, ⟨679, true, (7669/62500)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 5,8, true⟩, [16, 7, 70, 71, 40, 13, 23], ⟨568, true, (89423/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [52, 6, 68, 16, 69, 43, 19], ⟨167, true, (28337/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [53, 7, 69, 17, 40, 26, 36], ⟨178, true, (205037/1000000)⟩⟩, ⟨.polynomial 97, [6, 11, 74], ⟨37, true, (409417/1000000)⟩⟩, ⟨.polynomial 45, [84, 35, 13], ⟨45, true, (381047/1000000)⟩⟩, ⟨.polynomial 47, [85, 35, 27], ⟨49, true, (33621/62500)⟩⟩, ⟨.polynomial 48, [85, 10, 72], ⟨15, true, (239839/500000)⟩⟩, ⟨.polynomial 88, [38, 39, 6], ⟨58, true, (11373/25000)⟩⟩]
def state37 : List Endpoint := [⟨58, true, (11373/25000)⟩, ⟨15, true, (239839/500000)⟩, ⟨49, true, (33621/62500)⟩, ⟨45, true, (381047/1000000)⟩, ⟨37, true, (409417/1000000)⟩, ⟨178, true, (205037/1000000)⟩, ⟨167, true, (28337/200000)⟩, ⟨568, true, (89423/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 50, [20, 84, 9], ⟨235, true, (83153/200000)⟩⟩, ⟨.polynomial 55, [80, 79, 16], ⟨379, true, (9647/31250)⟩⟩, ⟨.polynomial 56, [27, 80, 72], ⟨389, true, (302173/1000000)⟩⟩, ⟨.polynomial 89, [26, 44, 77], ⟨145, true, (327573/1000000)⟩⟩, ⟨.polynomial 57, [27, 79, 17], ⟨459, true, (286887/1000000)⟩⟩, ⟨.polynomial 58, [79, 77, 11], ⟨156, true, (65537/200000)⟩⟩, ⟨.polynomial 90, [80, 27, 11], ⟨158, true, (418987/1000000)⟩⟩, ⟨.polynomial 59, [79, 20, 22], ⟨569, true, (310551/1000000)⟩⟩]
def state38 : List Endpoint := [⟨569, true, (310551/1000000)⟩, ⟨158, true, (418987/1000000)⟩, ⟨156, true, (65537/200000)⟩, ⟨459, true, (286887/1000000)⟩, ⟨145, true, (327573/1000000)⟩, ⟨389, true, (302173/1000000)⟩, ⟨379, true, (9647/31250)⟩, ⟨235, true, (83153/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 102, [101, 5, 57, 93, 69], ⟨38, true, (94289/1000000)⟩⟩, ⟨.polynomial 60, [98, 52, 38, 89, 36], ⟨39, true, (120727/250000)⟩⟩, ⟨.polynomial 91, [39, 7, 1, 53, 79], ⟨138, true, (18931/100000)⟩⟩, ⟨.polynomial 98, [15, 89, 1, 90, 35], ⟨36, true, (36651/200000)⟩⟩, ⟨.polynomial 4, [56, 9, 94, 92, 46], ⟨358, true, (70739/500000)⟩⟩, ⟨.polynomial 7, [94, 91, 22, 56, 73], ⟨136, true, (62121/500000)⟩⟩, ⟨.polynomial 62, [104, 91, 17, 96, 71], ⟨48, true, (25223/125000)⟩⟩, ⟨.polynomial 64, [98, 92, 97, 11, 72], ⟨148, true, (2313/10000)⟩⟩]
def state39 : List Endpoint := [⟨148, true, (2313/10000)⟩, ⟨48, true, (25223/125000)⟩, ⟨136, true, (62121/500000)⟩, ⟨358, true, (70739/500000)⟩, ⟨36, true, (36651/200000)⟩, ⟨138, true, (18931/100000)⟩, ⟨39, true, (120727/250000)⟩, ⟨38, true, (94289/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨148, true, (2313/10000)⟩, ⟨48, true, (25223/125000)⟩, ⟨136, true, (62121/500000)⟩, ⟨358, true, (70739/500000)⟩, ⟨36, true, (36651/200000)⟩, ⟨138, true, (18931/100000)⟩, ⟨39, true, (120727/250000)⟩, ⟨38, true, (94289/1000000)⟩, ⟨569, true, (310551/1000000)⟩, ⟨158, true, (418987/1000000)⟩, ⟨156, true, (65537/200000)⟩, ⟨459, true, (286887/1000000)⟩, ⟨145, true, (327573/1000000)⟩, ⟨389, true, (302173/1000000)⟩, ⟨379, true, (9647/31250)⟩, ⟨235, true, (83153/200000)⟩, ⟨58, true, (11373/25000)⟩, ⟨15, true, (239839/500000)⟩, ⟨49, true, (33621/62500)⟩, ⟨45, true, (381047/1000000)⟩, ⟨178, true, (205037/1000000)⟩, ⟨167, true, (28337/200000)⟩, ⟨568, true, (89423/500000)⟩, ⟨468, true, (7879/62500)⟩, ⟨356, true, (89107/500000)⟩, ⟨346, true, (26637/200000)⟩, ⟨17, true, (146839/500000)⟩, ⟨579, true, (94847/1000000)⟩, ⟨27, true, (126779/1000000)⟩, ⟨679, true, (7669/62500)⟩, ⟨67, true, (13899/100000)⟩, ⟨456, true, (77161/500000)⟩, ⟨169, true, (106193/1000000)⟩, ⟨135, false, (850879/1000000)⟩, ⟨134, false, (337021/500000)⟩, ⟨13, true, (116957/250000)⟩, ⟨89, true, (51381/100000)⟩, ⟨789, true, (82547/500000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 42, 43, 44, 45, 51, 53, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 65, [66, 11, 38, 61, 41], ⟨489, true, (55177/250000)⟩⟩, ⟨.polynomial 10, [74, 28, 72, 65, 50], ⟨357, true, (173911/1000000)⟩⟩, ⟨.polynomial 92, [21, 60, 73, 14, 53], ⟨457, true, (24963/250000)⟩⟩, ⟨.polynomial 93, [74, 12, 19, 61, 54], ⟨578, true, (123143/1000000)⟩⟩, ⟨.polynomial 11, [7, 15, 68, 65, 46], ⟨345, true, (150149/1000000)⟩⟩, ⟨.polynomial 68, [3, 62, 69, 63, 38], ⟨579, true, (94861/1000000)⟩⟩, ⟨.polynomial 13, [12, 63, 76, 70, 55], ⟨139, true, (165839/1000000)⟩⟩, ⟨.polynomial 99, [25, 62, 77, 66, 46], ⟨149, true, (127313/1000000)⟩⟩]
def state40 : List Endpoint := [⟨149, true, (127313/1000000)⟩, ⟨139, true, (165839/1000000)⟩, ⟨579, true, (94861/1000000)⟩, ⟨345, true, (150149/1000000)⟩, ⟨578, true, (123143/1000000)⟩, ⟨457, true, (24963/250000)⟩, ⟨357, true, (173911/1000000)⟩, ⟨489, true, (55177/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 94, [78, 45, 44, 63, 47], ⟨189, true, (136993/1000000)⟩⟩, ⟨.polynomial 100, [64, 28, 68, 26, 1, 80, 58], ⟨147, true, (5569/40000)⟩⟩, ⟨.polynomial 95, [82, 15, 33, 45, 11, 12, 44], ⟨68, true, (150809/1000000)⟩⟩, ⟨.polynomial 96, [88, 21, 46, 79, 86, 35, 57], ⟨56, true, (137209/1000000)⟩⟩, ⟨.polynomial 76, [85, 44, 29, 74, 47, 20, 45], ⟨69, true, (289279/1000000)⟩⟩, ⟨.polynomial 25, [86, 68, 30, 27, 48, 7, 46], ⟨79, true, (142039/500000)⟩⟩, ⟨.polynomial 77, [75, 28, 17, 73, 80, 8, 55], ⟨789, true, (3313/20000)⟩⟩, ⟨.polynomial 78, [19, 45, 78], ⟨37, true, (83049/200000)⟩⟩]
def state41 : List Endpoint := [⟨37, true, (83049/200000)⟩, ⟨789, true, (3313/20000)⟩, ⟨79, true, (142039/500000)⟩, ⟨69, true, (289279/1000000)⟩, ⟨56, true, (137209/1000000)⟩, ⟨68, true, (150809/1000000)⟩, ⟨147, true, (5569/40000)⟩, ⟨189, true, (136993/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 79, [88, 4, 47], ⟨45, true, (384531/1000000)⟩⟩, ⟨.polynomial 80, [5, 6, 39], ⟨58, true, (29179/62500)⟩⟩, ⟨.polynomial 81, [7, 5, 72], ⟨89, true, (16659/31250)⟩⟩, ⟨.polynomial 83, [60, 63, 30], ⟨349, false, (386051/500000)⟩⟩, ⟨.polynomial 33, [22, 83, 41], ⟨137, true, (358927/1000000)⟩⟩, ⟨.polynomial 34, [18, 11, 79], ⟨145, true, (332077/1000000)⟩⟩, ⟨.polynomial 84, [19, 81, 16], ⟨459, true, (287713/1000000)⟩⟩, ⟨.polynomial 85, [81, 19, 43], ⟨158, true, (21059/50000)⟩⟩]
def state42 : List Endpoint := [⟨158, true, (21059/50000)⟩, ⟨459, true, (287713/1000000)⟩, ⟨145, true, (332077/1000000)⟩, ⟨137, true, (358927/1000000)⟩, ⟨349, false, (386051/500000)⟩, ⟨89, true, (16659/31250)⟩, ⟨58, true, (29179/62500)⟩, ⟨45, true, (384531/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 86, [80, 18, 53], ⟨569, true, (62113/200000)⟩⟩, ⟨.polynomial 87, [21, 19, 10], ⟨589, true, (191827/500000)⟩⟩, ⟨.polynomial 39, [1, 69], ⟨469, true, (20849/125000)⟩⟩, ⟨.polynomial 41, [44], ⟨13, true, (239839/500000)⟩⟩, ⟨.polynomial 42, [6], ⟨134, false, (667923/1000000)⟩⟩, ⟨.polynomial 43, [24], ⟨135, false, (849851/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [70, 93, 60, 34, 100, 23, 85], ⟨169, true, (26753/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [83, 4, 18, 103, 38, 97, 44], ⟨368, true, (116433/1000000)⟩⟩]
def state43 : List Endpoint := [⟨368, true, (116433/1000000)⟩, ⟨169, true, (26753/250000)⟩, ⟨135, false, (849851/1000000)⟩, ⟨134, false, (667923/1000000)⟩, ⟨13, true, (239839/500000)⟩, ⟨469, true, (20849/125000)⟩, ⟨589, true, (191827/500000)⟩, ⟨569, true, (62113/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [83, 90, 58, 103, 38, 76, 25], ⟨379, false, (112341/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [84, 91, 59, 104, 16, 11], ⟨457, true, (50489/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [85, 92, 60, 105, 35, 95, 34], ⟨478, true, (15977/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [86, 93, 61, 106, 17, 11], ⟨578, true, (25027/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [86, 58, 25, 24, 113, 51, 105], ⟨236, true, (74267/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [86, 31, 23, 108, 111, 32, 75], ⟨347, true, (104987/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [87, 32, 24, 109, 111, 102], ⟨357, true, (86961/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [87, 93, 26, 28, 22, 100, 16], ⟨456, true, (78717/500000)⟩⟩]
def state44 : List Endpoint := [⟨456, true, (78717/500000)⟩, ⟨357, true, (86961/500000)⟩, ⟨347, true, (104987/500000)⟩, ⟨236, true, (74267/500000)⟩, ⟨578, true, (25027/200000)⟩, ⟨478, true, (15977/125000)⟩, ⟨457, true, (50489/500000)⟩, ⟨379, false, (112341/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨456, true, (78717/500000)⟩, ⟨357, true, (86961/500000)⟩, ⟨347, true, (104987/500000)⟩, ⟨236, true, (74267/500000)⟩, ⟨578, true, (25027/200000)⟩, ⟨478, true, (15977/125000)⟩, ⟨457, true, (50489/500000)⟩, ⟨379, false, (112341/250000)⟩, ⟨368, true, (116433/1000000)⟩, ⟨169, true, (26753/250000)⟩, ⟨135, false, (849851/1000000)⟩, ⟨134, false, (667923/1000000)⟩, ⟨13, true, (239839/500000)⟩, ⟨469, true, (20849/125000)⟩, ⟨589, true, (191827/500000)⟩, ⟨158, true, (21059/50000)⟩, ⟨137, true, (358927/1000000)⟩, ⟨349, false, (386051/500000)⟩, ⟨89, true, (16659/31250)⟩, ⟨37, true, (83049/200000)⟩, ⟨789, true, (3313/20000)⟩, ⟨69, true, (289279/1000000)⟩, ⟨56, true, (137209/1000000)⟩, ⟨68, true, (150809/1000000)⟩, ⟨147, true, (5569/40000)⟩, ⟨189, true, (136993/1000000)⟩, ⟨139, true, (165839/1000000)⟩, ⟨345, true, (150149/1000000)⟩, ⟨489, true, (55177/250000)⟩, ⟨148, true, (2313/10000)⟩, ⟨136, true, (62121/500000)⟩, ⟨358, true, (70739/500000)⟩, ⟨39, true, (120727/250000)⟩, ⟨156, true, (65537/200000)⟩, ⟨379, true, (9647/31250)⟩, ⟨15, true, (239839/500000)⟩, ⟨356, true, (89107/500000)⟩, ⟨346, true, (26637/200000)⟩, ⟨27, true, (126779/1000000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20, 21, 24, 25, 27, 28, 29, 30, 31, 33, 35, 39, 40, 42, 43, 46, 50, 54, 57, 64, 65, 68, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [48, 36, 69, 3, 38, 19, 72], ⟨67, true, (70397/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [12, 62, 31, 38, 35, 61, 57], ⟨679, true, (61517/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 61, 18, 3, 80, 79, 78], ⟨27, true, (12707/100000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [13, 62, 19, 4, 68, 61], ⟨579, true, (94977/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [49, 0, 38, 5, 16, 39, 75], ⟨17, true, (3003/10000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [12, 3, 68, 69, 24, 37], ⟨36, true, (4647/25000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [13, 4, 69, 70, 8, 45], ⟨346, true, (16797/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [14, 5, 70, 71, 8, 72], ⟨356, true, (22453/125000)⟩⟩]
def state45 : List Endpoint := [⟨356, true, (22453/125000)⟩, ⟨346, true, (16797/125000)⟩, ⟨36, true, (4647/25000)⟩, ⟨17, true, (3003/10000)⟩, ⟨579, true, (94977/1000000)⟩, ⟨27, true, (12707/100000)⟩, ⟨679, true, (61517/500000)⟩, ⟨67, true, (70397/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [15, 6, 71, 72, 75, 13, 36], ⟨468, true, (25327/200000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,8, true⟩, [16, 7, 72, 73, 40, 13, 23], ⟨568, true, (22889/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [54, 6, 70, 16, 71, 43, 19], ⟨167, true, (142073/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [55, 7, 71, 17, 40, 26, 36], ⟨178, true, (3308/15625)⟩⟩, ⟨.polynomial 97, [6, 11, 76], ⟨37, true, (209837/500000)⟩⟩, ⟨.polynomial 45, [86, 35, 13], ⟨45, true, (387643/1000000)⟩⟩, ⟨.polynomial 47, [87, 35, 27], ⟨49, true, (549071/1000000)⟩⟩, ⟨.polynomial 48, [87, 10, 74], ⟨15, true, (4863/10000)⟩⟩]
def state46 : List Endpoint := [⟨15, true, (4863/10000)⟩, ⟨49, true, (549071/1000000)⟩, ⟨45, true, (387643/1000000)⟩, ⟨37, true, (209837/500000)⟩, ⟨178, true, (3308/15625)⟩, ⟨167, true, (142073/1000000)⟩, ⟨568, true, (22889/125000)⟩, ⟨468, true, (25327/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 88, [38, 39, 6], ⟨58, true, (47113/100000)⟩⟩, ⟨.polynomial 50, [20, 86, 9], ⟨235, true, (210579/500000)⟩⟩, ⟨.polynomial 55, [82, 81, 16], ⟨379, true, (154517/500000)⟩⟩, ⟨.polynomial 56, [27, 82, 74], ⟨389, true, (302433/1000000)⟩⟩, ⟨.polynomial 89, [26, 44, 79], ⟨145, true, (333203/1000000)⟩⟩, ⟨.polynomial 57, [27, 81, 17], ⟨459, true, (57791/200000)⟩⟩, ⟨.polynomial 58, [81, 79, 11], ⟨156, true, (328073/1000000)⟩⟩, ⟨.polynomial 90, [82, 27, 11], ⟨158, true, (429847/1000000)⟩⟩]
def state47 : List Endpoint := [⟨158, true, (429847/1000000)⟩, ⟨156, true, (328073/1000000)⟩, ⟨459, true, (57791/200000)⟩, ⟨145, true, (333203/1000000)⟩, ⟨389, true, (302433/1000000)⟩, ⟨379, true, (154517/500000)⟩, ⟨235, true, (210579/500000)⟩, ⟨58, true, (47113/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 59, [81, 20, 22], ⟨569, true, (311011/1000000)⟩⟩, ⟨.polynomial 102, [103, 5, 57, 95, 71], ⟨38, true, (19399/200000)⟩⟩, ⟨.polynomial 60, [100, 52, 38, 91, 36], ⟨39, true, (495071/1000000)⟩⟩, ⟨.polynomial 91, [39, 7, 1, 53, 81], ⟨138, true, (48669/250000)⟩⟩, ⟨.polynomial 98, [15, 91, 1, 92, 35], ⟨36, true, (94657/500000)⟩⟩, ⟨.polynomial 4, [56, 9, 96, 94, 46], ⟨358, true, (71203/500000)⟩⟩, ⟨.polynomial 7, [96, 93, 22, 56, 75], ⟨136, true, (5011/40000)⟩⟩, ⟨.polynomial 62, [106, 93, 17, 98, 73], ⟨48, true, (203789/1000000)⟩⟩]
def state48 : List Endpoint := [⟨48, true, (203789/1000000)⟩, ⟨136, true, (5011/40000)⟩, ⟨358, true, (71203/500000)⟩, ⟨36, true, (94657/500000)⟩, ⟨138, true, (48669/250000)⟩, ⟨39, true, (495071/1000000)⟩, ⟨38, true, (19399/200000)⟩, ⟨569, true, (311011/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨48, true, (203789/1000000)⟩, ⟨136, true, (5011/40000)⟩, ⟨358, true, (71203/500000)⟩, ⟨36, true, (94657/500000)⟩, ⟨138, true, (48669/250000)⟩, ⟨39, true, (495071/1000000)⟩, ⟨38, true, (19399/200000)⟩, ⟨569, true, (311011/1000000)⟩, ⟨158, true, (429847/1000000)⟩, ⟨156, true, (328073/1000000)⟩, ⟨459, true, (57791/200000)⟩, ⟨145, true, (333203/1000000)⟩, ⟨389, true, (302433/1000000)⟩, ⟨379, true, (154517/500000)⟩, ⟨235, true, (210579/500000)⟩, ⟨58, true, (47113/100000)⟩, ⟨15, true, (4863/10000)⟩, ⟨49, true, (549071/1000000)⟩, ⟨45, true, (387643/1000000)⟩, ⟨178, true, (3308/15625)⟩, ⟨167, true, (142073/1000000)⟩, ⟨568, true, (22889/125000)⟩, ⟨468, true, (25327/200000)⟩, ⟨356, true, (22453/125000)⟩, ⟨346, true, (16797/125000)⟩, ⟨17, true, (3003/10000)⟩, ⟨579, true, (94977/1000000)⟩, ⟨27, true, (12707/100000)⟩, ⟨679, true, (61517/500000)⟩, ⟨67, true, (70397/500000)⟩, ⟨456, true, (78717/500000)⟩, ⟨169, true, (26753/250000)⟩, ⟨135, false, (849851/1000000)⟩, ⟨134, false, (667923/1000000)⟩, ⟨13, true, (239839/500000)⟩, ⟨89, true, (16659/31250)⟩, ⟨789, true, (3313/20000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 41, 42, 43, 44, 50, 52, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 64, [66, 60, 65, 11, 40], ⟨148, true, (233011/1000000)⟩⟩, ⟨.polynomial 65, [66, 11, 38, 61, 41], ⟨489, true, (27667/125000)⟩⟩, ⟨.polynomial 10, [74, 28, 72, 65, 50], ⟨357, true, (34803/200000)⟩⟩, ⟨.polynomial 92, [21, 60, 73, 14, 53], ⟨457, true, (4063/40000)⟩⟩, ⟨.polynomial 93, [74, 12, 19, 61, 54], ⟨578, true, (126957/1000000)⟩⟩, ⟨.polynomial 11, [7, 15, 68, 65, 46], ⟨345, true, (3019/20000)⟩⟩, ⟨.polynomial 68, [3, 62, 69, 63, 38], ⟨579, true, (94987/1000000)⟩⟩, ⟨.polynomial 13, [12, 63, 76, 70, 55], ⟨139, true, (167553/1000000)⟩⟩]
def state49 : List Endpoint := [⟨139, true, (167553/1000000)⟩, ⟨579, true, (94987/1000000)⟩, ⟨345, true, (3019/20000)⟩, ⟨578, true, (126957/1000000)⟩, ⟨457, true, (4063/40000)⟩, ⟨357, true, (34803/200000)⟩, ⟨489, true, (27667/125000)⟩, ⟨148, true, (233011/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 99, [25, 62, 77, 66, 46], ⟨149, true, (3239/25000)⟩⟩, ⟨.polynomial 94, [78, 45, 44, 63, 47], ⟨189, true, (28199/200000)⟩⟩, ⟨.polynomial 100, [64, 28, 68, 26, 1, 80, 58], ⟨147, true, (35351/250000)⟩⟩, ⟨.polynomial 95, [82, 15, 33, 45, 11, 12, 44], ⟨68, true, (156273/1000000)⟩⟩, ⟨.polynomial 96, [88, 21, 46, 79, 86, 35, 57], ⟨56, true, (34783/250000)⟩⟩, ⟨.polynomial 76, [85, 44, 29, 74, 47, 20, 45], ⟨69, true, (147727/500000)⟩⟩, ⟨.polynomial 25, [86, 68, 30, 27, 48, 7, 46], ⟨79, true, (28841/100000)⟩⟩, ⟨.polynomial 77, [75, 28, 17, 73, 80, 8, 55], ⟨789, true, (16607/100000)⟩⟩]
def state50 : List Endpoint := [⟨789, true, (16607/100000)⟩, ⟨79, true, (28841/100000)⟩, ⟨69, true, (147727/500000)⟩, ⟨56, true, (34783/250000)⟩, ⟨68, true, (156273/1000000)⟩, ⟨147, true, (35351/250000)⟩, ⟨189, true, (28199/200000)⟩, ⟨149, true, (3239/25000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 78, [19, 45, 78], ⟨37, true, (105777/250000)⟩⟩, ⟨.polynomial 79, [88, 4, 47], ⟨45, true, (194783/500000)⟩⟩, ⟨.polynomial 80, [5, 6, 39], ⟨58, true, (478517/1000000)⟩⟩, ⟨.polynomial 81, [7, 5, 72], ⟨89, true, (544727/1000000)⟩⟩, ⟨.polynomial 83, [60, 63, 30], ⟨349, false, (385017/500000)⟩⟩, ⟨.polynomial 33, [22, 83, 41], ⟨137, true, (90087/250000)⟩⟩, ⟨.polynomial 34, [18, 11, 79], ⟨145, true, (335979/1000000)⟩⟩, ⟨.polynomial 84, [19, 81, 16], ⟨459, true, (144781/500000)⟩⟩]
def state51 : List Endpoint := [⟨459, true, (144781/500000)⟩, ⟨145, true, (335979/1000000)⟩, ⟨137, true, (90087/250000)⟩, ⟨349, false, (385017/500000)⟩, ⟨89, true, (544727/1000000)⟩, ⟨58, true, (478517/1000000)⟩, ⟨45, true, (194783/500000)⟩, ⟨37, true, (105777/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 85, [81, 19, 43], ⟨158, true, (431669/1000000)⟩⟩, ⟨.polynomial 86, [80, 18, 53], ⟨569, true, (311021/1000000)⟩⟩, ⟨.polynomial 87, [21, 19, 10], ⟨589, true, (194007/500000)⟩⟩, ⟨.polynomial 39, [1, 69], ⟨469, true, (167037/1000000)⟩⟩, ⟨.polynomial 41, [44], ⟨13, true, (4863/10000)⟩⟩, ⟨.polynomial 42, [6], ⟨134, false, (664021/1000000)⟩⟩, ⟨.polynomial 43, [24], ⟨135, false, (16981/20000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [70, 93, 60, 34, 100, 23, 85], ⟨169, true, (13441/125000)⟩⟩]
def state52 : List Endpoint := [⟨169, true, (13441/125000)⟩, ⟨135, false, (16981/20000)⟩, ⟨134, false, (664021/1000000)⟩, ⟨13, true, (4863/10000)⟩, ⟨469, true, (167037/1000000)⟩, ⟨589, true, (194007/500000)⟩, ⟨569, true, (311021/1000000)⟩, ⟨158, true, (431669/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [83, 4, 18, 103, 38, 97, 44], ⟨368, true, (117/1000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [83, 90, 58, 103, 38, 76, 25], ⟨379, false, (27963/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [84, 91, 59, 104, 16, 11], ⟨457, true, (102237/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [85, 92, 60, 105, 35, 95, 34], ⟨478, true, (6417/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [86, 93, 61, 106, 17, 11], ⟨578, true, (25651/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [86, 58, 25, 24, 113, 51, 105], ⟨236, true, (37877/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [86, 31, 23, 108, 111, 32, 75], ⟨347, true, (210573/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [87, 32, 24, 109, 111, 102], ⟨357, true, (174023/1000000)⟩⟩]
def state53 : List Endpoint := [⟨357, true, (174023/1000000)⟩, ⟨347, true, (210573/1000000)⟩, ⟨236, true, (37877/250000)⟩, ⟨578, true, (25651/200000)⟩, ⟨478, true, (6417/50000)⟩, ⟨457, true, (102237/1000000)⟩, ⟨379, false, (27963/62500)⟩, ⟨368, true, (117/1000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨357, true, (174023/1000000)⟩, ⟨347, true, (210573/1000000)⟩, ⟨236, true, (37877/250000)⟩, ⟨578, true, (25651/200000)⟩, ⟨478, true, (6417/50000)⟩, ⟨457, true, (102237/1000000)⟩, ⟨379, false, (27963/62500)⟩, ⟨368, true, (117/1000)⟩, ⟨169, true, (13441/125000)⟩, ⟨135, false, (16981/20000)⟩, ⟨134, false, (664021/1000000)⟩, ⟨13, true, (4863/10000)⟩, ⟨469, true, (167037/1000000)⟩, ⟨589, true, (194007/500000)⟩, ⟨158, true, (431669/1000000)⟩, ⟨459, true, (144781/500000)⟩, ⟨137, true, (90087/250000)⟩, ⟨349, false, (385017/500000)⟩, ⟨89, true, (544727/1000000)⟩, ⟨45, true, (194783/500000)⟩, ⟨37, true, (105777/250000)⟩, ⟨789, true, (16607/100000)⟩, ⟨69, true, (147727/500000)⟩, ⟨56, true, (34783/250000)⟩, ⟨68, true, (156273/1000000)⟩, ⟨147, true, (35351/250000)⟩, ⟨189, true, (28199/200000)⟩, ⟨139, true, (167553/1000000)⟩, ⟨345, true, (3019/20000)⟩, ⟨489, true, (27667/125000)⟩, ⟨148, true, (233011/1000000)⟩, ⟨136, true, (5011/40000)⟩, ⟨358, true, (71203/500000)⟩, ⟨39, true, (495071/1000000)⟩, ⟨156, true, (328073/1000000)⟩, ⟨379, true, (154517/500000)⟩, ⟨15, true, (4863/10000)⟩, ⟨356, true, (22453/125000)⟩, ⟨346, true, (16797/125000)⟩, ⟨27, true, (12707/100000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 32, 34, 38, 39, 41, 42, 45, 49, 53, 56, 63, 64, 67, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [50, 56, 22, 24, 19, 63, 15], ⟨456, true, (19939/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [50, 38, 71, 3, 40, 21, 74], ⟨67, true, (70949/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [12, 64, 33, 40, 37, 63, 59], ⟨679, true, (15407/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 63, 19, 3, 82, 81, 80], ⟨27, true, (127237/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [13, 64, 20, 4, 70, 63], ⟨579, true, (47539/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [51, 0, 40, 5, 16, 41, 77], ⟨17, true, (12163/40000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [12, 3, 70, 71, 26, 39], ⟨36, true, (23857/125000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [13, 4, 71, 72, 8, 47], ⟨346, true, (8443/62500)⟩⟩]
def state54 : List Endpoint := [⟨346, true, (8443/62500)⟩, ⟨36, true, (23857/125000)⟩, ⟨17, true, (12163/40000)⟩, ⟨579, true, (47539/500000)⟩, ⟨27, true, (127237/1000000)⟩, ⟨679, true, (15407/125000)⟩, ⟨67, true, (70949/500000)⟩, ⟨456, true, (19939/125000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [14, 5, 72, 73, 8, 74], ⟨356, true, (18043/100000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [15, 6, 73, 74, 77, 13, 38], ⟨468, true, (63511/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,8, true⟩, [16, 7, 74, 75, 42, 13, 23], ⟨568, true, (186147/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [56, 6, 72, 16, 73, 45, 19], ⟨167, true, (71149/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [57, 7, 73, 17, 42, 26, 38], ⟨178, true, (54137/250000)⟩⟩, ⟨.polynomial 97, [6, 11, 78], ⟨37, true, (212877/500000)⟩⟩, ⟨.polynomial 45, [88, 37, 13], ⟨45, true, (97911/250000)⟩⟩, ⟨.polynomial 47, [89, 37, 27], ⟨49, true, (555491/1000000)⟩⟩]
def state55 : List Endpoint := [⟨49, true, (555491/1000000)⟩, ⟨45, true, (97911/250000)⟩, ⟨37, true, (212877/500000)⟩, ⟨178, true, (54137/250000)⟩, ⟨167, true, (71149/500000)⟩, ⟨568, true, (186147/1000000)⟩, ⟨468, true, (63511/500000)⟩, ⟨356, true, (18043/100000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 48, [89, 10, 76], ⟨15, true, (19603/40000)⟩⟩, ⟨.polynomial 88, [40, 41, 6], ⟨58, true, (30097/62500)⟩⟩, ⟨.polynomial 50, [20, 88, 9], ⟨235, true, (212469/500000)⟩⟩, ⟨.polynomial 55, [84, 83, 16], ⟨379, true, (38657/125000)⟩⟩, ⟨.polynomial 56, [27, 84, 76], ⟨389, true, (303/1000)⟩⟩, ⟨.polynomial 89, [26, 46, 81], ⟨145, true, (336641/1000000)⟩⟩, ⟨.polynomial 57, [27, 83, 17], ⟨459, true, (58063/200000)⟩⟩, ⟨.polynomial 58, [83, 81, 11], ⟨156, true, (164149/500000)⟩⟩]
def state56 : List Endpoint := [⟨156, true, (164149/500000)⟩, ⟨459, true, (58063/200000)⟩, ⟨145, true, (336641/1000000)⟩, ⟨389, true, (303/1000)⟩, ⟨379, true, (38657/125000)⟩, ⟨235, true, (212469/500000)⟩, ⟨58, true, (30097/62500)⟩, ⟨15, true, (19603/40000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 90, [84, 27, 11], ⟨158, true, (437803/1000000)⟩⟩, ⟨.polynomial 59, [83, 20, 22], ⟨569, true, (155667/500000)⟩⟩, ⟨.polynomial 102, [105, 5, 59, 97, 73], ⟨38, true, (12321/125000)⟩⟩, ⟨.polynomial 60, [102, 54, 38, 93, 36], ⟨39, true, (25101/50000)⟩⟩, ⟨.polynomial 91, [39, 7, 1, 55, 83], ⟨138, true, (197947/1000000)⟩⟩, ⟨.polynomial 98, [15, 93, 1, 94, 35], ⟨36, true, (3857/20000)⟩⟩, ⟨.polynomial 4, [58, 9, 98, 96, 47], ⟨358, true, (71607/500000)⟩⟩, ⟨.polynomial 7, [98, 95, 22, 58, 77], ⟨136, true, (125863/1000000)⟩⟩]
def state57 : List Endpoint := [⟨136, true, (125863/1000000)⟩, ⟨358, true, (71607/500000)⟩, ⟨36, true, (3857/20000)⟩, ⟨138, true, (197947/1000000)⟩, ⟨39, true, (25101/50000)⟩, ⟨38, true, (12321/125000)⟩, ⟨569, true, (155667/500000)⟩, ⟨158, true, (437803/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨136, true, (125863/1000000)⟩, ⟨358, true, (71607/500000)⟩, ⟨36, true, (3857/20000)⟩, ⟨138, true, (197947/1000000)⟩, ⟨39, true, (25101/50000)⟩, ⟨38, true, (12321/125000)⟩, ⟨569, true, (155667/500000)⟩, ⟨158, true, (437803/1000000)⟩, ⟨156, true, (164149/500000)⟩, ⟨459, true, (58063/200000)⟩, ⟨145, true, (336641/1000000)⟩, ⟨389, true, (303/1000)⟩, ⟨379, true, (38657/125000)⟩, ⟨235, true, (212469/500000)⟩, ⟨58, true, (30097/62500)⟩, ⟨15, true, (19603/40000)⟩, ⟨49, true, (555491/1000000)⟩, ⟨45, true, (97911/250000)⟩, ⟨178, true, (54137/250000)⟩, ⟨167, true, (71149/500000)⟩, ⟨568, true, (186147/1000000)⟩, ⟨468, true, (63511/500000)⟩, ⟨356, true, (18043/100000)⟩, ⟨346, true, (8443/62500)⟩, ⟨17, true, (12163/40000)⟩, ⟨579, true, (47539/500000)⟩, ⟨27, true, (127237/1000000)⟩, ⟨679, true, (15407/125000)⟩, ⟨67, true, (70949/500000)⟩, ⟨456, true, (19939/125000)⟩, ⟨169, true, (13441/125000)⟩, ⟨135, false, (16981/20000)⟩, ⟨134, false, (664021/1000000)⟩, ⟨13, true, (4863/10000)⟩, ⟨89, true, (544727/1000000)⟩, ⟨789, true, (16607/100000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (529671/1000000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 40, 41, 42, 43, 50, 53, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 62, [72, 59, 17, 64, 39], ⟨48, true, (41001/200000)⟩⟩, ⟨.polynomial 64, [66, 60, 65, 11, 40], ⟨148, true, (29257/125000)⟩⟩, ⟨.polynomial 65, [66, 11, 38, 61, 41], ⟨489, true, (887/4000)⟩⟩, ⟨.polynomial 10, [74, 28, 72, 65, 50], ⟨357, true, (10881/62500)⟩⟩, ⟨.polynomial 92, [21, 60, 73, 14, 53], ⟨457, true, (102623/1000000)⟩⟩, ⟨.polynomial 93, [74, 12, 19, 61, 54], ⟨578, true, (129547/1000000)⟩⟩, ⟨.polynomial 11, [7, 15, 68, 65, 46], ⟨345, true, (151561/1000000)⟩⟩, ⟨.polynomial 68, [3, 62, 69, 63, 38], ⟨579, true, (47543/500000)⟩⟩]
def state58 : List Endpoint := [⟨579, true, (47543/500000)⟩, ⟨345, true, (151561/1000000)⟩, ⟨578, true, (129547/1000000)⟩, ⟨457, true, (102623/1000000)⟩, ⟨357, true, (10881/62500)⟩, ⟨489, true, (887/4000)⟩, ⟨148, true, (29257/125000)⟩, ⟨48, true, (41001/200000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 13, [12, 63, 76, 70, 55], ⟨139, true, (42133/250000)⟩⟩, ⟨.polynomial 99, [25, 62, 77, 66, 46], ⟨149, true, (16357/125000)⟩⟩, ⟨.polynomial 94, [78, 45, 44, 63, 47], ⟨189, true, (35857/250000)⟩⟩, ⟨.polynomial 100, [64, 28, 68, 26, 1, 80, 58], ⟨147, true, (142683/1000000)⟩⟩, ⟨.polynomial 95, [82, 15, 33, 45, 11, 12, 44], ⟨68, true, (159607/1000000)⟩⟩, ⟨.polynomial 96, [88, 21, 46, 79, 86, 35, 57], ⟨56, true, (14021/100000)⟩⟩, ⟨.polynomial 76, [85, 44, 29, 74, 47, 20, 45], ⟨69, true, (299079/1000000)⟩⟩, ⟨.polynomial 25, [86, 68, 30, 27, 48, 7, 46], ⟨79, true, (145491/500000)⟩⟩]
def state59 : List Endpoint := [⟨79, true, (145491/500000)⟩, ⟨69, true, (299079/1000000)⟩, ⟨56, true, (14021/100000)⟩, ⟨68, true, (159607/1000000)⟩, ⟨147, true, (142683/1000000)⟩, ⟨189, true, (35857/250000)⟩, ⟨149, true, (16357/125000)⟩, ⟨139, true, (42133/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 77, [75, 28, 17, 73, 80, 8, 55], ⟨789, true, (83207/500000)⟩⟩, ⟨.polynomial 103, [21, 64, 79], ⟨35, true, (53603/100000)⟩⟩, ⟨.polynomial 78, [20, 46, 79], ⟨37, true, (106937/250000)⟩⟩, ⟨.polynomial 79, [89, 5, 48], ⟨45, true, (196361/500000)⟩⟩, ⟨.polynomial 80, [6, 7, 40], ⟨58, true, (121491/250000)⟩⟩, ⟨.polynomial 83, [60, 63, 30], ⟨349, false, (384337/500000)⟩⟩, ⟨.polynomial 33, [22, 83, 41], ⟨137, true, (361161/1000000)⟩⟩, ⟨.polynomial 34, [18, 11, 79], ⟨145, true, (169153/500000)⟩⟩]
def state60 : List Endpoint := [⟨145, true, (169153/500000)⟩, ⟨137, true, (361161/1000000)⟩, ⟨349, false, (384337/500000)⟩, ⟨58, true, (121491/250000)⟩, ⟨45, true, (196361/500000)⟩, ⟨37, true, (106937/250000)⟩, ⟨35, true, (53603/100000)⟩, ⟨789, true, (83207/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 84, [19, 81, 16], ⟨459, true, (290709/1000000)⟩⟩, ⟨.polynomial 85, [81, 19, 43], ⟨158, true, (87819/200000)⟩⟩, ⟨.polynomial 86, [80, 18, 53], ⟨569, true, (155671/500000)⟩⟩, ⟨.polynomial 87, [21, 19, 10], ⟨589, true, (391047/1000000)⟩⟩, ⟨.polynomial 39, [1, 69], ⟨469, true, (167209/1000000)⟩⟩, ⟨.polynomial 41, [44], ⟨13, true, (19603/40000)⟩⟩, ⟨.polynomial 42, [6], ⟨134, false, (330847/500000)⟩⟩, ⟨.polynomial 43, [24], ⟨135, false, (848439/1000000)⟩⟩]
def state61 : List Endpoint := [⟨135, false, (848439/1000000)⟩, ⟨134, false, (330847/500000)⟩, ⟨13, true, (19603/40000)⟩, ⟨469, true, (167209/1000000)⟩, ⟨589, true, (391047/1000000)⟩, ⟨569, true, (155671/500000)⟩, ⟨158, true, (87819/200000)⟩, ⟨459, true, (290709/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [70, 93, 60, 34, 100, 23, 85], ⟨169, true, (53917/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [83, 4, 18, 103, 38, 97, 44], ⟨368, true, (117377/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [83, 90, 58, 103, 38, 76, 25], ⟨379, false, (446291/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [84, 91, 59, 104, 15, 11], ⟨457, true, (10301/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [85, 92, 60, 105, 35, 95, 34], ⟨478, true, (128659/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [86, 93, 61, 106, 16, 11], ⟨578, true, (130351/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [86, 58, 25, 24, 113, 51, 105], ⟨236, true, (38361/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [86, 31, 23, 108, 111, 32, 75], ⟨347, true, (211029/1000000)⟩⟩]
def state62 : List Endpoint := [⟨347, true, (211029/1000000)⟩, ⟨236, true, (38361/250000)⟩, ⟨578, true, (130351/1000000)⟩, ⟨478, true, (128659/1000000)⟩, ⟨457, true, (10301/100000)⟩, ⟨379, false, (446291/1000000)⟩, ⟨368, true, (117377/1000000)⟩, ⟨169, true, (53917/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨347, true, (211029/1000000)⟩, ⟨236, true, (38361/250000)⟩, ⟨578, true, (130351/1000000)⟩, ⟨478, true, (128659/1000000)⟩, ⟨457, true, (10301/100000)⟩, ⟨379, false, (446291/1000000)⟩, ⟨368, true, (117377/1000000)⟩, ⟨169, true, (53917/500000)⟩, ⟨135, false, (848439/1000000)⟩, ⟨134, false, (330847/500000)⟩, ⟨13, true, (19603/40000)⟩, ⟨469, true, (167209/1000000)⟩, ⟨589, true, (391047/1000000)⟩, ⟨158, true, (87819/200000)⟩, ⟨459, true, (290709/1000000)⟩, ⟨137, true, (361161/1000000)⟩, ⟨349, false, (384337/500000)⟩, ⟨45, true, (196361/500000)⟩, ⟨37, true, (106937/250000)⟩, ⟨35, true, (53603/100000)⟩, ⟨79, true, (145491/500000)⟩, ⟨69, true, (299079/1000000)⟩, ⟨56, true, (14021/100000)⟩, ⟨68, true, (159607/1000000)⟩, ⟨147, true, (142683/1000000)⟩, ⟨189, true, (35857/250000)⟩, ⟨139, true, (42133/250000)⟩, ⟨579, true, (47543/500000)⟩, ⟨345, true, (151561/1000000)⟩, ⟨489, true, (887/4000)⟩, ⟨148, true, (29257/125000)⟩, ⟨136, true, (125863/1000000)⟩, ⟨358, true, (71607/500000)⟩, ⟨39, true, (25101/50000)⟩, ⟨156, true, (164149/500000)⟩, ⟨379, true, (38657/125000)⟩, ⟨15, true, (19603/40000)⟩, ⟨356, true, (18043/100000)⟩, ⟨346, true, (8443/62500)⟩, ⟨27, true, (127237/1000000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (10941370051/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 37, 38, 40, 41, 44, 48, 52, 55, 62, 63, 66, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [51, 27, 20, 73, 19, 66], ⟨357, true, (175019/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [51, 57, 22, 24, 18, 64, 15], ⟨456, true, (40201/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [51, 39, 72, 3, 41, 20, 75], ⟨67, true, (142547/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [12, 65, 34, 41, 38, 64, 60], ⟨679, true, (61697/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,2, false⟩, [12, 64, 19, 3, 82, 81, 80], ⟨27, true, (127339/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [13, 65, 20, 4, 71, 64], ⟨579, true, (19051/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [52, 0, 41, 5, 16, 42, 78], ⟨17, true, (306311/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [12, 3, 71, 72, 25, 40], ⟨36, true, (48437/250000)⟩⟩]
def state63 : List Endpoint := [⟨36, true, (48437/250000)⟩, ⟨17, true, (306311/1000000)⟩, ⟨579, true, (19051/200000)⟩, ⟨27, true, (127339/1000000)⟩, ⟨679, true, (61697/500000)⟩, ⟨67, true, (142547/1000000)⟩, ⟨456, true, (40201/250000)⟩, ⟨357, true, (175019/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [13, 4, 72, 73, 8, 48], ⟨346, true, (135521/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [14, 5, 73, 74, 8, 75], ⟨356, true, (181089/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [15, 6, 74, 75, 78, 13, 39], ⟨468, true, (6363/50000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,8, true⟩, [16, 7, 75, 76, 43, 13, 23], ⟨568, true, (23529/125000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [57, 6, 73, 16, 74, 46, 19], ⟨167, true, (4451/31250)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [58, 7, 74, 17, 43, 26, 38], ⟨178, true, (219717/1000000)⟩⟩, ⟨.polynomial 97, [6, 11, 79], ⟨37, true, (85859/200000)⟩⟩, ⟨.polynomial 45, [89, 37, 13], ⟨45, true, (197007/500000)⟩⟩]
def state64 : List Endpoint := [⟨45, true, (197007/500000)⟩, ⟨37, true, (85859/200000)⟩, ⟨178, true, (219717/1000000)⟩, ⟨167, true, (4451/31250)⟩, ⟨568, true, (23529/125000)⟩, ⟨468, true, (6363/50000)⟩, ⟨356, true, (181089/1000000)⟩, ⟨346, true, (135521/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 47, [90, 37, 27], ⟨49, true, (69911/125000)⟩⟩, ⟨.polynomial 48, [90, 10, 77], ⟨15, true, (492311/1000000)⟩⟩, ⟨.polynomial 88, [40, 41, 6], ⟨58, true, (488049/1000000)⟩⟩, ⟨.polynomial 50, [20, 89, 9], ⟨235, true, (427533/1000000)⟩⟩, ⟨.polynomial 55, [85, 84, 16], ⟨379, true, (154697/500000)⟩⟩, ⟨.polynomial 56, [27, 85, 77], ⟨389, true, (303377/1000000)⟩⟩, ⟨.polynomial 89, [26, 46, 82], ⟨145, true, (338693/1000000)⟩⟩, ⟨.polynomial 57, [27, 84, 17], ⟨459, true, (58253/200000)⟩⟩]
def state65 : List Endpoint := [⟨459, true, (58253/200000)⟩, ⟨145, true, (338693/1000000)⟩, ⟨389, true, (303377/1000000)⟩, ⟨379, true, (154697/500000)⟩, ⟨235, true, (427533/1000000)⟩, ⟨58, true, (488049/1000000)⟩, ⟨15, true, (492311/1000000)⟩, ⟨49, true, (69911/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨459, true, (58253/200000)⟩, ⟨145, true, (338693/1000000)⟩, ⟨389, true, (303377/1000000)⟩, ⟨379, true, (154697/500000)⟩, ⟨235, true, (427533/1000000)⟩, ⟨58, true, (488049/1000000)⟩, ⟨15, true, (492311/1000000)⟩, ⟨49, true, (69911/125000)⟩, ⟨45, true, (197007/500000)⟩, ⟨37, true, (85859/200000)⟩, ⟨178, true, (219717/1000000)⟩, ⟨167, true, (4451/31250)⟩, ⟨568, true, (23529/125000)⟩, ⟨468, true, (6363/50000)⟩, ⟨356, true, (181089/1000000)⟩, ⟨346, true, (135521/1000000)⟩, ⟨17, true, (306311/1000000)⟩, ⟨579, true, (19051/200000)⟩, ⟨27, true, (127339/1000000)⟩, ⟨679, true, (61697/500000)⟩, ⟨67, true, (142547/1000000)⟩, ⟨456, true, (40201/250000)⟩, ⟨578, true, (130351/1000000)⟩, ⟨379, false, (446291/1000000)⟩, ⟨169, true, (53917/500000)⟩, ⟨135, false, (848439/1000000)⟩, ⟨134, false, (330847/500000)⟩, ⟨13, true, (19603/40000)⟩, ⟨349, false, (384337/500000)⟩, ⟨35, true, (53603/100000)⟩, ⟨139, true, (42133/250000)⟩, ⟨345, true, (151561/1000000)⟩, ⟨39, true, (25101/50000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 26, 29, 31, 32, 33, 34, 40, 43, 50, 52, 57, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 58, [53, 51, 11], ⟨156, true, (20527/62500)⟩⟩, ⟨.polynomial 90, [54, 23, 11], ⟨158, true, (110767/250000)⟩⟩, ⟨.polynomial 59, [53, 19, 21], ⟨569, true, (311649/1000000)⟩⟩, ⟨.polynomial 102, [73, 5, 35, 67, 43], ⟨38, true, (6217/62500)⟩⟩, ⟨.polynomial 60, [33, 34, 31, 63, 29], ⟨39, true, (507343/1000000)⟩⟩, ⟨.polynomial 91, [32, 7, 1, 35, 53], ⟨138, true, (199853/1000000)⟩⟩, ⟨.polynomial 98, [15, 63, 1, 64, 29], ⟨36, true, (9759/50000)⟩⟩, ⟨.polynomial 4, [38, 9, 68, 66, 35], ⟨358, true, (71891/500000)⟩⟩]
def state66 : List Endpoint := [⟨358, true, (71891/500000)⟩, ⟨36, true, (9759/50000)⟩, ⟨138, true, (199853/1000000)⟩, ⟨39, true, (507343/1000000)⟩, ⟨38, true, (6217/62500)⟩, ⟨569, true, (311649/1000000)⟩, ⟨158, true, (110767/250000)⟩, ⟨156, true, (20527/62500)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 7, [68, 65, 22, 38, 47], ⟨136, true, (25249/200000)⟩⟩, ⟨.polynomial 62, [77, 65, 17, 70, 45], ⟨48, true, (8229/40000)⟩⟩, ⟨.polynomial 64, [72, 66, 71, 11, 46], ⟨148, true, (5867/25000)⟩⟩, ⟨.polynomial 65, [72, 11, 44, 67, 47], ⟨489, true, (222039/1000000)⟩⟩, ⟨.polynomial 10, [41, 29, 78, 71, 56], ⟨357, true, (43789/250000)⟩⟩, ⟨.polynomial 92, [21, 66, 79, 14, 59], ⟨457, true, (51623/500000)⟩⟩, ⟨.polynomial 93, [80, 12, 19, 67, 60], ⟨578, true, (32801/250000)⟩⟩, ⟨.polynomial 11, [7, 15, 74, 71, 52], ⟨345, true, (18999/125000)⟩⟩]
def state67 : List Endpoint := [⟨345, true, (18999/125000)⟩, ⟨578, true, (32801/250000)⟩, ⟨457, true, (51623/500000)⟩, ⟨357, true, (43789/250000)⟩, ⟨489, true, (222039/1000000)⟩, ⟨148, true, (5867/25000)⟩, ⟨48, true, (8229/40000)⟩, ⟨136, true, (25249/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 68, [3, 68, 75, 69, 41], ⟨579, true, (9527/100000)⟩⟩, ⟨.polynomial 13, [12, 69, 82, 76, 61], ⟨139, true, (84641/500000)⟩⟩, ⟨.polynomial 99, [25, 68, 83, 72, 52], ⟨149, true, (65811/500000)⟩⟩, ⟨.polynomial 100, [69, 27, 73, 25, 0, 85, 63], ⟨147, true, (1793/12500)⟩⟩, ⟨.polynomial 95, [87, 14, 33, 47, 10, 11, 46], ⟨68, true, (20199/125000)⟩⟩, ⟨.polynomial 96, [91, 20, 48, 84, 90, 35, 62], ⟨56, true, (70427/500000)⟩⟩, ⟨.polynomial 76, [51, 46, 28, 79, 49, 19, 47], ⟨69, true, (151053/500000)⟩⟩, ⟨.polynomial 25, [52, 73, 29, 26, 50, 6, 48], ⟨79, true, (293313/1000000)⟩⟩]
def state68 : List Endpoint := [⟨79, true, (293313/1000000)⟩, ⟨69, true, (151053/500000)⟩, ⟨56, true, (70427/500000)⟩, ⟨68, true, (20199/125000)⟩, ⟨147, true, (1793/12500)⟩, ⟨149, true, (65811/500000)⟩, ⟨139, true, (84641/500000)⟩, ⟨579, true, (9527/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 77, [80, 27, 16, 78, 85, 7, 60], ⟨789, true, (41671/250000)⟩⟩, ⟨.polynomial 103, [20, 69, 84], ⟨35, true, (541353/1000000)⟩⟩, ⟨.polynomial 78, [19, 46, 84], ⟨37, true, (430727/1000000)⟩⟩, ⟨.polynomial 79, [94, 5, 48], ⟨45, true, (197329/500000)⟩⟩, ⟨.polynomial 80, [6, 7, 40], ⟨58, true, (245339/500000)⟩⟩, ⟨.polynomial 83, [65, 68, 29], ⟨349, false, (191931/250000)⟩⟩, ⟨.polynomial 33, [21, 88, 41], ⟨137, true, (361677/1000000)⟩⟩, ⟨.polynomial 34, [17, 11, 84], ⟨145, true, (169843/500000)⟩⟩]
def state69 : List Endpoint := [⟨145, true, (169843/500000)⟩, ⟨137, true, (361677/1000000)⟩, ⟨349, false, (191931/250000)⟩, ⟨58, true, (245339/500000)⟩, ⟨45, true, (197329/500000)⟩, ⟨37, true, (430727/1000000)⟩, ⟨35, true, (541353/1000000)⟩, ⟨789, true, (41671/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 84, [18, 86, 15], ⟨459, true, (72879/250000)⟩⟩, ⟨.polynomial 85, [86, 18, 43], ⟨158, true, (443921/1000000)⟩⟩, ⟨.polynomial 86, [85, 17, 53], ⟨569, true, (19479/62500)⟩⟩, ⟨.polynomial 87, [20, 18, 10], ⟨589, true, (196579/500000)⟩⟩, ⟨.polynomial 39, [1, 74], ⟨469, true, (83691/500000)⟩⟩, ⟨.polynomial 41, [43], ⟨13, true, (492311/1000000)⟩⟩, ⟨.polynomial 42, [6], ⟨134, false, (330157/500000)⟩⟩, ⟨.polynomial 43, [23], ⟨135, false, (106001/125000)⟩⟩]
def state70 : List Endpoint := [⟨135, false, (106001/125000)⟩, ⟨134, false, (330157/500000)⟩, ⟨13, true, (492311/1000000)⟩, ⟨469, true, (83691/500000)⟩, ⟨589, true, (196579/500000)⟩, ⟨569, true, (19479/62500)⟩, ⟨158, true, (443921/1000000)⟩, ⟨459, true, (72879/250000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨135, false, (106001/125000)⟩, ⟨134, false, (330157/500000)⟩, ⟨13, true, (492311/1000000)⟩, ⟨469, true, (83691/500000)⟩, ⟨589, true, (196579/500000)⟩, ⟨158, true, (443921/1000000)⟩, ⟨459, true, (72879/250000)⟩, ⟨145, true, (169843/500000)⟩, ⟨137, true, (361677/1000000)⟩, ⟨349, false, (191931/250000)⟩, ⟨58, true, (245339/500000)⟩, ⟨45, true, (197329/500000)⟩, ⟨37, true, (430727/1000000)⟩, ⟨35, true, (541353/1000000)⟩, ⟨79, true, (293313/1000000)⟩, ⟨69, true, (151053/500000)⟩, ⟨56, true, (70427/500000)⟩, ⟨68, true, (20199/125000)⟩, ⟨147, true, (1793/12500)⟩, ⟨139, true, (84641/500000)⟩, ⟨579, true, (9527/100000)⟩, ⟨345, true, (18999/125000)⟩, ⟨489, true, (222039/1000000)⟩, ⟨148, true, (5867/25000)⟩, ⟨48, true, (8229/40000)⟩, ⟨136, true, (25249/200000)⟩, ⟨358, true, (71891/500000)⟩, ⟨36, true, (9759/50000)⟩, ⟨39, true, (507343/1000000)⟩, ⟨38, true, (6217/62500)⟩, ⟨156, true, (20527/62500)⟩, ⟨389, true, (303377/1000000)⟩, ⟨379, true, (154697/500000)⟩, ⟨235, true, (427533/1000000)⟩, ⟨15, true, (492311/1000000)⟩, ⟨568, true, (23529/125000)⟩, ⟨356, true, (181089/1000000)⟩, ⟨346, true, (135521/1000000)⟩, ⟨17, true, (306311/1000000)⟩, ⟨27, true, (127339/1000000)⟩, ⟨67, true, (142547/1000000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 28, 29, 30, 31, 32, 33, 35, 36, 39, 42, 43, 44, 46, 52, 54, 55, 56, 58, 60, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [43, 66, 40, 27, 73, 19, 58], ⟨169, true, (2161/20000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [56, 4, 16, 76, 30, 70, 32], ⟨368, true, (117601/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [56, 63, 40, 76, 30, 49, 21], ⟨379, false, (89087/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [57, 64, 41, 77, 14, 10], ⟨457, true, (103477/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [58, 65, 42, 78, 28, 68, 27], ⟨478, true, (8053/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [59, 66, 43, 79, 15, 10], ⟨578, true, (26339/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [59, 41, 23, 22, 84, 39, 78], ⟨236, true, (6187/40000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,4, false⟩, [59, 27, 21, 81, 83, 28, 48], ⟨347, true, (105687/500000)⟩⟩]
def state71 : List Endpoint := [⟨347, true, (105687/500000)⟩, ⟨236, true, (6187/40000)⟩, ⟨578, true, (26339/200000)⟩, ⟨478, true, (8053/62500)⟩, ⟨457, true, (103477/1000000)⟩, ⟨379, false, (89087/200000)⟩, ⟨368, true, (117601/1000000)⟩, ⟨169, true, (2161/20000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [60, 28, 22, 82, 21, 75], ⟨357, true, (175937/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [60, 66, 24, 26, 20, 73, 15], ⟨456, true, (80803/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 0,7, true⟩, [60, 46, 81, 3, 49, 22, 84], ⟨67, true, (14297/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [12, 74, 36, 48, 43, 73, 69], ⟨679, true, (123477/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [12, 73, 20, 3, 79, 72], ⟨579, true, (23851/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [60, 0, 45, 4, 15, 47, 86], ⟨17, true, (61533/200000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 0,3, false⟩, [11, 2, 79, 80, 26, 42], ⟨36, true, (97927/500000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 3,4, false⟩, [12, 3, 80, 81, 7, 56], ⟨346, true, (135853/1000000)⟩⟩]
def state72 : List Endpoint := [⟨346, true, (135853/1000000)⟩, ⟨36, true, (97927/500000)⟩, ⟨17, true, (61533/200000)⟩, ⟨579, true, (23851/250000)⟩, ⟨679, true, (123477/1000000)⟩, ⟨67, true, (14297/100000)⟩, ⟨456, true, (80803/500000)⟩, ⟨357, true, (175937/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [13, 4, 81, 82, 7, 83], ⟨356, true, (181629/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [14, 5, 82, 83, 86, 12, 39], ⟨468, true, (5097/40000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 5,8, true⟩, [15, 6, 83, 84, 44, 12, 22], ⟨568, true, (37927/200000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [65, 6, 81, 15, 82, 49, 18], ⟨167, true, (142521/1000000)⟩⟩, ⟨.polynomial 97, [5, 9, 86], ⟨37, true, (26989/62500)⟩⟩, ⟨.polynomial 45, [96, 37, 11], ⟨45, true, (19773/50000)⟩⟩, ⟨.polynomial 47, [97, 37, 25], ⟨49, true, (70311/125000)⟩⟩, ⟨.polynomial 48, [97, 9, 84], ⟨15, true, (98733/200000)⟩⟩]
def state73 : List Endpoint := [⟨15, true, (98733/200000)⟩, ⟨49, true, (70311/125000)⟩, ⟨45, true, (19773/50000)⟩, ⟨37, true, (26989/62500)⟩, ⟨167, true, (142521/1000000)⟩, ⟨568, true, (37927/200000)⟩, ⟨468, true, (5097/40000)⟩, ⟨356, true, (181629/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨15, true, (98733/200000)⟩, ⟨49, true, (70311/125000)⟩, ⟨45, true, (19773/50000)⟩, ⟨37, true, (26989/62500)⟩, ⟨167, true, (142521/1000000)⟩, ⟨568, true, (37927/200000)⟩, ⟨468, true, (5097/40000)⟩, ⟨356, true, (181629/1000000)⟩, ⟨346, true, (135853/1000000)⟩, ⟨17, true, (61533/200000)⟩, ⟨579, true, (23851/250000)⟩, ⟨679, true, (123477/1000000)⟩, ⟨67, true, (14297/100000)⟩, ⟨456, true, (80803/500000)⟩, ⟨236, true, (6187/40000)⟩, ⟨457, true, (103477/1000000)⟩, ⟨379, false, (89087/200000)⟩, ⟨368, true, (117601/1000000)⟩, ⟨169, true, (2161/20000)⟩, ⟨135, false, (106001/125000)⟩, ⟨134, false, (330157/500000)⟩, ⟨13, true, (492311/1000000)⟩, ⟨349, false, (191931/250000)⟩, ⟨35, true, (541353/1000000)⟩, ⟨147, true, (1793/12500)⟩, ⟨139, true, (84641/500000)⟩, ⟨345, true, (18999/125000)⟩, ⟨39, true, (507343/1000000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨37, false, (722479/1000000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 17, 20, 21, 22, 23, 24, 25, 26, 33, 37, 42, 43, 45, 52, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 50, [14, 57, 7], ⟨235, true, (53663/125000)⟩⟩, ⟨.polynomial 55, [53, 52, 12], ⟨379, true, (309477/1000000)⟩⟩, ⟨.polynomial 56, [19, 53, 45], ⟨389, true, (303601/1000000)⟩⟩, ⟨.polynomial 89, [18, 27, 50], ⟨145, true, (339917/1000000)⟩⟩, ⟨.polynomial 57, [19, 52, 14], ⟨459, true, (291881/1000000)⟩⟩, ⟨.polynomial 58, [52, 50, 9], ⟨156, true, (328521/1000000)⟩⟩, ⟨.polynomial 59, [51, 16, 17], ⟨569, true, (311881/1000000)⟩⟩, ⟨.polynomial 102, [71, 4, 34, 65, 42], ⟨38, true, (50079/500000)⟩⟩]
def state74 : List Endpoint := [⟨38, true, (50079/500000)⟩, ⟨569, true, (311881/1000000)⟩, ⟨156, true, (328521/1000000)⟩, ⟨459, true, (291881/1000000)⟩, ⟨145, true, (339917/1000000)⟩, ⟨389, true, (303601/1000000)⟩, ⟨379, true, (309477/1000000)⟩, ⟨235, true, (53663/125000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 60, [31, 33, 29, 61, 27], ⟨39, true, (63871/125000)⟩⟩, ⟨.polynomial 91, [30, 6, 1, 34, 51], ⟨138, true, (50259/250000)⟩⟩, ⟨.polynomial 98, [13, 61, 1, 62, 26], ⟨36, true, (4921/25000)⟩⟩, ⟨.polynomial 4, [37, 8, 66, 64, 33], ⟨358, true, (5767/40000)⟩⟩, ⟨.polynomial 7, [66, 63, 19, 37, 46], ⟨136, true, (126547/1000000)⟩⟩, ⟨.polynomial 62, [75, 63, 15, 68, 44], ⟨48, true, (41233/200000)⟩⟩, ⟨.polynomial 64, [70, 64, 69, 10, 45], ⟨148, true, (58763/250000)⟩⟩, ⟨.polynomial 65, [70, 10, 43, 65, 46], ⟨489, true, (111113/500000)⟩⟩]
def state75 : List Endpoint := [⟨489, true, (111113/500000)⟩, ⟨148, true, (58763/250000)⟩, ⟨48, true, (41233/200000)⟩, ⟨136, true, (126547/1000000)⟩, ⟨358, true, (5767/40000)⟩, ⟨36, true, (4921/25000)⟩, ⟨138, true, (50259/250000)⟩, ⟨39, true, (63871/125000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 10, [39, 26, 76, 69, 54], ⟨357, true, (176047/1000000)⟩⟩, ⟨.polynomial 92, [19, 64, 77, 13, 57], ⟨457, true, (51811/500000)⟩⟩, ⟨.polynomial 11, [6, 13, 71, 68, 50], ⟨345, true, (76141/500000)⟩⟩, ⟨.polynomial 68, [2, 65, 72, 66, 38], ⟨579, true, (11927/125000)⟩⟩, ⟨.polynomial 13, [11, 66, 79, 73, 58], ⟨139, true, (169793/1000000)⟩⟩, ⟨.polynomial 99, [22, 65, 80, 69, 50], ⟨149, true, (33067/250000)⟩⟩, ⟨.polynomial 100, [66, 24, 70, 22, 0, 82, 60], ⟨147, true, (5757/40000)⟩⟩, ⟨.polynomial 95, [84, 13, 29, 44, 9, 10, 43], ⟨68, true, (162829/1000000)⟩⟩]
def state76 : List Endpoint := [⟨68, true, (162829/1000000)⟩, ⟨147, true, (5757/40000)⟩, ⟨149, true, (33067/250000)⟩, ⟨139, true, (169793/1000000)⟩, ⟨579, true, (11927/125000)⟩, ⟨345, true, (76141/500000)⟩, ⟨457, true, (51811/500000)⟩, ⟨357, true, (176047/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 96, [88, 18, 45, 81, 87, 31, 60], ⟨56, true, (70629/500000)⟩⟩, ⟨.polynomial 76, [48, 43, 25, 76, 46, 18, 44], ⟨69, true, (304179/1000000)⟩⟩, ⟨.polynomial 25, [49, 70, 26, 24, 47, 6, 45], ⟨79, true, (73731/250000)⟩⟩, ⟨.polynomial 103, [18, 65, 80], ⟨35, true, (272489/500000)⟩⟩, ⟨.polynomial 79, [89, 3, 41], ⟨45, true, (49483/125000)⟩⟩, ⟨.polynomial 33, [16, 81, 33], ⟨137, true, (90517/250000)⟩⟩, ⟨.polynomial 34, [12, 7, 77], ⟨145, true, (340547/1000000)⟩⟩, ⟨.polynomial 84, [13, 79, 11], ⟨459, true, (146019/500000)⟩⟩]
def state77 : List Endpoint := [⟨459, true, (146019/500000)⟩, ⟨145, true, (340547/1000000)⟩, ⟨137, true, (90517/250000)⟩, ⟨45, true, (49483/125000)⟩, ⟨35, true, (272489/500000)⟩, ⟨79, true, (73731/250000)⟩, ⟨69, true, (304179/1000000)⟩, ⟨56, true, (70629/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 86, [77, 12, 43], ⟨569, true, (311893/1000000)⟩⟩, ⟨.polynomial 39, [0, 66], ⟨469, true, (33501/200000)⟩⟩, ⟨.polynomial 41, [34], ⟨13, true, (98733/200000)⟩⟩, ⟨.polynomial 42, [4], ⟨134, false, (659453/1000000)⟩⟩, ⟨.polynomial 43, [17], ⟨135, false, (423859/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [67, 89, 49, 26, 96, 16, 81], ⟨169, true, (27049/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [79, 4, 12, 99, 30, 93, 35], ⟨368, true, (117763/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,9, false⟩, [79, 86, 48, 99, 30, 73, 18], ⟨379, false, (444853/1000000)⟩⟩]
def state78 : List Endpoint := [⟨379, false, (444853/1000000)⟩, ⟨368, true, (117763/1000000)⟩, ⟨169, true, (27049/250000)⟩, ⟨135, false, (423859/500000)⟩, ⟨134, false, (659453/1000000)⟩, ⟨13, true, (98733/200000)⟩, ⟨469, true, (33501/200000)⟩, ⟨569, true, (311893/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨379, false, (444853/1000000)⟩, ⟨368, true, (117763/1000000)⟩, ⟨169, true, (27049/250000)⟩, ⟨135, false, (423859/500000)⟩, ⟨134, false, (659453/1000000)⟩, ⟨13, true, (98733/200000)⟩, ⟨469, true, (33501/200000)⟩, ⟨459, true, (146019/500000)⟩, ⟨145, true, (340547/1000000)⟩, ⟨137, true, (90517/250000)⟩, ⟨45, true, (49483/125000)⟩, ⟨35, true, (272489/500000)⟩, ⟨79, true, (73731/250000)⟩, ⟨69, true, (304179/1000000)⟩, ⟨56, true, (70629/500000)⟩, ⟨68, true, (162829/1000000)⟩, ⟨147, true, (5757/40000)⟩, ⟨139, true, (169793/1000000)⟩, ⟨579, true, (11927/125000)⟩, ⟨345, true, (76141/500000)⟩, ⟨489, true, (111113/500000)⟩, ⟨148, true, (58763/250000)⟩, ⟨48, true, (41233/200000)⟩, ⟨136, true, (126547/1000000)⟩, ⟨39, true, (63871/125000)⟩, ⟨156, true, (328521/1000000)⟩, ⟨379, true, (309477/1000000)⟩, ⟨235, true, (53663/125000)⟩, ⟨15, true, (98733/200000)⟩, ⟨568, true, (37927/200000)⟩, ⟨346, true, (135853/1000000)⟩, ⟨17, true, (61533/200000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨459, false, (261514767/552200000)⟩, ⟨359, false, (189/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (13038303009/15750250000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 25, 26, 27, 31, 34, 38, 39, 40, 45, 48, 49, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [42, 48, 31, 61, 10, 8], ⟨457, true, (12971/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [43, 49, 32, 62, 23, 52, 22], ⟨478, true, (64481/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [43, 31, 17, 16, 67, 29, 61], ⟨236, true, (38869/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [43, 21, 15, 64, 14, 57], ⟨357, true, (176581/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 4,5, false⟩, [43, 48, 17, 19, 14, 55, 11], ⟨456, true, (162111/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 7,9, false⟩, [9, 55, 28, 35, 31, 54, 50], ⟨679, true, (15441/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [9, 54, 15, 2, 60, 53], ⟨579, true, (23877/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [44, 0, 33, 3, 12, 35, 67], ⟨17, true, (77123/250000)⟩⟩]
def state79 : List Endpoint := [⟨17, true, (77123/250000)⟩, ⟨579, true, (23877/250000)⟩, ⟨679, true, (15441/125000)⟩, ⟨456, true, (162111/1000000)⟩, ⟨357, true, (176581/1000000)⟩, ⟨236, true, (38869/250000)⟩, ⟨478, true, (64481/500000)⟩, ⟨457, true, (12971/125000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(3,7,9), 6, 3,5, false⟩, [8, 2, 60, 61, 4, 62], ⟨356, true, (182001/1000000)⟩⟩, ⟨.barycentric ⟨(3,7,9), 6, 4,8, true⟩, [9, 3, 61, 62, 65, 7, 29], ⟨468, true, (127533/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [46, 3, 59, 9, 60, 35, 12], ⟨167, true, (142579/1000000)⟩⟩, ⟨.polynomial 45, [73, 25, 6], ⟨45, true, (396369/1000000)⟩⟩, ⟨.polynomial 47, [74, 25, 18], ⟨49, true, (141171/250000)⟩⟩, ⟨.polynomial 48, [74, 5, 61], ⟨15, true, (123623/250000)⟩⟩, ⟨.polynomial 50, [11, 72, 5], ⟨235, true, (430477/1000000)⟩⟩, ⟨.polynomial 55, [68, 67, 9], ⟨379, true, (38691/125000)⟩⟩]
def state80 : List Endpoint := [⟨379, true, (38691/125000)⟩, ⟨235, true, (430477/1000000)⟩, ⟨15, true, (123623/250000)⟩, ⟨49, true, (141171/250000)⟩, ⟨45, true, (396369/1000000)⟩, ⟨167, true, (142579/1000000)⟩, ⟨468, true, (127533/1000000)⟩, ⟨356, true, (182001/1000000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 56, [17, 68, 60], ⟨389, true, (303763/1000000)⟩⟩, ⟨.polynomial 89, [16, 33, 65], ⟨145, true, (340693/1000000)⟩⟩, ⟨.polynomial 57, [17, 67, 11], ⟨459, true, (73069/250000)⟩⟩, ⟨.polynomial 59, [65, 12, 13], ⟨569, true, (78009/250000)⟩⟩, ⟨.polynomial 102, [85, 3, 44, 79, 58], ⟨38, true, (161/1600)⟩⟩, ⟨.polynomial 60, [32, 38, 26, 75, 24], ⟨39, true, (513303/1000000)⟩⟩, ⟨.polynomial 91, [27, 5, 1, 39, 65], ⟨138, true, (201787/1000000)⟩⟩, ⟨.polynomial 104, [42, 0, 79, 78, 27], ⟨358, true, (144469/1000000)⟩⟩]
def state81 : List Endpoint := [⟨358, true, (144469/1000000)⟩, ⟨138, true, (201787/1000000)⟩, ⟨39, true, (513303/1000000)⟩, ⟨38, true, (161/1600)⟩, ⟨569, true, (78009/250000)⟩, ⟨459, true, (73069/250000)⟩, ⟨145, true, (340693/1000000)⟩, ⟨389, true, (303763/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨358, true, (144469/1000000)⟩, ⟨138, true, (201787/1000000)⟩, ⟨39, true, (513303/1000000)⟩, ⟨569, true, (78009/250000)⟩, ⟨459, true, (73069/250000)⟩, ⟨145, true, (340693/1000000)⟩, ⟨389, true, (303763/1000000)⟩, ⟨379, true, (38691/125000)⟩, ⟨235, true, (430477/1000000)⟩, ⟨15, true, (123623/250000)⟩, ⟨49, true, (141171/250000)⟩, ⟨45, true, (396369/1000000)⟩, ⟨167, true, (142579/1000000)⟩, ⟨468, true, (127533/1000000)⟩, ⟨356, true, (182001/1000000)⟩, ⟨579, true, (23877/250000)⟩, ⟨679, true, (15441/125000)⟩, ⟨169, true, (27049/250000)⟩, ⟨135, false, (423859/500000)⟩, ⟨134, false, (659453/1000000)⟩, ⟨13, true, (98733/200000)⟩, ⟨469, true, (33501/200000)⟩, ⟨35, true, (272489/500000)⟩, ⟨139, true, (169793/1000000)⟩, ⟨349, true, (87863/200000)⟩, ⟨79, false, (92177/200000)⟩, ⟨345, false, (153/500)⟩, ⟨589, false, (8822286327/12600200000)⟩, ⟨359, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨135, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27200919/62750000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (3905302593403/13805000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 26, 27, 28, 29, 30, 35, 41, 56, 57, 58, 59, 61, 64, 66, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 7, [41, 38, 14, 23, 28], ⟨136, true, (63377/500000)⟩⟩, ⟨.polynomial 62, [50, 38, 12, 43, 27], ⟨48, true, (206441/1000000)⟩⟩, ⟨.polynomial 64, [45, 39, 44, 7, 28], ⟨148, true, (29411/125000)⟩⟩, ⟨.polynomial 65, [45, 7, 27, 40, 29], ⟨489, true, (111173/500000)⟩⟩, ⟨.polynomial 10, [26, 19, 51, 44, 33], ⟨357, true, (11041/62500)⟩⟩, ⟨.polynomial 92, [16, 40, 52, 10, 35], ⟨457, true, (5193/50000)⟩⟩, ⟨.polynomial 11, [6, 10, 46, 43, 33], ⟨345, true, (76243/500000)⟩⟩, ⟨.polynomial 68, [2, 41, 47, 42, 25], ⟨579, true, (23879/250000)⟩⟩]
def state82 : List Endpoint := [⟨579, true, (23879/250000)⟩, ⟨345, true, (76243/500000)⟩, ⟨457, true, (5193/50000)⟩, ⟨357, true, (11041/62500)⟩, ⟨489, true, (111173/500000)⟩, ⟨148, true, (29411/125000)⟩, ⟨48, true, (206441/1000000)⟩, ⟨136, true, (63377/500000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 13, [10, 42, 54, 48, 37], ⟨139, true, (85061/500000)⟩⟩, ⟨.polynomial 99, [19, 41, 55, 45, 34], ⟨149, true, (132711/1000000)⟩⟩, ⟨.polynomial 100, [42, 21, 46, 19, 0, 57, 39], ⟨147, true, (18029/125000)⟩⟩, ⟨.polynomial 95, [59, 12, 24, 31, 9, 10, 30], ⟨68, true, (20451/125000)⟩⟩, ⟨.polynomial 76, [34, 29, 21, 50, 32, 15, 30], ⟨69, true, (152759/500000)⟩⟩, ⟨.polynomial 25, [35, 45, 22, 20, 33, 5, 31], ⟨79, true, (59193/200000)⟩⟩, ⟨.polynomial 103, [16, 43, 54], ⟨35, true, (547313/1000000)⟩⟩, ⟨.polynomial 105, [63, 2, 36], ⟨49, true, (566023/1000000)⟩⟩]
def state83 : List Endpoint := [⟨49, true, (566023/1000000)⟩, ⟨35, true, (547313/1000000)⟩, ⟨79, true, (59193/200000)⟩, ⟨69, true, (152759/500000)⟩, ⟨68, true, (20451/125000)⟩, ⟨147, true, (18029/125000)⟩, ⟨149, true, (132711/1000000)⟩, ⟨139, true, (85061/500000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 28, [63, 2, 8], ⟨59, true, (484481/1000000)⟩⟩, ⟨.polynomial 81, [5, 4, 48], ⟨89, true, (281063/500000)⟩⟩, ⟨.polynomial 33, [17, 57, 30], ⟨137, true, (362333/1000000)⟩⟩, ⟨.polynomial 34, [13, 8, 54], ⟨145, true, (85273/250000)⟩⟩, ⟨.polynomial 84, [14, 56, 12], ⟨459, true, (36547/125000)⟩⟩, ⟨.polynomial 86, [54, 13, 37], ⟨569, true, (78011/250000)⟩⟩, ⟨.polynomial 41, [31], ⟨13, true, (123623/250000)⟩⟩, ⟨.polynomial 42, [3], ⟨134, false, (164727/250000)⟩⟩]
def state84 : List Endpoint := [⟨134, false, (164727/250000)⟩, ⟨13, true, (123623/250000)⟩, ⟨569, true, (78011/250000)⟩, ⟨459, true, (36547/125000)⟩, ⟨145, true, (85273/250000)⟩, ⟨137, true, (362333/1000000)⟩, ⟨89, true, (281063/500000)⟩, ⟨59, true, (484481/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨134, false, (164727/250000)⟩, ⟨13, true, (123623/250000)⟩, ⟨569, true, (78011/250000)⟩, ⟨459, true, (36547/125000)⟩, ⟨145, true, (85273/250000)⟩, ⟨137, true, (362333/1000000)⟩, ⟨89, true, (281063/500000)⟩, ⟨59, true, (484481/1000000)⟩, ⟨49, true, (566023/1000000)⟩, ⟨35, true, (547313/1000000)⟩, ⟨79, true, (59193/200000)⟩, ⟨147, true, (18029/125000)⟩, ⟨139, true, (85061/500000)⟩, ⟨579, true, (23879/250000)⟩, ⟨345, true, (76243/500000)⟩, ⟨489, true, (111173/500000)⟩, ⟨148, true, (29411/125000)⟩, ⟨389, true, (303763/1000000)⟩, ⟨379, true, (38691/125000)⟩, ⟨235, true, (430477/1000000)⟩, ⟨15, true, (123623/250000)⟩, ⟨356, true, (182001/1000000)⟩, ⟨359, false, (189/251)⟩, ⟨59, false, (41580/63001)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨359, true, (347/500)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 20, 21, 30, 31, 32, 33, 38, 52, 53, 56, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 74, 75] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 43, [14], ⟨135, false, (423757/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 3,5, false⟩, [24, 14, 11, 37, 10, 32], ⟨357, true, (177001/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [1, 28, 7, 0, 33, 27], ⟨579, true, (95577/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 6, 0,1, true⟩, [25, 5, 32, 24, 4, 23, 38], ⟨16, true, (38621/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,1, true⟩, [26, 1, 22, 2, 5, 24, 39], ⟨17, true, (309001/1000000)⟩⟩]
def state85 : List Endpoint := [⟨17, true, (309001/1000000)⟩, ⟨16, true, (38621/125000)⟩, ⟨579, true, (95577/1000000)⟩, ⟨357, true, (177001/1000000)⟩, ⟨135, false, (423757/500000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-123623/250000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-281063/500000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-566023/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-484481/1000000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[1]), ((-430477/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((164727/250000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor9 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-111173/500000),[])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-29411/125000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((88453/125000),[]), (1,[3, 12])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-78011/250000),[])]
def factor14 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-38621/125000),[])]
def factor15 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-95577/1000000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-309001/1000000),[])]
def factor18 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-362333/1000000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-18029/125000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-59193/200000),[])]
def factor27 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-38691/125000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (3,8,5,9) [6, 7] false
end CoordinateRelation35
def factor35 : Polynomial := [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (1,[4, 13]), (-1,[2, 13]), (-1,[12]), ((-93/125),[])]
namespace CoordinateRelation36
def terms : SignedPoly := earSupportTerms (3,8,4,5,1) true (35628961/25000000)
end CoordinateRelation36
def factor36 : Polynomial := [((423757/500000),[2, 11]), ((-14441111/25000000),[5, 10]), ((14441111/25000000),[2, 5]), ((-35628961/25000000),[4, 11]), ((35628961/25000000),[10]), ((-35628961/25000000),[2])]
namespace CoordinateRelation37
def terms : SignedPoly := earSupportTerms (4,7,9,1,3) true (26122321/25000000)
end CoordinateRelation37
def factor37 : Polynomial := [((164727/250000),[9]), ((9649621/25000000),[2, 9]), ((-164727/250000),[3, 8]), ((-9649621/25000000),[2, 3]), ((26122321/25000000),[5, 8]), ((-26122321/25000000),[5])]
def factor38 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11]), ((-303763/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (123623/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((123623/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (281063/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((281063/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (566023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((566023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (484481/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((484481/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (430477/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((430477/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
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
  · have he := hb (⟨134, false, (164727/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((164727/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (111173/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((111173/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (29411/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((29411/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (36547/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((36547/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (78011/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((78011/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (38621/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((38621/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (95577/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((95577/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (309001/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((309001/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (362333/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((362333/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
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
  · have he := hb (⟨147, true, (18029/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((18029/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (59193/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((59193/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (38691/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((38691/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,8,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 1 true (3049/10000) (3049/10000) (73/125) (35628961/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,1) true (73/125) (85273/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨145, true, (85273/250000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.terms) hs (by decide +kernel) hr
    have hU := hb (⟨135, false, (423757/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,1)) ≤ (((423757/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,1,8)) :=
      Bracket.read_sound (b := (3,1,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor36
    norm_num [CoordinateRelation36.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 4 7 9 1 3 true (3049/10000) (3049/10000) (1031/2500) (26122321/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (4,7,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨479, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (7,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨179, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (9,1,3) true (1031/2500) (85061/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨139, true, (85061/500000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.terms) hs (by decide +kernel) hr
    have hU := hb (⟨134, false, (164727/250000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((164727/250000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (3,4,7)) :=
      Bracket.read_sound (b := (3,4,7)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (3,4,7)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor37
    norm_num [CoordinateRelation37.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨389, true, (303763/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)
    change (((303763/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,8,9)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((26709/200000),(132419/500000)), ((126837/1000000),(71069/250000)), ((50171/62500),(815439/1000000)), ((605323/1000000),(32079/50000)), ((820837/1000000),(164303/200000)), ((735471/1000000),(216691/250000)), ((447427/1000000),(345347/500000)), ((42497/125000),(585593/1000000)), ((94323/200000),(157983/250000)), ((359047/500000),(430771/500000)), ((123687/125000),1), ((78783/500000),(173107/1000000)), ((126837/1000000),(25503/200000)), ((14793/15625),1)]

def box0 : Box := [((31/251),(78081/250000)), ((31/251),(103927/200000)), ((328353/500000),(220/251)), ((23343/55000),(220/251)), ((338127/500000),(220/251)), ((171919/250000),(220/251)), ((251327/1000000),(693863/1000000)), ((292127/1000000),(629477/1000000)), ((37733/200000),(161721/250000)), ((543329/1000000),(220/251)), ((702049/1000000),1), ((31/251),(31657/55000)), ((31/251),(161873/500000)), ((9997/12500),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(78081/250000)⟩, ⟨0,2,true,(328353/500000)⟩, ⟨0,5,true,(171919/250000)⟩, ⟨1,13,true,(685631/1000000)⟩, ⟨2,13,true,(726693/1000000)⟩, ⟨3,4,true,(338127/500000)⟩, ⟨3,12,false,(161873/500000)⟩, ⟨3,13,true,(9997/12500)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(78081/250000)), ((31/251),(223009/500000)), ((328353/500000),(220/251)), ((23343/55000),(130971/200000)), ((50171/62500),(220/251)), ((171919/250000),(220/251)), ((251327/1000000),(693863/1000000)), ((292127/1000000),(629477/1000000)), ((37733/200000),(161721/250000)), ((543329/1000000),(220/251)), ((811183/1000000),1), ((31/251),(461417/1000000)), ((31/251),(36499/200000)), ((9997/12500),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(223009/500000)⟩, ⟨5,10,true,(811183/1000000)⟩, ⟨6,3,false,(130971/200000)⟩, ⟨7,4,true,(50171/62500)⟩, ⟨7,12,false,(36499/200000)⟩, ⟨8,11,false,(551373/1000000)⟩, ⟨9,11,false,(475531/1000000)⟩, ⟨10,11,false,(461417/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(78081/250000)), ((31/251),(223009/500000)), ((328353/500000),(220/251)), ((23343/55000),(161139/250000)), ((50171/62500),(220/251)), ((171919/250000),(220/251)), ((205161/500000),(693863/1000000)), ((292127/1000000),(585593/1000000)), ((205183/500000),(161721/250000)), ((140507/250000),(87307/100000)), ((811183/1000000),1), ((31/251),(461417/1000000)), ((31/251),(36499/200000)), ((837789/1000000),1)]
def cutGroup2 : List Cut := [⟨11,3,false,(161139/250000)⟩, ⟨12,13,true,(837789/1000000)⟩, ⟨13,7,false,(585593/1000000)⟩, ⟨14,6,true,(205161/500000)⟩, ⟨15,9,false,(87307/100000)⟩, ⟨16,8,true,(213423/1000000)⟩, ⟨17,8,true,(205183/500000)⟩, ⟨18,9,true,(140507/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(78081/250000)), ((31/251),(223009/500000)), ((328353/500000),(220/251)), ((23343/55000),(161139/250000)), ((50171/62500),(220/251)), ((171919/250000),(220/251)), ((447427/1000000),(345347/500000)), ((42497/125000),(585593/1000000)), ((419481/1000000),(157983/250000)), ((70411/100000),(430771/500000)), ((811183/1000000),1), ((31/251),(461417/1000000)), ((31/251),(36499/200000)), ((837789/1000000),1)]
def cutGroup3 : List Cut := [⟨19,9,false,(430771/500000)⟩, ⟨20,6,false,(345347/500000)⟩, ⟨21,9,true,(66161/100000)⟩, ⟨22,8,false,(157983/250000)⟩, ⟨23,7,true,(42497/125000)⟩, ⟨24,6,true,(447427/1000000)⟩, ⟨25,9,true,(70411/100000)⟩, ⟨26,8,true,(419481/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(78081/250000)), ((31/251),(223009/500000)), ((50171/62500),(164303/200000)), ((118991/200000),(161139/250000)), ((50171/62500),(164303/200000)), ((171919/250000),(216691/250000)), ((447427/1000000),(345347/500000)), ((42497/125000),(585593/1000000)), ((94323/200000),(157983/250000)), ((70411/100000),(430771/500000)), ((811183/1000000),1), ((31/251),(173107/1000000)), ((31281/250000),(36499/200000)), ((837789/1000000),1)]
def cutGroup4 : List Cut := [⟨27,8,true,(94323/200000)⟩, ⟨28,2,true,(50171/62500)⟩, ⟨29,2,false,(164303/200000)⟩, ⟨29,3,true,(118991/200000)⟩, ⟨29,11,false,(173107/1000000)⟩, ⟨30,4,false,(164303/200000)⟩, ⟨31,5,false,(216691/250000)⟩, ⟨32,12,true,(31281/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((26709/200000),(132419/500000)), ((126837/1000000),(422859/1000000)), ((50171/62500),(164303/200000)), ((118991/200000),(161139/250000)), ((50171/62500),(164303/200000)), ((171919/250000),(216691/250000)), ((447427/1000000),(345347/500000)), ((42497/125000),(585593/1000000)), ((94323/200000),(157983/250000)), ((359047/500000),(430771/500000)), ((858449/1000000),1), ((31/251),(173107/1000000)), ((31281/250000),(36499/200000)), ((837789/1000000),1)]
def cutGroup5 : List Cut := [⟨33,1,true,(31281/250000)⟩, ⟨34,1,false,(422859/1000000)⟩, ⟨35,10,true,(106583/125000)⟩, ⟨36,10,true,(858449/1000000)⟩, ⟨37,9,true,(359047/500000)⟩, ⟨38,0,true,(26709/200000)⟩, ⟨39,1,true,(126837/1000000)⟩, ⟨0,0,false,(132419/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((26709/200000),(132419/500000)), ((126837/1000000),(71069/250000)), ((50171/62500),(817891/1000000)), ((605323/1000000),(161139/250000)), ((50171/62500),(164303/200000)), ((735471/1000000),(216691/250000)), ((447427/1000000),(345347/500000)), ((42497/125000),(585593/1000000)), ((94323/200000),(157983/250000)), ((359047/500000),(430771/500000)), ((987993/1000000),1), ((66937/500000),(173107/1000000)), ((126837/1000000),(36499/200000)), ((427627/500000),1)]
def cutGroup6 : List Cut := [⟨0,5,true,(735471/1000000)⟩, ⟨3,13,true,(427627/500000)⟩, ⟨40,12,true,(126837/1000000)⟩, ⟨41,1,false,(71069/250000)⟩, ⟨41,11,true,(66937/500000)⟩, ⟨5,2,false,(817891/1000000)⟩, ⟨5,3,true,(605323/1000000)⟩, ⟨5,10,true,(987993/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨42,2,false,(815439/1000000)⟩, ⟨42,10,true,(123687/125000)⟩, ⟨42,11,true,(78783/500000)⟩, ⟨42,13,true,(14793/15625)⟩, ⟨6,3,false,(32079/50000)⟩, ⟨7,4,true,(820837/1000000)⟩, ⟨7,12,false,(25503/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state85, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor8.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor8 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS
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
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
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
  exact coordinate_false p hbox hs hstate85


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCPS : OrientHolds true (Bracket.eval W (3,6,9)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCPS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Rpmmppmpp
