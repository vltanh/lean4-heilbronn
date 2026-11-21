module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHABoundsRpmppp

/-! The scalar contradiction of the HA/CR route Rpmpppppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpppppp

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

open MixedSigns.CR_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,2,9) false, Bracket.fact (3,7,5) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) true, Bracket.fact (2,1,6) true, Bracket.fact (3,7,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-114573087/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,5,7) false) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-48312130463/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((-82976500351/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-17471929203/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-33893/250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,7) true) := by
    apply Bracket.fact_intro (4,1,7) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 1 7 false
            [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8])] ((1151283127/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-5304481123/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((23722043677/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,7,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-701250870627/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((40581782729/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (6,8,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb18 := (Bracket.fact (6,4,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩]) ht10 (by rfl)
  let tb22 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,0) false) :: tb18
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht18 (by rfl)
  exact ht22

def seeds : List Endpoint := [⟨146, false, (25491270627/50000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨345, false, (93547/200000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨249, false, (437707/500000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨17, false, (2562407569/4000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨157, true, (39318029027/200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨345, true, (5673/40000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,6) true (25491270627/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((25491270627/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (733589/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((733589/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (93547/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((93547/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (34327/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((34327/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (8652190891/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((8652190891/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (93547/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((93547/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (733589/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((733589/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (164240721491/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((164240721491/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (437707/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((437707/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (21783968371/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((21783968371/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,7) false (2562407569/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 1 7 false
              [(1,[5, 8]), (-1,[0, 8])] ((2562407569/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (128119118083/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((128119118083/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (2562407569/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((2562407569/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (245436603431/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((245436603431/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (34327/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((34327/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (16006497323/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((16006497323/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (111187449853/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((111187449853/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (260632468103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((260632468103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (21144583867/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((21144583867/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (170340047689/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((170340047689/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (558016952637/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-558016952637/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (39318029027/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-39318029027/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (1347809109/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1347809109/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (106453/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-106453/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (8920896873/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-8920896873/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (5673/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-5673/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (122360848339/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-122360848339/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (7327547469/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-7327547469/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (595599242693/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-595599242693/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (3993502677/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-3993502677/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (106453/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-106453/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,3,7,9⟩
def clause : Clause := [[(-1,[23, 279]), (1,[27, 239]), (-1,[29, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (1,[37, 359]), (-1,[39, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 4 5 8
def clause : Clause := [[(-1,[245, 38]), (-1,[458, 23]), (1,[258, 34]), (-1,[248, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 2 1 6 9
def clause : Clause := [[(-1,[126, 59]), (-1,[169, 25]), (1,[269, 15]), (-1,[129, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(-1,[134, 78]), (-1,[148, 37]), (1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 3 5 1 8
def clause : Clause := [[(-1,[135, 78]), (-1,[158, 37]), (1,[138, 57]), (-1,[358, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 3 5 7
def clause : Clause := [[(-1,[235, 78]), (1,[357, 28]), (-1,[257, 38]), (-1,[237, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 2 3 1 7
def clause : Clause := [[(-1,[123, 78]), (-1,[137, 28]), (1,[127, 38]), (-1,[237, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 3 7 9
def clause : Clause := [[(-1,[237, 89]), (-1,[379, 28]), (1,[279, 38]), (-1,[239, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 2 5 7 9
def clause : Clause := [[(-1,[257, 89]), (1,[579, 28]), (-1,[279, 58]), (-1,[259, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 9 2 5 1 6
def clause : Clause := [[(-1,[125, 69]), (1,[156, 29]), (-1,[126, 59]), (-1,[256, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (1,[147, 25]), (-1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (1,[479, 25]), (-1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 1 7 8
def clause : Clause := [[(-1,[17, 258]), (1,[178, 25]), (-1,[78, 125]), (-1,[18, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 0 7 8 9
def clause : Clause := [[(-1,[78, 259]), (1,[789, 25]), (-1,[89, 257]), (-1,[79, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (-1,[137, 245]), (1,[347, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 1 0 6 7 9
def clause : Clause := [[(-1,[67, 129]), (1,[679, 12]), (-1,[79, 126]), (-1,[69, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 2 1 0 6 8 9
def clause : Clause := [[(-1,[68, 129]), (1,[689, 12]), (-1,[89, 126]), (-1,[69, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 7 0 2 5 9
def clause : Clause := [[(-1,[25, 379]), (1,[259, 37]), (-1,[59, 237]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 1 7 0 2 3 8
def clause : Clause := [[(-1,[23, 178]), (-1,[238, 17]), (1,[38, 127]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 6 7 3 5 1 8
def clause : Clause := [[(-1,[135, 678]), (-1,[158, 367]), (1,[138, 567]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 8 0 3 4 5
def clause : Clause := [[(1,[34, 578]), (-1,[345, 78]), (-1,[45, 378]), (-1,[35, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 7 9 0 2 3 8
def clause : Clause := [[(-1,[23, 789]), (-1,[238, 79]), (1,[38, 279]), (-1,[28, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (-1,[279]), (1,[259]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,7,8,9)
def clause : Clause := [[(-1,[378]), (1,[389]), (-1,[379]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.supportPent (9,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (9,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,6) 7
def clause : Clause := [[(1,[256]), (-1,[257]), (-1,[567]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,5,9) 7
def clause : Clause := [[(1,[259]), (-1,[257]), (-1,[579]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨0,2,5,6,9⟩
def clause : Clause := [[(-1,[25, 69]), (1,[26, 59]), (-1,[29, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨0,5,6,8,9⟩
def clause : Clause := [[(-1,[56, 89]), (-1,[58, 69]), (1,[59, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨2,0,3,1,7⟩
def clause : Clause := [[(-1,[23, 127]), (-1,[12, 237]), (1,[27, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,0,2,7,9⟩
def clause : Clause := [[(-1,[23, 379]), (1,[37, 239]), (-1,[39, 237])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨4,3,5,8,9⟩
def clause : Clause := [[(1,[345, 489]), (-1,[348, 459]), (-1,[349, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,2,5,6,9⟩
def clause : Clause := [[(-1,[125, 169]), (-1,[126, 159]), (1,[129, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,2,3,9⟩
def clause : Clause := [[(-1,[27, 379]), (1,[37, 279]), (-1,[79, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 9 2 1 6 8
def clause : Clause := [[(-1,[126, 89]), (1,[168, 29]), (-1,[268, 19]), (-1,[128, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 2 5 3 1 7 9
def clause : Clause := [[(1,[137, 259]), (-1,[179, 235]), (-1,[379, 125]), (-1,[139, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 3 4 2 5 1 8
def clause : Clause := [[(-1,[125, 348]), (-1,[158, 234]), (-1,[128, 345]), (1,[258, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(1,[47, 138]), (-1,[478, 13]), (-1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 3 7 2 5 1 9
def clause : Clause := [[(-1,[125, 379]), (-1,[159, 237]), (-1,[129, 357]), (1,[259, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 3 9 2 4 5 7
def clause : Clause := [[(-1,[245, 379]), (-1,[457, 239]), (-1,[257, 349]), (1,[247, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 7 8 2 4 5 1
def clause : Clause := [[(-1,[245, 178]), (-1,[145, 278]), (-1,[125, 478]), (1,[124, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.supportPent (0,2,3,7,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C102

namespace C103
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C103

namespace C104
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.fan (3,4,6) 7
def clause : Clause := [[(1,[346]), (-1,[347]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨2,4,5,1,8⟩
def clause : Clause := [[(-1,[245, 128]), (1,[124, 258]), (-1,[248, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨3,0,2,1,7⟩
def clause : Clause := [[(-1,[23, 137]), (-1,[13, 237]), (1,[37, 123])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(1,[12, 136]), (-1,[13, 126]), (-1,[16, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 0 6 2 4 5 9
def clause : Clause := [[(-1,[245, 69]), (-1,[459, 26]), (1,[259, 46]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 2 5 3 4 1 8
def clause : Clause := [[(1,[134, 258]), (-1,[148, 235]), (-1,[138, 245]), (-1,[348, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 7 3 5 1 8
def clause : Clause := [[(1,[135, 278]), (-1,[158, 237]), (-1,[138, 257]), (-1,[358, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(1,[34]), (-1,[47]), (-1,[37]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨2,0,3,4,8⟩
def clause : Clause := [[(-1,[23, 248]), (-1,[24, 238]), (1,[28, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 2 1 0 4 5 7
def clause : Clause := [[(-1,[45, 127]), (-1,[457, 12]), (1,[57, 124]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 1 7 3 4 5 8
def clause : Clause := [[(-1,[345, 178]), (-1,[458, 137]), (1,[358, 147]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.six 0 5 2 4 1 8
def clause : Clause := [[(1,[124, 58]), (-1,[148, 25]), (-1,[128, 45]), (-1,[248, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.six 0 7 2 4 5 1
def clause : Clause := [[(-1,[245, 17]), (-1,[145, 27]), (-1,[125, 47]), (1,[124, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(-1,[345, 78]), (-1,[458, 37]), (1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 2 1 0 4 5 8
def clause : Clause := [[(-1,[45, 128]), (-1,[458, 12]), (1,[58, 124]), (-1,[48, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(1,[25, 147]), (-1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨2,4,5,1,7⟩
def clause : Clause := [[(-1,[245, 127]), (-1,[124, 257]), (1,[247, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨5,3,4,8,9⟩
def clause : Clause := [[(1,[345, 589]), (-1,[358, 459]), (-1,[359, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨1,2,4,5,8⟩
def clause : Clause := [[(1,[124, 158]), (-1,[125, 148]), (-1,[128, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.six 2 1 4 5 6 8
def clause : Clause := [[(-1,[456, 128]), (1,[568, 124]), (-1,[468, 125]), (-1,[458, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.six 4 7 0 2 5 9
def clause : Clause := [[(1,[25, 479]), (-1,[259, 47]), (-1,[59, 247]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.six 1 6 0 2 3 8
def clause : Clause := [[(-1,[23, 168]), (-1,[238, 16]), (-1,[38, 126]), (1,[28, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.six 7 8 0 2 5 1
def clause : Clause := [[(1,[25, 178]), (-1,[125, 78]), (-1,[15, 278]), (-1,[12, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.six 7 8 0 2 5 9
def clause : Clause := [[(1,[25, 789]), (-1,[259, 78]), (-1,[59, 278]), (-1,[29, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.affine (0,3,1,7)
def clause : Clause := [[(-1,[13]), (1,[17]), (1,[37]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨0,2,4,7,8⟩
def clause : Clause := [[(-1,[24, 78]), (-1,[27, 48]), (1,[28, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨7,0,2,4,8⟩
def clause : Clause := [[(-1,[27, 478]), (1,[47, 278]), (-1,[78, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 0 7 2 4 5 8
def clause : Clause := [[(-1,[245, 78]), (-1,[458, 27]), (1,[258, 47]), (-1,[248, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 0 8 2 3 4 7
def clause : Clause := [[(-1,[234, 78]), (1,[347, 28]), (-1,[247, 38]), (-1,[237, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 0 9 2 5 1 8
def clause : Clause := [[(1,[125, 89]), (-1,[158, 29]), (-1,[128, 59]), (-1,[258, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (1,[147, 58]), (-1,[17, 458]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 1 7 2 4 5 8
def clause : Clause := [[(-1,[245, 178]), (-1,[458, 127]), (1,[258, 147]), (-1,[248, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(1,[147]), (1,[478]), (-1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨2,3,5,7,8⟩
def clause : Clause := [[(1,[235, 278]), (-1,[237, 258]), (-1,[238, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨5,0,2,4,1⟩
def clause : Clause := [[(-1,[25, 145]), (1,[45, 125]), (-1,[15, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨5,3,4,1,8⟩
def clause : Clause := [[(1,[345, 158]), (-1,[135, 458]), (-1,[358, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨1,0,2,5,8⟩
def clause : Clause := [[(-1,[12, 158]), (-1,[15, 128]), (1,[18, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨7,2,4,5,1⟩
def clause : Clause := [[(1,[247, 157]), (-1,[257, 147]), (-1,[127, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(-1,[38, 148]), (1,[48, 138]), (-1,[18, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 0 8 2 4 5 1
def clause : Clause := [[(-1,[245, 18]), (-1,[145, 28]), (-1,[125, 48]), (1,[124, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 0 8 2 5 1 7
def clause : Clause := [[(-1,[125, 78]), (1,[157, 28]), (-1,[127, 58]), (-1,[257, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 2 1 3 5 7 9
def clause : Clause := [[(-1,[357, 129]), (-1,[579, 123]), (-1,[379, 125]), (1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 2 7 3 4 1 8
def clause : Clause := [[(1,[134, 278]), (-1,[148, 237]), (-1,[138, 247]), (-1,[348, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.six 2 7 4 5 1 8
def clause : Clause := [[(-1,[145, 278]), (1,[158, 247]), (-1,[148, 257]), (-1,[458, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.six 3 4 5 1 7 8
def clause : Clause := [[(-1,[157, 348]), (-1,[178, 345]), (1,[578, 134]), (-1,[158, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.six 3 1 0 4 5 8
def clause : Clause := [[(-1,[45, 138]), (-1,[458, 13]), (1,[58, 134]), (-1,[48, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.six 3 1 0 5 7 8
def clause : Clause := [[(1,[57, 138]), (-1,[578, 13]), (-1,[78, 135]), (-1,[58, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C178

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C65.terms (by simpa [C65.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,7,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C103.terms (by
      have h := p.upper_area.2
      norm_num [C103.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel true (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel false (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel false (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel true (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel true (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 74, 53], ⟨26, false, (59223/250000)⟩⟩, ⟨.polynomial 1, [20, 68, 49], ⟨27, false, (67053/200000)⟩⟩, ⟨.polynomial 2, [16, 79, 76], ⟨156, false, (227301/500000)⟩⟩, ⟨.polynomial 3, [58, 55, 32], ⟨125, true, (38259/100000)⟩⟩, ⟨.polynomial 4, [88, 72, 86, 81, 17], ⟨36, true, (117777/1000000)⟩⟩, ⟨.polynomial 5, [96, 65, 94, 69, 27], ⟨123, true, (52443/500000)⟩⟩, ⟨.polynomial 6, [97, 53, 91, 69, 4], ⟨239, true, (10319/100000)⟩⟩, ⟨.polynomial 7, [98, 48, 91, 69, 22], ⟨235, true, (52123/500000)⟩⟩]
def state0 : List Endpoint := [⟨235, true, (52123/500000)⟩, ⟨239, true, (10319/100000)⟩, ⟨123, true, (52443/500000)⟩, ⟨36, true, (117777/1000000)⟩, ⟨125, true, (38259/100000)⟩, ⟨156, false, (227301/500000)⟩, ⟨27, false, (67053/200000)⟩, ⟨26, false, (59223/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 52, 91, 54, 25], ⟨358, true, (27823/250000)⟩⟩, ⟨.polynomial 9, [93, 45, 91, 51, 12], ⟨37, true, (102847/1000000)⟩⟩, ⟨.polynomial 10, [55, 44, 54, 45, 17], ⟨148, true, (23097/200000)⟩⟩, ⟨.polynomial 11, [71, 36, 64, 43, 11], ⟨129, true, (53123/500000)⟩⟩, ⟨.polynomial 12, [55, 37, 52, 39, 9], ⟨139, true, (127913/1000000)⟩⟩, ⟨.polynomial 13, [87, 62, 82, 66, 12], ⟨168, true, (146041/1000000)⟩⟩, ⟨.polynomial 14, [75, 97, 48, 105, 71, 98, 31], ⟨258, true, (68259/500000)⟩⟩, ⟨.polynomial 15, [68, 90, 40, 105, 3, 92, 29], ⟨269, true, (6027/62500)⟩⟩]
def state1 : List Endpoint := [⟨269, true, (6027/62500)⟩, ⟨258, true, (68259/500000)⟩, ⟨168, true, (146041/1000000)⟩, ⟨139, true, (127913/1000000)⟩, ⟨129, true, (53123/500000)⟩, ⟨148, true, (23097/200000)⟩, ⟨37, true, (102847/1000000)⟩, ⟨358, true, (27823/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [56, 91, 41, 100, 3, 93, 30], ⟨369, true, (68173/500000)⟩⟩, ⟨.polynomial 17, [62, 84, 6, 7, 61, 90, 19], ⟨47, true, (14367/125000)⟩⟩, ⟨.polynomial 18, [61, 85, 46, 8, 9, 91, 20], ⟨57, true, (154547/1000000)⟩⟩, ⟨.polynomial 19, [11, 86, 74, 102, 82, 95, 38], ⟨357, true, (29169/250000)⟩⟩, ⟨.polynomial 20, [14, 87, 59, 106, 83, 92, 35], ⟨127, true, (55259/500000)⟩⟩, ⟨.polynomial 21, [84, 86, 57, 107, 14, 88, 36], ⟨279, true, (22047/200000)⟩⟩, ⟨.polynomial 22, [77, 87, 0, 98, 76, 89, 41], ⟨579, true, (78403/500000)⟩⟩, ⟨.polynomial 23, [83, 91, 76, 101, 82, 94, 41], ⟨146, true, (175221/1000000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (175221/1000000)⟩, ⟨579, true, (78403/500000)⟩, ⟨279, true, (22047/200000)⟩, ⟨127, true, (55259/500000)⟩, ⟨357, true, (29169/250000)⟩, ⟨57, true, (154547/1000000)⟩, ⟨47, true, (14367/125000)⟩, ⟨369, true, (68173/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [20, 92, 77, 99, 80, 95, 42], ⟨156, true, (78673/500000)⟩⟩, ⟨.polynomial 25, [105, 80, 98, 86, 7, 21, 46], ⟨147, true, (35081/200000)⟩⟩, ⟨.polynomial 26, [8, 80, 92, 87, 104, 81, 47], ⟨479, true, (3163/20000)⟩⟩, ⟨.polynomial 27, [100, 12, 94, 23, 99, 82, 48], ⟨178, true, (144371/1000000)⟩⟩, ⟨.polynomial 28, [95, 82, 93, 83, 94, 13, 49], ⟨789, true, (130409/1000000)⟩⟩, ⟨.polynomial 29, [74, 84, 3, 21, 68, 90, 38], ⟨347, true, (46763/500000)⟩⟩, ⟨.polynomial 30, [109, 18, 98, 90, 108, 83, 50], ⟨469, true, (48089/250000)⟩⟩, ⟨.polynomial 31, [108, 19, 99, 27, 106, 84, 51], ⟨569, true, (84429/500000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (84429/500000)⟩, ⟨469, true, (48089/250000)⟩, ⟨347, true, (46763/500000)⟩, ⟨789, true, (130409/1000000)⟩, ⟨178, true, (144371/1000000)⟩, ⟨479, true, (3163/20000)⟩, ⟨147, true, (35081/200000)⟩, ⟨156, true, (78673/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [102, 20, 98, 85, 100, 11, 52], ⟨679, true, (4361/40000)⟩⟩, ⟨.polynomial 33, [102, 21, 98, 86, 101, 84, 53], ⟨689, true, (146077/1000000)⟩⟩, ⟨.polynomial 34, [124, 70, 109, 97, 119, 14, 42], ⟨37, true, (57557/500000)⟩⟩, ⟨.polynomial 35, [126, 10, 27, 109, 119, 88, 56], ⟨136, true, (53499/500000)⟩⟩, ⟨.polynomial 36, [127, 8, 98, 109, 122, 75, 51], ⟨127, true, (117101/1000000)⟩⟩, ⟨.polynomial 37, [80, 60, 65, 75, 28, 63, 39], ⟨567, true, (120927/1000000)⟩⟩, ⟨.polynomial 38, [84, 105, 119, 75, 122, 69, 55], ⟨578, true, (101533/1000000)⟩⟩, ⟨.polynomial 39, [130, 10, 101, 105, 125, 75, 54], ⟨279, true, (114773/1000000)⟩⟩]
def state4 : List Endpoint := [⟨279, true, (114773/1000000)⟩, ⟨578, true, (101533/1000000)⟩, ⟨567, true, (120927/1000000)⟩, ⟨127, true, (117101/1000000)⟩, ⟨136, true, (53499/500000)⟩, ⟨37, true, (57557/500000)⟩, ⟨689, true, (146077/1000000)⟩, ⟨679, true, (4361/40000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨279, true, (114773/1000000)⟩, ⟨578, true, (101533/1000000)⟩, ⟨567, true, (120927/1000000)⟩, ⟨127, true, (117101/1000000)⟩, ⟨136, true, (53499/500000)⟩, ⟨37, true, (57557/500000)⟩, ⟨689, true, (146077/1000000)⟩, ⟨679, true, (4361/40000)⟩, ⟨569, true, (84429/500000)⟩, ⟨469, true, (48089/250000)⟩, ⟨347, true, (46763/500000)⟩, ⟨789, true, (130409/1000000)⟩, ⟨178, true, (144371/1000000)⟩, ⟨479, true, (3163/20000)⟩, ⟨156, true, (78673/500000)⟩, ⟨146, true, (175221/1000000)⟩, ⟨579, true, (78403/500000)⟩, ⟨357, true, (29169/250000)⟩, ⟨57, true, (154547/1000000)⟩, ⟨47, true, (14367/125000)⟩, ⟨369, true, (68173/500000)⟩, ⟨269, true, (6027/62500)⟩, ⟨258, true, (68259/500000)⟩, ⟨168, true, (146041/1000000)⟩, ⟨139, true, (127913/1000000)⟩, ⟨129, true, (53123/500000)⟩, ⟨148, true, (23097/200000)⟩, ⟨358, true, (27823/250000)⟩, ⟨235, true, (52123/500000)⟩, ⟨239, true, (10319/100000)⟩, ⟨123, true, (52443/500000)⟩, ⟨36, true, (117777/1000000)⟩, ⟨27, false, (67053/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨345, false, (93547/200000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨249, false, (437707/500000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨17, false, (2562407569/4000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨157, true, (39318029027/200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨345, true, (5673/40000)⟩, ⟨278, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 83, 84, 85, 86, 88, 90, 93, 95, 97, 98, 100, 101, 102, 103, 104, 107, 108, 109, 110, 111, 113, 114, 116, 117, 119, 121, 124, 127, 128, 129, 131] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [96, 18, 76], ⟨25, true, (340547/1000000)⟩⟩, ⟨.polynomial 41, [98, 86, 22], ⟨29, true, (4413/15625)⟩⟩, ⟨.polynomial 42, [33, 87, 22], ⟨39, true, (347123/1000000)⟩⟩, ⟨.polynomial 43, [8, 87, 69], ⟨38, true, (150557/500000)⟩⟩, ⟨.polynomial 44, [97, 94, 19], ⟨14, true, (361221/1000000)⟩⟩, ⟨.polynomial 45, [98, 90, 14], ⟨49, true, (94589/250000)⟩⟩, ⟨.polynomial 46, [98, 96, 20], ⟨15, true, (171673/500000)⟩⟩, ⟨.polynomial 47, [99, 92, 15], ⟨59, true, (177429/500000)⟩⟩]
def state5 : List Endpoint := [⟨59, true, (177429/500000)⟩, ⟨15, true, (171673/500000)⟩, ⟨49, true, (94589/250000)⟩, ⟨14, true, (361221/1000000)⟩, ⟨38, true, (150557/500000)⟩, ⟨39, true, (347123/1000000)⟩, ⟨29, true, (4413/15625)⟩, ⟨25, true, (340547/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [98, 94, 31], ⟨18, true, (332041/1000000)⟩⟩, ⟨.polynomial 49, [96, 94, 16], ⟨79, true, (11801/40000)⟩⟩, ⟨.polynomial 50, [96, 95, 16], ⟨89, true, (332077/1000000)⟩⟩, ⟨.polynomial 51, [89, 11, 24], ⟨249, true, (365923/1000000)⟩⟩, ⟨.polynomial 52, [88, 15, 71], ⟨125, true, (406691/1000000)⟩⟩, ⟨.polynomial 53, [89, 87, 15], ⟨256, true, (306927/1000000)⟩⟩, ⟨.polynomial 54, [90, 14, 30], ⟨259, true, (364579/1000000)⟩⟩, ⟨.polynomial 55, [18, 88, 27], ⟨128, true, (44309/125000)⟩⟩]
def state6 : List Endpoint := [⟨128, true, (44309/125000)⟩, ⟨259, true, (364579/1000000)⟩, ⟨256, true, (306927/1000000)⟩, ⟨125, true, (406691/1000000)⟩, ⟨249, true, (365923/1000000)⟩, ⟨89, true, (332077/1000000)⟩, ⟨79, true, (11801/40000)⟩, ⟨18, true, (332041/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 56, [89, 16, 27], ⟨289, true, (169091/500000)⟩⟩, ⟨.polynomial 57, [27, 82, 30], ⟨349, true, (86169/250000)⟩⟩, ⟨.polynomial 58, [35, 85, 20], ⟨356, true, (330603/1000000)⟩⟩, ⟨.polynomial 59, [36, 84, 35], ⟨359, true, (183241/500000)⟩⟩, ⟨.polynomial 60, [86, 85, 31], ⟨389, true, (316409/1000000)⟩⟩, ⟨.polynomial 61, [119, 65], ⟨27, true, (10429/100000)⟩⟩, ⟨.polynomial 62, [111, 74], ⟨127, true, (32733/200000)⟩⟩, ⟨.polynomial 63, [13, 73], ⟨279, true, (134697/1000000)⟩⟩]
def state7 : List Endpoint := [⟨279, true, (134697/1000000)⟩, ⟨127, true, (32733/200000)⟩, ⟨27, true, (10429/100000)⟩, ⟨389, true, (316409/1000000)⟩, ⟨359, true, (183241/500000)⟩, ⟨356, true, (330603/1000000)⟩, ⟨349, true, (86169/250000)⟩, ⟨289, true, (169091/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 64, [4, 57], ⟨589, true, (59647/500000)⟩⟩, ⟨.polynomial 65, [18], ⟨13, true, (171673/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [79, 102, 44, 4, 22, 107, 53], ⟨378, true, (61907/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [80, 103, 45, 5, 115, 52, 84], ⟨179, true, (47983/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [80, 103, 118, 125, 33, 110, 96], ⟨367, true, (97863/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [81, 104, 119, 126, 26, 58, 53], ⟨369, true, (162271/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [82, 105, 120, 127, 124, 110, 94], ⟨456, true, (159697/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [83, 106, 121, 128, 26, 110], ⟨146, true, (187073/1000000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (187073/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨369, true, (162271/1000000)⟩, ⟨367, true, (97863/1000000)⟩, ⟨179, true, (47983/500000)⟩, ⟨378, true, (61907/500000)⟩, ⟨13, true, (171673/500000)⟩, ⟨589, true, (59647/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [84, 107, 122, 129, 26, 20, 93], ⟨469, true, (215773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [85, 108, 123, 130, 26, 20], ⟨156, true, (164943/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [86, 109, 124, 131, 125, 56, 92], ⟨568, true, (19179/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [87, 110, 125, 132, 27, 20, 92], ⟨569, true, (21031/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [88, 111, 126, 133, 27, 20], ⟨168, true, (75487/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [89, 112, 127, 134, 27, 13, 9], ⟨679, true, (148259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [90, 113, 128, 135, 27, 21, 93], ⟨689, true, (39899/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [90, 112, 123, 17, 133, 119, 102], ⟨457, true, (64061/500000)⟩⟩]
def state9 : List Endpoint := [⟨457, true, (64061/500000)⟩, ⟨689, true, (39899/200000)⟩, ⟨679, true, (148259/1000000)⟩, ⟨168, true, (75487/500000)⟩, ⟨569, true, (21031/100000)⟩, ⟨568, true, (19179/100000)⟩, ⟨156, true, (164943/1000000)⟩, ⟨469, true, (215773/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨457, true, (64061/500000)⟩, ⟨689, true, (39899/200000)⟩, ⟨679, true, (148259/1000000)⟩, ⟨168, true, (75487/500000)⟩, ⟨569, true, (21031/100000)⟩, ⟨568, true, (19179/100000)⟩, ⟨156, true, (164943/1000000)⟩, ⟨469, true, (215773/1000000)⟩, ⟨146, true, (187073/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨369, true, (162271/1000000)⟩, ⟨367, true, (97863/1000000)⟩, ⟨378, true, (61907/500000)⟩, ⟨13, true, (171673/500000)⟩, ⟨589, true, (59647/500000)⟩, ⟨279, true, (134697/1000000)⟩, ⟨127, true, (32733/200000)⟩, ⟨27, true, (10429/100000)⟩, ⟨389, true, (316409/1000000)⟩, ⟨359, true, (183241/500000)⟩, ⟨356, true, (330603/1000000)⟩, ⟨349, true, (86169/250000)⟩, ⟨256, true, (306927/1000000)⟩, ⟨59, true, (177429/500000)⟩, ⟨15, true, (171673/500000)⟩, ⟨49, true, (94589/250000)⟩, ⟨14, true, (361221/1000000)⟩, ⟨39, true, (347123/1000000)⟩, ⟨29, true, (4413/15625)⟩, ⟨25, true, (340547/1000000)⟩, ⟨578, true, (101533/1000000)⟩, ⟨136, true, (53499/500000)⟩, ⟨37, true, (57557/500000)⟩, ⟨178, true, (144371/1000000)⟩, ⟨357, true, (29169/250000)⟩, ⟨57, true, (154547/1000000)⟩, ⟨47, true, (14367/125000)⟩, ⟨269, true, (6027/62500)⟩, ⟨139, true, (127913/1000000)⟩, ⟨129, true, (53123/500000)⟩, ⟨148, true, (23097/200000)⟩, ⟨358, true, (27823/250000)⟩, ⟨235, true, (52123/500000)⟩, ⟨123, true, (52443/500000)⟩, ⟨27, false, (67053/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨345, false, (93547/200000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨249, false, (437707/500000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨345, true, (5673/40000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 32, 33, 34, 35, 37, 38, 39, 41, 44, 45, 52, 57, 58, 59, 61, 64, 65, 66, 67, 68, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 131, 132, 133, 134, 135, 138, 139] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [62, 81, 91, 17, 26, 86, 40], ⟨147, true, (113023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [59, 13, 92, 33, 26, 22, 71], ⟨479, true, (198299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [60, 14, 93, 34, 26, 79, 71], ⟨157, true, (320007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,6, false⟩, [61, 15, 94, 35, 101, 23, 8], ⟨567, true, (153001/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [62, 16, 95, 36, 27, 23, 18], ⟨579, true, (26599/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [62, 11, 101, 103, 108, 47, 48], ⟨236, true, (48179/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [63, 12, 102, 104, 42, 6, 5], ⟨467, true, (6649/50000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [64, 13, 103, 105, 98, 37, 40], ⟨678, true, (1589/15625)⟩⟩]
def state10 : List Endpoint := [⟨678, true, (1589/15625)⟩, ⟨467, true, (6649/50000)⟩, ⟨236, true, (48179/500000)⟩, ⟨579, true, (26599/125000)⟩, ⟨567, true, (153001/1000000)⟩, ⟨157, true, (320007/1000000)⟩, ⟨479, true, (198299/1000000)⟩, ⟨147, true, (113023/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [64, 12, 100, 106, 109, 35], ⟨36, true, (127667/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [65, 13, 101, 107, 68, 56], ⟨356, false, (715501/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [66, 14, 102, 108, 67, 78], ⟨156, false, (441099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,6, false⟩, [65, 9, 26, 96, 93, 19, 78], ⟨167, true, (53737/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,9, false⟩, [65, 9, 28, 95, 73, 68, 107], ⟨79, false, (32783/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,9, false⟩, [66, 10, 29, 96, 65, 52], ⟨279, false, (176307/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,4, false⟩, [67, 11, 30, 97, 104, 94, 93], ⟨347, true, (17839/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [67, 10, 30, 98, 103, 56, 33], ⟨378, true, (124681/1000000)⟩⟩]
def state11 : List Endpoint := [⟨378, true, (124681/1000000)⟩, ⟨347, true, (17839/125000)⟩, ⟨279, false, (176307/500000)⟩, ⟨79, false, (32783/62500)⟩, ⟨167, true, (53737/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨356, false, (715501/1000000)⟩, ⟨36, true, (127667/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [65, 13, 92, 50, 94, 89, 56], ⟨478, true, (96057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [7, 13, 28, 51, 55, 85, 84], ⟨179, true, (20093/200000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [65, 13, 93, 52, 121, 47, 46], ⟨27, true, (154511/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,3, false⟩, [66, 14, 94, 53, 120, 46], ⟨37, true, (61343/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [67, 15, 95, 54, 14, 42, 57], ⟨267, true, (15383/125000)⟩⟩, ⟨.polynomial 66, [2, 56, 104], ⟨25, true, (201029/500000)⟩⟩, ⟨.polynomial 1, [3, 113, 103], ⟨28, true, (340511/1000000)⟩⟩, ⟨.polynomial 67, [3, 114, 7], ⟨38, true, (340367/1000000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (340367/1000000)⟩, ⟨28, true, (340511/1000000)⟩, ⟨25, true, (201029/500000)⟩, ⟨267, true, (15383/125000)⟩, ⟨37, true, (61343/500000)⟩, ⟨27, true, (154511/1000000)⟩, ⟨179, true, (20093/200000)⟩, ⟨478, true, (96057/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨38, true, (340367/1000000)⟩, ⟨28, true, (340511/1000000)⟩, ⟨25, true, (201029/500000)⟩, ⟨267, true, (15383/125000)⟩, ⟨27, true, (154511/1000000)⟩, ⟨179, true, (20093/200000)⟩, ⟨478, true, (96057/1000000)⟩, ⟨378, true, (124681/1000000)⟩, ⟨347, true, (17839/125000)⟩, ⟨279, false, (176307/500000)⟩, ⟨79, false, (32783/62500)⟩, ⟨167, true, (53737/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨36, true, (127667/1000000)⟩, ⟨678, true, (1589/15625)⟩, ⟨467, true, (6649/50000)⟩, ⟨579, true, (26599/125000)⟩, ⟨567, true, (153001/1000000)⟩, ⟨157, true, (320007/1000000)⟩, ⟨479, true, (198299/1000000)⟩, ⟨147, true, (113023/500000)⟩, ⟨457, true, (64061/500000)⟩, ⟨689, true, (39899/200000)⟩, ⟨679, true, (148259/1000000)⟩, ⟨168, true, (75487/500000)⟩, ⟨569, true, (21031/100000)⟩, ⟨469, true, (215773/1000000)⟩, ⟨146, true, (187073/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨369, true, (162271/1000000)⟩, ⟨13, true, (171673/500000)⟩, ⟨279, true, (134697/1000000)⟩, ⟨127, true, (32733/200000)⟩, ⟨29, true, (4413/15625)⟩, ⟨136, true, (53499/500000)⟩, ⟨178, true, (144371/1000000)⟩, ⟨358, true, (27823/250000)⟩, ⟨27, false, (67053/200000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨345, false, (93547/200000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨34, false, (16006497323/20000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 37, 39, 40, 52, 55, 57, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [50, 80, 7], ⟨37, false, (34013/100000)⟩⟩, ⟨.polynomial 68, [14, 82, 30], ⟨39, true, (191469/500000)⟩⟩, ⟨.polynomial 69, [90, 87, 29], ⟨14, true, (373073/1000000)⟩⟩, ⟨.polynomial 70, [91, 84, 29], ⟨49, true, (401773/1000000)⟩⟩, ⟨.polynomial 71, [91, 85, 29], ⟨59, true, (39631/100000)⟩⟩, ⟨.polynomial 72, [90, 88, 16], ⟨17, true, (146737/500000)⟩⟩, ⟨.polynomial 73, [91, 88, 30], ⟨18, true, (168487/500000)⟩⟩, ⟨.polynomial 74, [90, 88, 30], ⟨79, true, (334259/1000000)⟩⟩]
def state13 : List Endpoint := [⟨79, true, (334259/1000000)⟩, ⟨18, true, (168487/500000)⟩, ⟨17, true, (146737/500000)⟩, ⟨59, true, (39631/100000)⟩, ⟨49, true, (401773/1000000)⟩, ⟨14, true, (373073/1000000)⟩, ⟨39, true, (191469/500000)⟩, ⟨37, false, (34013/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [90, 89, 30], ⟨89, true, (77099/200000)⟩⟩, ⟨.polynomial 76, [83, 12, 24], ⟨246, true, (87261/250000)⟩⟩, ⟨.polynomial 3, [82, 42, 28], ⟨125, true, (18021/31250)⟩⟩, ⟨.polynomial 77, [83, 14, 28], ⟨256, true, (73813/200000)⟩⟩, ⟨.polynomial 78, [84, 43, 28], ⟨259, true, (440489/1000000)⟩⟩, ⟨.polynomial 79, [45, 83, 48], ⟨128, true, (100259/250000)⟩⟩, ⟨.polynomial 80, [17, 84, 28], ⟨268, true, (993/3125)⟩⟩, ⟨.polynomial 81, [23, 81, 35], ⟨134, true, (230879/500000)⟩⟩]
def state14 : List Endpoint := [⟨134, true, (230879/500000)⟩, ⟨268, true, (993/3125)⟩, ⟨128, true, (100259/250000)⟩, ⟨259, true, (440489/1000000)⟩, ⟨256, true, (73813/200000)⟩, ⟨125, true, (18021/31250)⟩, ⟨246, true, (87261/250000)⟩, ⟨89, true, (77099/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [24, 81, 35], ⟨349, true, (434011/1000000)⟩⟩, ⟨.polynomial 83, [83, 24, 52], ⟨138, true, (90513/250000)⟩⟩, ⟨.polynomial 84, [20, 99, 51, 105, 66], ⟨26, true, (24843/250000)⟩⟩, ⟨.polynomial 4, [109, 100, 17, 106, 67], ⟨36, true, (66433/500000)⟩⟩, ⟨.polynomial 85, [107, 11, 106, 101, 68], ⟨68, true, (23817/250000)⟩⟩, ⟨.polynomial 86, [113, 53, 112, 99, 58], ⟨123, true, (122791/1000000)⟩⟩, ⟨.polynomial 7, [114, 58, 112, 99, 72], ⟨235, true, (21459/200000)⟩⟩, ⟨.polynomial 87, [115, 88, 21, 101, 22], ⟨239, true, (130133/1000000)⟩⟩]
def state15 : List Endpoint := [⟨239, true, (130133/1000000)⟩, ⟨235, true, (21459/200000)⟩, ⟨123, true, (122791/1000000)⟩, ⟨68, true, (23817/250000)⟩, ⟨36, true, (66433/500000)⟩, ⟨26, true, (24843/250000)⟩, ⟨138, true, (90513/250000)⟩, ⟨349, true, (434011/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 8, [114, 92, 24, 93, 75], ⟨358, true, (61083/500000)⟩⟩, ⟨.polynomial 88, [93, 87, 8, 88, 69], ⟨489, true, (20957/200000)⟩⟩, ⟨.polynomial 89, [15, 84, 97, 85, 38], ⟨129, true, (141191/1000000)⟩⟩, ⟨.polynomial 12, [94, 85, 61, 86, 39], ⟨139, true, (6739/50000)⟩⟩, ⟨.polynomial 90, [32, 93, 20, 106, 37], ⟨37, true, (12891/100000)⟩⟩, ⟨.polynomial 91, [29, 92, 115, 97, 70], ⟨48, true, (3797/31250)⟩⟩, ⟨.polynomial 92, [98, 90, 12, 93, 71], ⟨148, true, (122419/1000000)⟩⟩, ⟨.polynomial 14, [107, 31, 94, 123, 104, 121, 82], ⟨258, true, (30113/200000)⟩⟩]
def state16 : List Endpoint := [⟨258, true, (30113/200000)⟩, ⟨148, true, (122419/1000000)⟩, ⟨48, true, (3797/31250)⟩, ⟨37, true, (12891/100000)⟩, ⟨139, true, (6739/50000)⟩, ⟨129, true, (141191/1000000)⟩, ⟨489, true, (20957/200000)⟩, ⟨358, true, (61083/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [103, 27, 90, 34, 5, 119, 81], ⟨269, true, (136401/1000000)⟩⟩, ⟨.polynomial 16, [67, 28, 91, 123, 5, 120, 82], ⟨369, true, (163033/1000000)⟩⟩, ⟨.polynomial 17, [18, 114, 3, 5, 102, 28, 73], ⟨47, true, (124663/1000000)⟩⟩, ⟨.polynomial 18, [102, 115, 95, 6, 10, 29, 74], ⟨57, true, (171087/1000000)⟩⟩, ⟨.polynomial 19, [13, 116, 108, 36, 114, 122, 89], ⟨357, true, (128169/1000000)⟩⟩, ⟨.polynomial 21, [115, 28, 102, 38, 13, 117, 87], ⟨279, true, (71369/500000)⟩⟩, ⟨.polynomial 22, [110, 29, 0, 124, 25, 118, 91], ⟨579, true, (110749/500000)⟩⟩, ⟨.polynomial 23, [114, 120, 110, 35, 29, 123, 91], ⟨146, true, (207477/1000000)⟩⟩]
def state17 : List Endpoint := [⟨146, true, (207477/1000000)⟩, ⟨579, true, (110749/500000)⟩, ⟨279, true, (71369/500000)⟩, ⟨357, true, (128169/1000000)⟩, ⟨57, true, (171087/1000000)⟩, ⟨47, true, (124663/1000000)⟩, ⟨369, true, (163033/1000000)⟩, ⟨269, true, (136401/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨146, true, (207477/1000000)⟩, ⟨579, true, (110749/500000)⟩, ⟨357, true, (128169/1000000)⟩, ⟨57, true, (171087/1000000)⟩, ⟨47, true, (124663/1000000)⟩, ⟨369, true, (163033/1000000)⟩, ⟨269, true, (136401/1000000)⟩, ⟨258, true, (30113/200000)⟩, ⟨148, true, (122419/1000000)⟩, ⟨48, true, (3797/31250)⟩, ⟨139, true, (6739/50000)⟩, ⟨129, true, (141191/1000000)⟩, ⟨489, true, (20957/200000)⟩, ⟨358, true, (61083/500000)⟩, ⟨239, true, (130133/1000000)⟩, ⟨235, true, (21459/200000)⟩, ⟨123, true, (122791/1000000)⟩, ⟨68, true, (23817/250000)⟩, ⟨36, true, (66433/500000)⟩, ⟨26, true, (24843/250000)⟩, ⟨349, true, (434011/1000000)⟩, ⟨134, true, (230879/500000)⟩, ⟨268, true, (993/3125)⟩, ⟨128, true, (100259/250000)⟩, ⟨259, true, (440489/1000000)⟩, ⟨256, true, (73813/200000)⟩, ⟨125, true, (18021/31250)⟩, ⟨89, true, (77099/200000)⟩, ⟨79, true, (334259/1000000)⟩, ⟨18, true, (168487/500000)⟩, ⟨17, true, (146737/500000)⟩, ⟨59, true, (39631/100000)⟩, ⟨49, true, (401773/1000000)⟩, ⟨14, true, (373073/1000000)⟩, ⟨28, true, (340511/1000000)⟩, ⟨25, true, (201029/500000)⟩, ⟨267, true, (15383/125000)⟩, ⟨27, true, (154511/1000000)⟩, ⟨179, true, (20093/200000)⟩, ⟨478, true, (96057/1000000)⟩, ⟨378, true, (124681/1000000)⟩, ⟨347, true, (17839/125000)⟩, ⟨79, false, (32783/62500)⟩, ⟨156, false, (441099/1000000)⟩, ⟨157, true, (320007/1000000)⟩, ⟨457, true, (64061/500000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨13, true, (171673/500000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 41, 42, 43, 44, 45, 46, 47, 48, 50, 52, 58, 61, 68, 70, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 132] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [26, 86, 77, 31, 25, 88, 60], ⟨156, true, (28063/125000)⟩⟩, ⟨.polynomial 24, [27, 87, 78, 32, 26, 89, 44], ⟨29, true, (282953/1000000)⟩⟩, ⟨.polynomial 93, [79, 29, 24, 90, 25, 88, 62], ⟨168, true, (184731/1000000)⟩⟩, ⟨.polynomial 25, [36, 81, 33, 84, 7, 29, 66], ⟨147, true, (116193/500000)⟩⟩, ⟨.polynomial 26, [8, 28, 32, 85, 36, 82, 67], ⟨479, true, (111239/500000)⟩⟩, ⟨.polynomial 27, [35, 12, 90, 31, 34, 83, 68], ⟨178, true, (93591/500000)⟩⟩, ⟨.polynomial 28, [91, 30, 33, 84, 34, 13, 69], ⟨789, true, (92133/500000)⟩⟩, ⟨.polynomial 94, [45, 22, 80, 33, 17, 85, 61], ⟨137, true, (104887/1000000)⟩⟩]
def state18 : List Endpoint := [⟨137, true, (104887/1000000)⟩, ⟨789, true, (92133/500000)⟩, ⟨178, true, (93591/500000)⟩, ⟨479, true, (111239/500000)⟩, ⟨147, true, (116193/500000)⟩, ⟨168, true, (184731/1000000)⟩, ⟨29, true, (282953/1000000)⟩, ⟨156, true, (28063/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 30, [100, 19, 94, 88, 40, 85, 70], ⟨469, true, (227041/1000000)⟩⟩, ⟨.polynomial 31, [100, 20, 95, 35, 40, 86, 71], ⟨569, true, (122511/500000)⟩⟩, ⟨.polynomial 33, [27, 21, 37, 87, 96, 33, 72], ⟨689, true, (25597/125000)⟩⟩, ⟨.polynomial 95, [37, 85, 79, 95, 34, 86, 64], ⟨258, true, (30997/200000)⟩⟩, ⟨.polynomial 96, [51, 59, 97, 33, 21, 4, 61], ⟨47, true, (25701/200000)⟩⟩, ⟨.polynomial 34, [48, 86, 44, 96, 11, 15, 67], ⟨37, true, (18831/125000)⟩⟩, ⟨.polynomial 97, [40, 87, 81, 97, 25, 16, 68], ⟨137, true, (21913/200000)⟩⟩, ⟨.polynomial 98, [96, 88, 60, 29, 93, 35, 65], ⟨247, true, (25243/250000)⟩⟩]
def state19 : List Endpoint := [⟨247, true, (25243/250000)⟩, ⟨137, true, (21913/200000)⟩, ⟨37, true, (18831/125000)⟩, ⟨47, true, (25701/200000)⟩, ⟨258, true, (30997/200000)⟩, ⟨689, true, (25597/125000)⟩, ⟨569, true, (122511/500000)⟩, ⟨469, true, (227041/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 99, [97, 10, 88, 92, 42, 55, 72], ⟨578, true, (29327/250000)⟩⟩, ⟨.polynomial 39, [112, 10, 99, 45, 51, 90, 76], ⟨279, true, (143221/1000000)⟩⟩, ⟨.polynomial 40, [55, 21, 96], ⟨25, true, (209299/500000)⟩⟩, ⟨.polynomial 41, [38, 105, 25], ⟨29, true, (328773/1000000)⟩⟩, ⟨.polynomial 42, [38, 106, 25], ⟨39, true, (388899/1000000)⟩⟩, ⟨.polynomial 43, [7, 106, 61], ⟨38, true, (368329/1000000)⟩⟩, ⟨.polynomial 44, [114, 111, 22], ⟨14, true, (393477/1000000)⟩⟩, ⟨.polynomial 45, [115, 109, 14], ⟨49, true, (413041/1000000)⟩⟩]
def state20 : List Endpoint := [⟨49, true, (413041/1000000)⟩, ⟨14, true, (393477/1000000)⟩, ⟨38, true, (368329/1000000)⟩, ⟨39, true, (388899/1000000)⟩, ⟨29, true, (328773/1000000)⟩, ⟨25, true, (209299/500000)⟩, ⟨279, true, (143221/1000000)⟩, ⟨578, true, (29327/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [115, 113, 23], ⟨15, true, (51313/125000)⟩⟩, ⟨.polynomial 47, [116, 111, 15], ⟨59, true, (215511/500000)⟩⟩, ⟨.polynomial 50, [43, 112, 15], ⟨89, true, (98261/250000)⟩⟩, ⟨.polynomial 51, [11, 9, 22], ⟨249, true, (466671/1000000)⟩⟩, ⟨.polynomial 54, [106, 10, 29], ⟨259, true, (457719/1000000)⟩⟩, ⟨.polynomial 56, [105, 11, 22], ⟨289, true, (420487/1000000)⟩⟩, ⟨.polynomial 100, [71, 15, 26], ⟨134, true, (484663/1000000)⟩⟩, ⟨.polynomial 57, [72, 104, 26], ⟨349, true, (45819/100000)⟩⟩]
def state21 : List Endpoint := [⟨349, true, (45819/100000)⟩, ⟨134, true, (484663/1000000)⟩, ⟨289, true, (420487/1000000)⟩, ⟨259, true, (457719/1000000)⟩, ⟨249, true, (466671/1000000)⟩, ⟨89, true, (98261/250000)⟩, ⟨59, true, (215511/500000)⟩, ⟨15, true, (51313/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨349, true, (45819/100000)⟩, ⟨134, true, (484663/1000000)⟩, ⟨289, true, (420487/1000000)⟩, ⟨259, true, (457719/1000000)⟩, ⟨249, true, (466671/1000000)⟩, ⟨89, true, (98261/250000)⟩, ⟨59, true, (215511/500000)⟩, ⟨15, true, (51313/125000)⟩, ⟨49, true, (413041/1000000)⟩, ⟨14, true, (393477/1000000)⟩, ⟨38, true, (368329/1000000)⟩, ⟨39, true, (388899/1000000)⟩, ⟨29, true, (328773/1000000)⟩, ⟨25, true, (209299/500000)⟩, ⟨578, true, (29327/250000)⟩, ⟨247, true, (25243/250000)⟩, ⟨137, true, (21913/200000)⟩, ⟨37, true, (18831/125000)⟩, ⟨47, true, (25701/200000)⟩, ⟨258, true, (30997/200000)⟩, ⟨789, true, (92133/500000)⟩, ⟨178, true, (93591/500000)⟩, ⟨168, true, (184731/1000000)⟩, ⟨156, true, (28063/125000)⟩, ⟨579, true, (110749/500000)⟩, ⟨357, true, (128169/1000000)⟩, ⟨57, true, (171087/1000000)⟩, ⟨269, true, (136401/1000000)⟩, ⟨148, true, (122419/1000000)⟩, ⟨139, true, (6739/50000)⟩, ⟨129, true, (141191/1000000)⟩, ⟨489, true, (20957/200000)⟩, ⟨358, true, (61083/500000)⟩, ⟨239, true, (130133/1000000)⟩, ⟨235, true, (21459/200000)⟩, ⟨123, true, (122791/1000000)⟩, ⟨26, true, (24843/250000)⟩, ⟨256, true, (73813/200000)⟩, ⟨125, true, (18021/31250)⟩, ⟨79, true, (334259/1000000)⟩, ⟨17, true, (146737/500000)⟩, ⟨267, true, (15383/125000)⟩, ⟨378, true, (124681/1000000)⟩, ⟨79, false, (32783/62500)⟩, ⟨156, false, (441099/1000000)⟩, ⟨157, true, (320007/1000000)⟩, ⟨457, true, (64061/500000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 25, 26, 29, 31, 33, 34, 35, 38, 40, 42, 43, 44, 45, 46, 47, 48, 51, 57, 58, 60, 62, 68, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 101, [25, 16, 45], ⟨135, true, (557741/1000000)⟩⟩, ⟨.polynomial 59, [26, 74, 25], ⟨359, true, (442667/1000000)⟩⟩, ⟨.polynomial 60, [44, 75, 22], ⟨389, true, (401947/1000000)⟩⟩, ⟨.polynomial 62, [43, 65], ⟨127, true, (43039/250000)⟩⟩, ⟨.polynomial 102, [16, 47], ⟨27, true, (160199/1000000)⟩⟩, ⟨.polynomial 63, [44, 65], ⟨279, true, (152609/1000000)⟩⟩, ⟨.polynomial 64, [4, 54], ⟨589, true, (144093/1000000)⟩⟩, ⟨.polynomial 65, [14], ⟨13, true, (51313/125000)⟩⟩]
def state22 : List Endpoint := [⟨13, true, (51313/125000)⟩, ⟨589, true, (144093/1000000)⟩, ⟨279, true, (152609/1000000)⟩, ⟨27, true, (160199/1000000)⟩, ⟨127, true, (43039/250000)⟩, ⟨389, true, (401947/1000000)⟩, ⟨359, true, (442667/1000000)⟩, ⟨135, true, (557741/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 103, [7], ⟨345, false, (442259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [72, 87, 35, 4, 19, 90, 41], ⟨378, true, (136881/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [73, 88, 36, 5, 97, 40, 77], ⟨179, true, (104949/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [73, 88, 99, 47, 28, 93, 27], ⟨367, true, (10957/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [74, 89, 100, 48, 23, 45, 41], ⟨369, true, (188131/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [75, 90, 101, 49, 21, 17, 82], ⟨469, true, (245557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [76, 91, 102, 50, 103, 33, 82], ⟨568, true, (203621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [77, 92, 103, 51, 21, 18, 82], ⟨569, true, (123771/500000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (123771/500000)⟩, ⟨568, true, (203621/1000000)⟩, ⟨469, true, (245557/1000000)⟩, ⟨369, true, (188131/1000000)⟩, ⟨367, true, (10957/100000)⟩, ⟨179, true, (104949/1000000)⟩, ⟨378, true, (136881/1000000)⟩, ⟨345, false, (442259/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [78, 93, 104, 52, 55, 10, 5], ⟨679, true, (82929/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [79, 94, 105, 53, 22, 19, 82], ⟨689, true, (231003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,6, false⟩, [79, 94, 102, 13, 108, 55, 3], ⟨567, true, (141/800)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [79, 46, 104, 55, 82, 73], ⟨256, false, (37511/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [79, 10, 104, 37, 29, 21, 48], ⟨147, true, (15583/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [80, 11, 105, 38, 29, 21, 52], ⟨479, true, (59837/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [81, 12, 106, 39, 29, 21, 90], ⟨157, true, (68567/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [82, 13, 107, 40, 29, 21, 16], ⟨579, true, (264281/1000000)⟩⟩]
def state24 : List Endpoint := [⟨579, true, (264281/1000000)⟩, ⟨157, true, (68567/200000)⟩, ⟨479, true, (59837/250000)⟩, ⟨147, true, (15583/62500)⟩, ⟨256, false, (37511/62500)⟩, ⟨567, true, (141/800)⟩, ⟨689, true, (231003/1000000)⟩, ⟨679, true, (82929/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [82, 47, 112, 114, 117, 16], ⟨36, true, (136867/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [83, 48, 113, 115, 43, 71, 4], ⟨467, true, (36463/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [84, 49, 114, 116, 110, 40, 47], ⟨678, true, (110201/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [84, 11, 112, 117, 40, 39], ⟨26, true, (108501/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,8, false⟩, [85, 12, 113, 118, 117, 33], ⟨68, true, (24091/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 2,3, false⟩, [86, 13, 114, 119, 123, 63, 62], ⟨236, true, (50233/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [85, 7, 26, 108, 92, 88], ⟨17, false, (238583/500000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [11, 12, 72, 109, 61, 98, 97], ⟨179, true, (107151/1000000)⟩⟩]
def state25 : List Endpoint := [⟨179, true, (107151/1000000)⟩, ⟨17, false, (238583/500000)⟩, ⟨236, true, (50233/500000)⟩, ⟨68, true, (24091/250000)⟩, ⟨26, true, (108501/1000000)⟩, ⟨678, true, (110201/1000000)⟩, ⟨467, true, (36463/250000)⟩, ⟨36, true, (136867/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨179, true, (107151/1000000)⟩, ⟨17, false, (238583/500000)⟩, ⟨236, true, (50233/500000)⟩, ⟨68, true, (24091/250000)⟩, ⟨26, true, (108501/1000000)⟩, ⟨678, true, (110201/1000000)⟩, ⟨467, true, (36463/250000)⟩, ⟨36, true, (136867/1000000)⟩, ⟨579, true, (264281/1000000)⟩, ⟨157, true, (68567/200000)⟩, ⟨479, true, (59837/250000)⟩, ⟨147, true, (15583/62500)⟩, ⟨567, true, (141/800)⟩, ⟨689, true, (231003/1000000)⟩, ⟨679, true, (82929/500000)⟩, ⟨569, true, (123771/500000)⟩, ⟨469, true, (245557/1000000)⟩, ⟨369, true, (188131/1000000)⟩, ⟨367, true, (10957/100000)⟩, ⟨345, false, (442259/1000000)⟩, ⟨13, true, (51313/125000)⟩, ⟨279, true, (152609/1000000)⟩, ⟨389, true, (401947/1000000)⟩, ⟨349, true, (45819/100000)⟩, ⟨14, true, (393477/1000000)⟩, ⟨29, true, (328773/1000000)⟩, ⟨25, true, (209299/500000)⟩, ⟨247, true, (25243/250000)⟩, ⟨137, true, (21913/200000)⟩, ⟨37, true, (18831/125000)⟩, ⟨47, true, (25701/200000)⟩, ⟨178, true, (93591/500000)⟩, ⟨168, true, (184731/1000000)⟩, ⟨156, true, (28063/125000)⟩, ⟨357, true, (128169/1000000)⟩, ⟨57, true, (171087/1000000)⟩, ⟨269, true, (136401/1000000)⟩, ⟨148, true, (122419/1000000)⟩, ⟨129, true, (141191/1000000)⟩, ⟨358, true, (61083/500000)⟩, ⟨123, true, (122791/1000000)⟩, ⟨256, true, (73813/200000)⟩, ⟨125, true, (18021/31250)⟩, ⟨156, false, (441099/1000000)⟩, ⟨457, true, (64061/500000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 23, 24, 26, 29, 32, 41, 44, 45, 47, 48, 49, 50, 53, 54, 55, 57, 58, 59, 60, 62, 64, 67, 69, 70, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 3,4, false⟩, [52, 8, 21, 75, 80, 72, 23], ⟨347, true, (149453/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [53, 9, 22, 76, 79, 40, 23], ⟨378, true, (138233/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [54, 10, 23, 77, 76, 35, 65], ⟨167, true, (30089/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [53, 12, 31, 37, 74, 71, 40], ⟨478, true, (97393/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [52, 12, 74, 38, 95, 30, 29], ⟨27, true, (17547/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [53, 13, 75, 39, 45, 47, 43], ⟨127, true, (91773/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [54, 14, 76, 40, 8, 47, 42], ⟨267, true, (28159/200000)⟩⟩, ⟨.polynomial 66, [2, 42, 82], ⟨25, true, (439557/1000000)⟩⟩]
def state26 : List Endpoint := [⟨25, true, (439557/1000000)⟩, ⟨267, true, (28159/200000)⟩, ⟨127, true, (91773/500000)⟩, ⟨27, true, (17547/100000)⟩, ⟨478, true, (97393/1000000)⟩, ⟨167, true, (30089/250000)⟩, ⟨378, true, (138233/1000000)⟩, ⟨347, true, (149453/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 1, [3, 89, 81], ⟨28, true, (36147/100000)⟩⟩, ⟨.polynomial 104, [13, 91, 45], ⟨29, true, (168951/500000)⟩⟩, ⟨.polynomial 105, [39, 40, 9], ⟨34, true, (214303/500000)⟩⟩, ⟨.polynomial 67, [40, 92, 9], ⟨38, true, (381881/1000000)⟩⟩, ⟨.polynomial 67, [69, 93, 10], ⟨37, false, (163289/500000)⟩⟩, ⟨.polynomial 68, [20, 95, 30], ⟨39, true, (208999/500000)⟩⟩, ⟨.polynomial 70, [102, 96, 30], ⟨49, true, (431557/1000000)⟩⟩, ⟨.polynomial 71, [102, 97, 30], ⟨59, true, (216771/500000)⟩⟩]
def state27 : List Endpoint := [⟨59, true, (216771/500000)⟩, ⟨49, true, (431557/1000000)⟩, ⟨39, true, (208999/500000)⟩, ⟨37, false, (163289/500000)⟩, ⟨38, true, (381881/1000000)⟩, ⟨34, true, (214303/500000)⟩, ⟨29, true, (168951/500000)⟩, ⟨28, true, (36147/100000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 72, [101, 99, 13], ⟨17, true, (76589/250000)⟩⟩, ⟨.polynomial 73, [102, 20, 49], ⟨18, true, (74819/200000)⟩⟩, ⟨.polynomial 74, [101, 100, 32], ⟨79, true, (175929/500000)⟩⟩, ⟨.polynomial 75, [22, 101, 32], ⟨89, true, (420367/1000000)⟩⟩, ⟨.polynomial 106, [47, 14, 31], ⟨124, true, (266923/500000)⟩⟩, ⟨.polynomial 76, [48, 14, 27], ⟨246, true, (387619/1000000)⟩⟩, ⟨.polynomial 107, [49, 43, 32], ⟨249, true, (492929/1000000)⟩⟩, ⟨.polynomial 3, [98, 17, 32], ⟨125, true, (619381/1000000)⟩⟩]
def state28 : List Endpoint := [⟨125, true, (619381/1000000)⟩, ⟨249, true, (492929/1000000)⟩, ⟨246, true, (387619/1000000)⟩, ⟨124, true, (266923/500000)⟩, ⟨89, true, (420367/1000000)⟩, ⟨79, true, (175929/500000)⟩, ⟨18, true, (74819/200000)⟩, ⟨17, true, (76589/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 77, [99, 17, 36], ⟨256, true, (82009/200000)⟩⟩, ⟨.polynomial 78, [100, 46, 33], ⟨259, true, (50989/100000)⟩⟩, ⟨.polynomial 79, [20, 99, 57], ⟨128, true, (28983/62500)⟩⟩, ⟨.polynomial 80, [20, 100, 32], ⟨268, true, (85999/250000)⟩⟩, ⟨.polynomial 81, [27, 56, 39], ⟨134, true, (254173/500000)⟩⟩, ⟨.polynomial 108, [28, 47, 35], ⟨346, true, (3239/8000)⟩⟩, ⟨.polynomial 82, [29, 100, 40], ⟨349, true, (481801/1000000)⟩⟩, ⟨.polynomial 109, [65, 59, 40], ⟨135, true, (580569/1000000)⟩⟩]
def state29 : List Endpoint := [⟨135, true, (580569/1000000)⟩, ⟨349, true, (481801/1000000)⟩, ⟨346, true, (3239/8000)⟩, ⟨134, true, (254173/500000)⟩, ⟨268, true, (85999/250000)⟩, ⟨128, true, (28983/62500)⟩, ⟨259, true, (50989/100000)⟩, ⟨256, true, (82009/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨135, true, (580569/1000000)⟩, ⟨349, true, (481801/1000000)⟩, ⟨346, true, (3239/8000)⟩, ⟨134, true, (254173/500000)⟩, ⟨268, true, (85999/250000)⟩, ⟨128, true, (28983/62500)⟩, ⟨259, true, (50989/100000)⟩, ⟨256, true, (82009/200000)⟩, ⟨125, true, (619381/1000000)⟩, ⟨249, true, (492929/1000000)⟩, ⟨246, true, (387619/1000000)⟩, ⟨124, true, (266923/500000)⟩, ⟨89, true, (420367/1000000)⟩, ⟨79, true, (175929/500000)⟩, ⟨18, true, (74819/200000)⟩, ⟨17, true, (76589/250000)⟩, ⟨59, true, (216771/500000)⟩, ⟨49, true, (431557/1000000)⟩, ⟨39, true, (208999/500000)⟩, ⟨37, false, (163289/500000)⟩, ⟨38, true, (381881/1000000)⟩, ⟨34, true, (214303/500000)⟩, ⟨29, true, (168951/500000)⟩, ⟨28, true, (36147/100000)⟩, ⟨25, true, (439557/1000000)⟩, ⟨267, true, (28159/200000)⟩, ⟨127, true, (91773/500000)⟩, ⟨27, true, (17547/100000)⟩, ⟨478, true, (97393/1000000)⟩, ⟨167, true, (30089/250000)⟩, ⟨378, true, (138233/1000000)⟩, ⟨347, true, (149453/1000000)⟩, ⟨179, true, (107151/1000000)⟩, ⟨17, false, (238583/500000)⟩, ⟨467, true, (36463/250000)⟩, ⟨579, true, (264281/1000000)⟩, ⟨157, true, (68567/200000)⟩, ⟨369, true, (188131/1000000)⟩, ⟨345, false, (442259/1000000)⟩, ⟨13, true, (51313/125000)⟩, ⟨14, true, (393477/1000000)⟩, ⟨137, true, (21913/200000)⟩, ⟨37, true, (18831/125000)⟩, ⟨178, true, (93591/500000)⟩, ⟨358, true, (61083/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨457, true, (64061/500000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 40, 41, 49, 51, 52, 56, 60, 61, 63, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 83, [41, 30, 43], ⟨138, true, (21749/50000)⟩⟩, ⟨.polynomial 84, [25, 84, 23, 89, 58], ⟨26, true, (112869/1000000)⟩⟩, ⟨.polynomial 4, [92, 85, 20, 90, 59], ⟨36, true, (34489/250000)⟩⟩, ⟨.polynomial 110, [81, 8, 80, 11, 59], ⟨258, true, (163597/1000000)⟩⟩, ⟨.polynomial 7, [95, 48, 94, 83, 63], ⟨235, true, (27277/250000)⟩⟩, ⟨.polynomial 111, [96, 46, 44, 85, 24], ⟨123, true, (1481/10000)⟩⟩, ⟨.polynomial 87, [97, 78, 24, 86, 25], ⟨239, true, (145517/1000000)⟩⟩, ⟨.polynomial 112, [81, 6, 80, 7, 60], ⟨358, true, (16713/125000)⟩⟩]
def state30 : List Endpoint := [⟨358, true, (16713/125000)⟩, ⟨239, true, (145517/1000000)⟩, ⟨123, true, (1481/10000)⟩, ⟨235, true, (27277/250000)⟩, ⟨258, true, (163597/1000000)⟩, ⟨36, true, (34489/250000)⟩, ⟨26, true, (112869/1000000)⟩, ⟨138, true, (21749/50000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 113, [29, 78, 97, 81, 46], ⟨48, true, (132117/1000000)⟩⟩, ⟨.polynomial 114, [11, 79, 82, 56, 47], ⟨468, true, (371/3125)⟩⟩, ⟨.polynomial 88, [83, 79, 11, 80, 48], ⟨489, true, (120871/1000000)⟩⟩, ⟨.polynomial 115, [50, 86, 97, 5, 73], ⟨136, true, (24569/200000)⟩⟩, ⟨.polynomial 89, [20, 77, 87, 78, 57], ⟨129, true, (37549/250000)⟩⟩, ⟨.polynomial 116, [18, 79, 0, 80, 68], ⟨189, true, (98907/1000000)⟩⟩, ⟨.polynomial 12, [14, 79, 2, 80, 59], ⟨139, true, (29661/200000)⟩⟩, ⟨.polynomial 92, [88, 82, 14, 85, 66], ⟨148, true, (136919/1000000)⟩⟩]
def state31 : List Endpoint := [⟨148, true, (136919/1000000)⟩, ⟨139, true, (29661/200000)⟩, ⟨189, true, (98907/1000000)⟩, ⟨129, true, (37549/250000)⟩, ⟨136, true, (24569/200000)⟩, ⟨489, true, (120871/1000000)⟩, ⟨468, true, (371/3125)⟩, ⟨48, true, (132117/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 15, [91, 32, 81, 40, 3, 104, 74], ⟨269, true, (148557/1000000)⟩⟩, ⟨.polynomial 117, [95, 100, 86, 15, 26, 105, 71], ⟨46, true, (50011/500000)⟩⟩, ⟨.polynomial 118, [85, 16, 23, 106, 14, 104, 73], ⟨68, true, (21181/200000)⟩⟩, ⟨.polynomial 17, [22, 101, 3, 61, 92, 34, 68], ⟨47, true, (139701/1000000)⟩⟩, ⟨.polynomial 18, [20, 102, 87, 62, 12, 35, 69], ⟨57, true, (6031/31250)⟩⟩, ⟨.polynomial 19, [16, 103, 97, 41, 101, 108, 82], ⟨357, true, (135899/1000000)⟩⟩, ⟨.polynomial 21, [102, 34, 94, 45, 15, 104, 81], ⟨279, true, (154611/1000000)⟩⟩, ⟨.polynomial 23, [34, 106, 98, 40, 33, 108, 83], ⟨146, true, (11317/50000)⟩⟩]
def state32 : List Endpoint := [⟨146, true, (11317/50000)⟩, ⟨279, true, (154611/1000000)⟩, ⟨357, true, (135899/1000000)⟩, ⟨57, true, (6031/31250)⟩, ⟨47, true, (139701/1000000)⟩, ⟨68, true, (21181/200000)⟩, ⟨46, true, (50011/500000)⟩, ⟨269, true, (148557/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 24, [32, 107, 99, 40, 31, 109, 84], ⟨156, true, (61183/250000)⟩⟩, ⟨.polynomial 93, [100, 37, 29, 110, 30, 108, 85], ⟨168, true, (205441/1000000)⟩⟩, ⟨.polynomial 25, [66, 102, 41, 104, 6, 34, 89], ⟨147, true, (259771/1000000)⟩⟩, ⟨.polynomial 26, [7, 33, 40, 105, 44, 103, 90], ⟨479, true, (7963/31250)⟩⟩, ⟨.polynomial 27, [43, 24, 110, 36, 42, 104, 91], ⟨178, true, (206539/1000000)⟩⟩, ⟨.polynomial 28, [111, 35, 41, 105, 42, 25, 92], ⟨789, true, (104403/500000)⟩⟩, ⟨.polynomial 119, [14, 25, 29, 108, 103, 38, 83], ⟨258, true, (175937/1000000)⟩⟩, ⟨.polynomial 94, [63, 26, 103, 39, 16, 107, 85], ⟨137, true, (113259/1000000)⟩⟩]
def state33 : List Endpoint := [⟨137, true, (113259/1000000)⟩, ⟨258, true, (175937/1000000)⟩, ⟨789, true, (104403/500000)⟩, ⟨178, true, (206539/1000000)⟩, ⟨479, true, (7963/31250)⟩, ⟨147, true, (259771/1000000)⟩, ⟨168, true, (205441/1000000)⟩, ⟨156, true, (61183/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 30, [14, 19, 115, 43, 49, 107, 94], ⟨469, true, (24783/100000)⟩⟩, ⟨.polynomial 31, [121, 20, 116, 41, 49, 108, 95], ⟨569, true, (264583/1000000)⟩⟩, ⟨.polynomial 33, [15, 21, 46, 109, 117, 39, 96], ⟨689, true, (116019/500000)⟩⟩, ⟨.polynomial 120, [102, 115, 34, 111, 27, 61, 87], ⟨278, true, (51611/500000)⟩⟩, ⟨.polynomial 96, [64, 75, 118, 39, 27, 4, 85], ⟨47, true, (9259/62500)⟩⟩, ⟨.polynomial 34, [61, 109, 53, 117, 59, 15, 91], ⟨37, true, (173283/1000000)⟩⟩, ⟨.polynomial 97, [46, 110, 104, 118, 25, 16, 92], ⟨137, true, (23627/200000)⟩⟩, ⟨.polynomial 98, [117, 111, 85, 32, 115, 40, 89], ⟨247, true, (54859/500000)⟩⟩]
def state34 : List Endpoint := [⟨247, true, (54859/500000)⟩, ⟨137, true, (23627/200000)⟩, ⟨37, true, (173283/1000000)⟩, ⟨47, true, (9259/62500)⟩, ⟨278, true, (51611/500000)⟩, ⟨689, true, (116019/500000)⟩, ⟨569, true, (264583/1000000)⟩, ⟨469, true, (24783/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨247, true, (54859/500000)⟩, ⟨137, true, (23627/200000)⟩, ⟨37, true, (173283/1000000)⟩, ⟨47, true, (9259/62500)⟩, ⟨278, true, (51611/500000)⟩, ⟨689, true, (116019/500000)⟩, ⟨569, true, (264583/1000000)⟩, ⟨469, true, (24783/100000)⟩, ⟨258, true, (175937/1000000)⟩, ⟨789, true, (104403/500000)⟩, ⟨178, true, (206539/1000000)⟩, ⟨479, true, (7963/31250)⟩, ⟨147, true, (259771/1000000)⟩, ⟨168, true, (205441/1000000)⟩, ⟨156, true, (61183/250000)⟩, ⟨146, true, (11317/50000)⟩, ⟨279, true, (154611/1000000)⟩, ⟨357, true, (135899/1000000)⟩, ⟨57, true, (6031/31250)⟩, ⟨68, true, (21181/200000)⟩, ⟨46, true, (50011/500000)⟩, ⟨269, true, (148557/1000000)⟩, ⟨148, true, (136919/1000000)⟩, ⟨139, true, (29661/200000)⟩, ⟨189, true, (98907/1000000)⟩, ⟨129, true, (37549/250000)⟩, ⟨489, true, (120871/1000000)⟩, ⟨468, true, (371/3125)⟩, ⟨358, true, (16713/125000)⟩, ⟨239, true, (145517/1000000)⟩, ⟨123, true, (1481/10000)⟩, ⟨36, true, (34489/250000)⟩, ⟨26, true, (112869/1000000)⟩, ⟨256, true, (82009/200000)⟩, ⟨125, true, (619381/1000000)⟩, ⟨79, true, (175929/500000)⟩, ⟨267, true, (28159/200000)⟩, ⟨127, true, (91773/500000)⟩, ⟨27, true, (17547/100000)⟩, ⟨478, true, (97393/1000000)⟩, ⟨167, true, (30089/250000)⟩, ⟨378, true, (138233/1000000)⟩, ⟨347, true, (149453/1000000)⟩, ⟨17, false, (238583/500000)⟩, ⟨467, true, (36463/250000)⟩, ⟨579, true, (264281/1000000)⟩, ⟨157, true, (68567/200000)⟩, ⟨369, true, (188131/1000000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 33, 34, 37, 38, 47, 48, 53, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 99, [79, 10, 72, 4, 34, 39, 57], ⟨578, true, (16077/125000)⟩⟩, ⟨.polynomial 40, [39, 19, 78], ⟨25, true, (230731/500000)⟩⟩, ⟨.polynomial 41, [34, 86, 23], ⟨29, true, (177213/500000)⟩⟩, ⟨.polynomial 121, [5, 6, 45], ⟨34, true, (2943/6250)⟩⟩, ⟨.polynomial 42, [35, 88, 51], ⟨39, true, (419087/1000000)⟩⟩, ⟨.polynomial 43, [7, 88, 46], ⟨38, true, (101129/250000)⟩⟩, ⟨.polynomial 44, [26, 93, 21], ⟨14, true, (209681/500000)⟩⟩, ⟨.polynomial 45, [27, 91, 14], ⟨49, true, (110213/250000)⟩⟩]
def state35 : List Endpoint := [⟨49, true, (110213/250000)⟩, ⟨14, true, (209681/500000)⟩, ⟨38, true, (101129/250000)⟩, ⟨39, true, (419087/1000000)⟩, ⟨34, true, (2943/6250)⟩, ⟨29, true, (177213/500000)⟩, ⟨25, true, (230731/500000)⟩, ⟨578, true, (16077/125000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 46, [97, 95, 22], ⟨15, true, (107683/250000)⟩⟩, ⟨.polynomial 47, [98, 93, 15], ⟨59, true, (450583/1000000)⟩⟩, ⟨.polynomial 48, [97, 29, 23], ⟨18, true, (202173/500000)⟩⟩, ⟨.polynomial 50, [30, 95, 16], ⟨89, true, (430943/1000000)⟩⟩, ⟨.polynomial 122, [12, 48, 56], ⟨246, true, (79273/200000)⟩⟩, ⟨.polynomial 51, [13, 29, 24], ⟨249, true, (103829/200000)⟩⟩, ⟨.polynomial 56, [18, 30, 23], ⟨289, true, (466639/1000000)⟩⟩, ⟨.polynomial 100, [57, 16, 27], ⟨134, true, (527359/1000000)⟩⟩]
def state36 : List Endpoint := [⟨134, true, (527359/1000000)⟩, ⟨289, true, (466639/1000000)⟩, ⟨249, true, (103829/200000)⟩, ⟨246, true, (79273/200000)⟩, ⟨89, true, (430943/1000000)⟩, ⟨18, true, (202173/500000)⟩, ⟨59, true, (450583/1000000)⟩, ⟨15, true, (107683/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 57, [58, 89, 27], ⟨349, true, (497269/1000000)⟩⟩, ⟨.polynomial 101, [34, 18, 63], ⟨135, true, (596869/1000000)⟩⟩, ⟨.polynomial 59, [35, 91, 63], ⟨359, true, (24659/50000)⟩⟩, ⟨.polynomial 60, [60, 92, 28], ⟨389, true, (440039/1000000)⟩⟩, ⟨.polynomial 63, [55, 81], ⟨279, true, (40161/250000)⟩⟩, ⟨.polynomial 64, [2, 71], ⟨589, true, (20067/125000)⟩⟩, ⟨.polynomial 65, [13], ⟨13, true, (107683/250000)⟩⟩, ⟨.polynomial 103, [5], ⟨345, false, (403131/1000000)⟩⟩]
def state37 : List Endpoint := [⟨345, false, (403131/1000000)⟩, ⟨13, true, (107683/250000)⟩, ⟨589, true, (20067/125000)⟩, ⟨279, true, (40161/250000)⟩, ⟨389, true, (440039/1000000)⟩, ⟨359, true, (24659/50000)⟩, ⟨135, true, (596869/1000000)⟩, ⟨349, true, (497269/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [88, 101, 42, 62, 20, 106, 99], ⟨347, true, (39087/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [89, 102, 43, 63, 19, 105, 53], ⟨378, true, (72669/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [90, 103, 44, 64, 112, 51, 93], ⟨179, true, (108997/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [90, 103, 114, 59, 29, 108, 28], ⟨367, true, (117363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [91, 104, 115, 60, 23, 57, 51], ⟨369, true, (206423/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [92, 105, 116, 61, 21, 15, 98], ⟨469, true, (263213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [93, 106, 117, 62, 118, 38, 98], ⟨568, true, (108761/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [94, 107, 118, 63, 66, 10, 4], ⟨679, true, (173763/1000000)⟩⟩]
def state38 : List Endpoint := [⟨679, true, (173763/1000000)⟩, ⟨568, true, (108761/500000)⟩, ⟨469, true, (263213/1000000)⟩, ⟨369, true, (206423/1000000)⟩, ⟨367, true, (117363/1000000)⟩, ⟨179, true, (108997/1000000)⟩, ⟨378, true, (72669/500000)⟩, ⟨347, true, (39087/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [95, 108, 119, 64, 20, 17, 56], ⟨689, true, (63199/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [95, 37, 116, 71, 123, 112, 104], ⟨457, true, (65107/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [96, 38, 117, 72, 54, 21, 61], ⟨467, true, (159187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,6, false⟩, [97, 39, 118, 73, 124, 68, 4], ⟨567, true, (191481/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [97, 57, 120, 68, 100, 91], ⟨256, false, (599223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [97, 11, 120, 39, 30, 21, 59], ⟨147, true, (55121/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [98, 12, 121, 40, 30, 21, 64], ⟨479, true, (66749/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [99, 13, 122, 41, 30, 21, 107], ⟨157, true, (22313/62500)⟩⟩]
def state39 : List Endpoint := [⟨157, true, (22313/62500)⟩, ⟨479, true, (66749/250000)⟩, ⟨147, true, (55121/200000)⟩, ⟨256, false, (599223/1000000)⟩, ⟨567, true, (191481/1000000)⟩, ⟨467, true, (159187/1000000)⟩, ⟨457, true, (65107/500000)⟩, ⟨689, true, (63199/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨157, true, (22313/62500)⟩, ⟨479, true, (66749/250000)⟩, ⟨147, true, (55121/200000)⟩, ⟨256, false, (599223/1000000)⟩, ⟨567, true, (191481/1000000)⟩, ⟨467, true, (159187/1000000)⟩, ⟨457, true, (65107/500000)⟩, ⟨689, true, (63199/250000)⟩, ⟨679, true, (173763/1000000)⟩, ⟨469, true, (263213/1000000)⟩, ⟨369, true, (206423/1000000)⟩, ⟨367, true, (117363/1000000)⟩, ⟨378, true, (72669/500000)⟩, ⟨347, true, (39087/250000)⟩, ⟨345, false, (403131/1000000)⟩, ⟨13, true, (107683/250000)⟩, ⟨589, true, (20067/125000)⟩, ⟨279, true, (40161/250000)⟩, ⟨389, true, (440039/1000000)⟩, ⟨359, true, (24659/50000)⟩, ⟨18, true, (202173/500000)⟩, ⟨59, true, (450583/1000000)⟩, ⟨14, true, (209681/500000)⟩, ⟨29, true, (177213/500000)⟩, ⟨25, true, (230731/500000)⟩, ⟨578, true, (16077/125000)⟩, ⟨247, true, (54859/500000)⟩, ⟨137, true, (23627/200000)⟩, ⟨37, true, (173283/1000000)⟩, ⟨47, true, (9259/62500)⟩, ⟨278, true, (51611/500000)⟩, ⟨569, true, (264583/1000000)⟩, ⟨258, true, (175937/1000000)⟩, ⟨789, true, (104403/500000)⟩, ⟨178, true, (206539/1000000)⟩, ⟨156, true, (61183/250000)⟩, ⟨357, true, (135899/1000000)⟩, ⟨57, true, (6031/31250)⟩, ⟨68, true, (21181/200000)⟩, ⟨46, true, (50011/500000)⟩, ⟨269, true, (148557/1000000)⟩, ⟨148, true, (136919/1000000)⟩, ⟨129, true, (37549/250000)⟩, ⟨358, true, (16713/125000)⟩, ⟨123, true, (1481/10000)⟩, ⟨256, true, (82009/200000)⟩, ⟨125, true, (619381/1000000)⟩, ⟨267, true, (28159/200000)⟩, ⟨127, true, (91773/500000)⟩, ⟨167, true, (30089/250000)⟩, ⟨17, false, (238583/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 29, 30, 33, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 54, 57, 58, 59, 60, 61, 62, 65, 68, 70, 73, 74, 76, 77, 80, 83, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [63, 12, 85, 28, 21, 19, 16], ⟨579, true, (291567/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [63, 36, 90, 92, 94, 16], ⟨36, true, (34951/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [63, 33, 88, 93, 26, 25], ⟨26, true, (7403/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [64, 34, 89, 94, 88, 28, 36], ⟨678, true, (114983/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [54, 53, 91, 93, 98, 48, 88], ⟨236, true, (103739/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [64, 5, 53, 85, 71, 67], ⟨17, false, (7397/15625)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [9, 10, 53, 86, 48, 76, 75], ⟨179, true, (27819/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [65, 6, 24, 87, 90, 50, 25], ⟨378, true, (145909/1000000)⟩⟩]
def state40 : List Endpoint := [⟨378, true, (145909/1000000)⟩, ⟨179, true, (27819/250000)⟩, ⟨17, false, (7397/15625)⟩, ⟨236, true, (103739/1000000)⟩, ⟨678, true, (114983/1000000)⟩, ⟨26, true, (7403/62500)⟩, ⟨36, true, (34951/250000)⟩, ⟨579, true, (291567/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,5,9), 7, 4,1, true⟩, [66, 7, 25, 88, 68, 83, 80], ⟨147, false, (21151/40000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 1,6, false⟩, [67, 8, 26, 89, 88, 44, 78], ⟨167, true, (63113/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [66, 10, 37, 46, 87, 84, 51], ⟨478, true, (49977/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [66, 10, 87, 47, 105, 35, 34], ⟨27, true, (188141/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [67, 11, 88, 48, 56, 58, 54], ⟨127, true, (104117/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [68, 12, 89, 49, 8, 58, 53], ⟨267, true, (150873/1000000)⟩⟩, ⟨.polynomial 123, [2, 43, 40], ⟨24, true, (446003/1000000)⟩⟩, ⟨.polynomial 66, [3, 52, 95], ⟨25, true, (474133/1000000)⟩⟩]
def state41 : List Endpoint := [⟨25, true, (474133/1000000)⟩, ⟨24, true, (446003/1000000)⟩, ⟨267, true, (150873/1000000)⟩, ⟨127, true, (104117/500000)⟩, ⟨27, true, (188141/1000000)⟩, ⟨478, true, (49977/500000)⟩, ⟨167, true, (63113/500000)⟩, ⟨147, false, (21151/40000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 0, [13, 105, 95], ⟨12, true, (4757/15625)⟩⟩, ⟨.polynomial 1, [5, 102, 47], ⟨28, true, (384363/1000000)⟩⟩, ⟨.polynomial 104, [15, 104, 58], ⟨29, true, (72001/200000)⟩⟩, ⟨.polynomial 105, [47, 48, 32], ⟨34, true, (19111/40000)⟩⟩, ⟨.polynomial 67, [48, 105, 12], ⟨38, true, (12881/31250)⟩⟩, ⟨.polynomial 67, [84, 106, 13], ⟨37, false, (159451/500000)⟩⟩, ⟨.polynomial 68, [20, 108, 32], ⟨39, true, (439227/1000000)⟩⟩, ⟨.polynomial 70, [62, 109, 32], ⟨49, true, (91247/200000)⟩⟩]
def state42 : List Endpoint := [⟨49, true, (91247/200000)⟩, ⟨39, true, (439227/1000000)⟩, ⟨37, false, (159451/500000)⟩, ⟨38, true, (12881/31250)⟩, ⟨34, true, (19111/40000)⟩, ⟨29, true, (72001/200000)⟩, ⟨28, true, (384363/1000000)⟩, ⟨12, true, (4757/15625)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 72, [113, 111, 14], ⟨17, true, (156113/500000)⟩⟩, ⟨.polynomial 74, [112, 111, 33], ⟨79, true, (359763/1000000)⟩⟩, ⟨.polynomial 75, [64, 112, 33], ⟨89, true, (451701/1000000)⟩⟩, ⟨.polynomial 106, [53, 14, 29], ⟨124, true, (593557/1000000)⟩⟩, ⟨.polynomial 76, [54, 14, 33], ⟨246, true, (209889/500000)⟩⟩, ⟨.polynomial 3, [109, 16, 29], ⟨125, true, (329121/500000)⟩⟩, ⟨.polynomial 77, [110, 16, 34], ⟨256, true, (217677/500000)⟩⟩, ⟨.polynomial 78, [111, 48, 30], ⟨259, true, (545211/1000000)⟩⟩]
def state43 : List Endpoint := [⟨259, true, (545211/1000000)⟩, ⟨256, true, (217677/500000)⟩, ⟨125, true, (329121/500000)⟩, ⟨246, true, (209889/500000)⟩, ⟨124, true, (593557/1000000)⟩, ⟨89, true, (451701/1000000)⟩, ⟨79, true, (359763/1000000)⟩, ⟨17, true, (156113/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨259, true, (545211/1000000)⟩, ⟨256, true, (217677/500000)⟩, ⟨125, true, (329121/500000)⟩, ⟨246, true, (209889/500000)⟩, ⟨124, true, (593557/1000000)⟩, ⟨89, true, (451701/1000000)⟩, ⟨79, true, (359763/1000000)⟩, ⟨17, true, (156113/500000)⟩, ⟨49, true, (91247/200000)⟩, ⟨39, true, (439227/1000000)⟩, ⟨37, false, (159451/500000)⟩, ⟨38, true, (12881/31250)⟩, ⟨34, true, (19111/40000)⟩, ⟨29, true, (72001/200000)⟩, ⟨28, true, (384363/1000000)⟩, ⟨12, true, (4757/15625)⟩, ⟨25, true, (474133/1000000)⟩, ⟨24, true, (446003/1000000)⟩, ⟨267, true, (150873/1000000)⟩, ⟨127, true, (104117/500000)⟩, ⟨27, true, (188141/1000000)⟩, ⟨478, true, (49977/500000)⟩, ⟨167, true, (63113/500000)⟩, ⟨147, false, (21151/40000)⟩, ⟨378, true, (145909/1000000)⟩, ⟨179, true, (27819/250000)⟩, ⟨17, false, (7397/15625)⟩, ⟨678, true, (114983/1000000)⟩, ⟨579, true, (291567/1000000)⟩, ⟨157, true, (22313/62500)⟩, ⟨479, true, (66749/250000)⟩, ⟨147, true, (55121/200000)⟩, ⟨467, true, (159187/1000000)⟩, ⟨457, true, (65107/500000)⟩, ⟨369, true, (206423/1000000)⟩, ⟨367, true, (117363/1000000)⟩, ⟨347, true, (39087/250000)⟩, ⟨345, false, (403131/1000000)⟩, ⟨13, true, (107683/250000)⟩, ⟨18, true, (202173/500000)⟩, ⟨59, true, (450583/1000000)⟩, ⟨14, true, (209681/500000)⟩, ⟨137, true, (23627/200000)⟩, ⟨37, true, (173283/1000000)⟩, ⟨278, true, (51611/500000)⟩, ⟨258, true, (175937/1000000)⟩, ⟨178, true, (206539/1000000)⟩, ⟨357, true, (135899/1000000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 31, 32, 33, 34, 37, 38, 42, 43, 45, 46, 47, 52, 53, 54, 59, 60, 62, 64, 66, 68, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 79, [19, 44, 46], ⟨128, true, (103599/200000)⟩⟩, ⟨.polynomial 80, [19, 45, 28], ⟨268, true, (184539/500000)⟩⟩, ⟨.polynomial 81, [38, 44, 33], ⟨134, true, (68761/125000)⟩⟩, ⟨.polynomial 108, [39, 38, 35], ⟨346, true, (216449/500000)⟩⟩, ⟨.polynomial 82, [40, 77, 34], ⟨349, true, (64543/125000)⟩⟩, ⟨.polynomial 109, [52, 47, 34], ⟨135, true, (305521/500000)⟩⟩, ⟨.polynomial 83, [48, 30, 52], ⟨138, true, (470583/1000000)⟩⟩, ⟨.polynomial 84, [23, 90, 20, 95, 65], ⟨26, true, (121097/1000000)⟩⟩]
def state44 : List Endpoint := [⟨26, true, (121097/1000000)⟩, ⟨138, true, (470583/1000000)⟩, ⟨135, true, (305521/500000)⟩, ⟨349, true, (64543/125000)⟩, ⟨346, true, (216449/500000)⟩, ⟨134, true, (68761/125000)⟩, ⟨268, true, (184539/500000)⟩, ⟨128, true, (103599/200000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 4, [98, 91, 17, 96, 66], ⟨36, true, (70519/500000)⟩⟩, ⟨.polynomial 124, [100, 87, 26, 89, 71], ⟨234, true, (24041/250000)⟩⟩, ⟨.polynomial 125, [101, 55, 26, 90, 72], ⟨235, true, (5799/50000)⟩⟩, ⟨.polynomial 110, [90, 10, 89, 13, 68], ⟨258, true, (179153/1000000)⟩⟩, ⟨.polynomial 111, [103, 54, 50, 93, 22], ⟨123, true, (160063/1000000)⟩⟩, ⟨.polynomial 87, [104, 86, 22, 94, 23], ⟨239, true, (155211/1000000)⟩⟩, ⟨.polynomial 112, [89, 7, 88, 8, 68], ⟨358, true, (4463/31250)⟩⟩, ⟨.polynomial 113, [27, 86, 104, 89, 52], ⟨48, true, (156283/1000000)⟩⟩]
def state45 : List Endpoint := [⟨48, true, (156283/1000000)⟩, ⟨358, true, (4463/31250)⟩, ⟨239, true, (155211/1000000)⟩, ⟨123, true, (160063/1000000)⟩, ⟨258, true, (179153/1000000)⟩, ⟨235, true, (5799/50000)⟩, ⟨234, true, (24041/250000)⟩, ⟨36, true, (70519/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 10, [13, 87, 90, 88, 53], ⟨148, true, (31599/200000)⟩⟩, ⟨.polynomial 114, [13, 88, 91, 66, 54], ⟨468, true, (34177/250000)⟩⟩, ⟨.polynomial 88, [92, 88, 13, 89, 55], ⟨489, true, (35143/250000)⟩⟩, ⟨.polynomial 115, [57, 95, 105, 6, 82], ⟨136, true, (32481/250000)⟩⟩, ⟨.polynomial 89, [22, 86, 96, 87, 68], ⟨129, true, (158389/1000000)⟩⟩, ⟨.polynomial 116, [20, 88, 0, 89, 77], ⟨189, true, (107583/1000000)⟩⟩, ⟨.polynomial 12, [16, 88, 2, 89, 70], ⟨139, true, (156223/1000000)⟩⟩, ⟨.polynomial 15, [99, 63, 89, 39, 2, 111, 82], ⟨269, true, (3931/25000)⟩⟩]
def state46 : List Endpoint := [⟨269, true, (3931/25000)⟩, ⟨139, true, (156223/1000000)⟩, ⟨189, true, (107583/1000000)⟩, ⟨129, true, (158389/1000000)⟩, ⟨136, true, (32481/250000)⟩, ⟨489, true, (35143/250000)⟩, ⟨468, true, (34177/250000)⟩, ⟨148, true, (31599/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 126, [103, 110, 96, 16, 28, 112, 80], ⟨46, true, (337/3125)⟩⟩, ⟨.polynomial 118, [93, 17, 24, 113, 13, 111, 81], ⟨68, true, (116353/1000000)⟩⟩, ⟨.polynomial 17, [23, 108, 9, 69, 100, 33, 77], ⟨47, true, (77951/500000)⟩⟩, ⟨.polynomial 19, [16, 109, 104, 38, 108, 114, 89], ⟨357, true, (142533/1000000)⟩⟩, ⟨.polynomial 21, [109, 33, 101, 42, 14, 110, 88], ⟨279, true, (41317/250000)⟩⟩, ⟨.polynomial 23, [33, 112, 105, 37, 32, 114, 90], ⟨146, true, (245837/1000000)⟩⟩, ⟨.polynomial 24, [32, 113, 106, 70, 31, 115, 91], ⟨156, true, (129159/500000)⟩⟩, ⟨.polynomial 93, [107, 36, 29, 116, 30, 114, 92], ⟨168, true, (55989/250000)⟩⟩]
def state47 : List Endpoint := [⟨168, true, (55989/250000)⟩, ⟨156, true, (129159/500000)⟩, ⟨146, true, (245837/1000000)⟩, ⟨279, true, (41317/250000)⟩, ⟨357, true, (142533/1000000)⟩, ⟨47, true, (77951/500000)⟩, ⟨68, true, (116353/1000000)⟩, ⟨46, true, (337/3125)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 25, [73, 109, 39, 111, 5, 34, 96], ⟨147, true, (144071/500000)⟩⟩, ⟨.polynomial 26, [6, 33, 39, 112, 41, 110, 97], ⟨479, true, (280193/1000000)⟩⟩, ⟨.polynomial 27, [41, 22, 116, 36, 73, 111, 98], ⟨178, true, (44857/200000)⟩⟩, ⟨.polynomial 28, [117, 35, 40, 112, 41, 23, 99], ⟨789, true, (9111/40000)⟩⟩, ⟨.polynomial 119, [19, 25, 29, 115, 110, 38, 90], ⟨258, true, (38313/200000)⟩⟩, ⟨.polynomial 94, [62, 26, 110, 39, 14, 114, 92], ⟨137, true, (24169/200000)⟩⟩, ⟨.polynomial 127, [127, 57, 71, 53, 11, 40, 95], ⟨57, true, (42197/200000)⟩⟩, ⟨.polynomial 30, [14, 18, 122, 43, 47, 115, 102], ⟨469, true, (135627/500000)⟩⟩]
def state48 : List Endpoint := [⟨469, true, (135627/500000)⟩, ⟨57, true, (42197/200000)⟩, ⟨137, true, (24169/200000)⟩, ⟨258, true, (38313/200000)⟩, ⟨789, true, (9111/40000)⟩, ⟨178, true, (44857/200000)⟩, ⟨479, true, (280193/1000000)⟩, ⟨147, true, (144071/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨469, true, (135627/500000)⟩, ⟨57, true, (42197/200000)⟩, ⟨137, true, (24169/200000)⟩, ⟨258, true, (38313/200000)⟩, ⟨789, true, (9111/40000)⟩, ⟨178, true, (44857/200000)⟩, ⟨479, true, (280193/1000000)⟩, ⟨147, true, (144071/500000)⟩, ⟨168, true, (55989/250000)⟩, ⟨156, true, (129159/500000)⟩, ⟨146, true, (245837/1000000)⟩, ⟨279, true, (41317/250000)⟩, ⟨357, true, (142533/1000000)⟩, ⟨68, true, (116353/1000000)⟩, ⟨46, true, (337/3125)⟩, ⟨269, true, (3931/25000)⟩, ⟨139, true, (156223/1000000)⟩, ⟨189, true, (107583/1000000)⟩, ⟨129, true, (158389/1000000)⟩, ⟨489, true, (35143/250000)⟩, ⟨468, true, (34177/250000)⟩, ⟨148, true, (31599/200000)⟩, ⟨48, true, (156283/1000000)⟩, ⟨358, true, (4463/31250)⟩, ⟨239, true, (155211/1000000)⟩, ⟨123, true, (160063/1000000)⟩, ⟨234, true, (24041/250000)⟩, ⟨36, true, (70519/500000)⟩, ⟨26, true, (121097/1000000)⟩, ⟨138, true, (470583/1000000)⟩, ⟨349, true, (64543/125000)⟩, ⟨134, true, (68761/125000)⟩, ⟨128, true, (103599/200000)⟩, ⟨256, true, (217677/500000)⟩, ⟨125, true, (329121/500000)⟩, ⟨89, true, (451701/1000000)⟩, ⟨79, true, (359763/1000000)⟩, ⟨29, true, (72001/200000)⟩, ⟨25, true, (474133/1000000)⟩, ⟨267, true, (150873/1000000)⟩, ⟨127, true, (104117/500000)⟩, ⟨27, true, (188141/1000000)⟩, ⟨478, true, (49977/500000)⟩, ⟨167, true, (63113/500000)⟩, ⟨147, false, (21151/40000)⟩, ⟨378, true, (145909/1000000)⟩, ⟨17, false, (7397/15625)⟩, ⟨579, true, (291567/1000000)⟩, ⟨157, true, (22313/62500)⟩, ⟨467, true, (159187/1000000)⟩, ⟨457, true, (65107/500000)⟩, ⟨369, true, (206423/1000000)⟩, ⟨347, true, (39087/250000)⟩, ⟨13, true, (107683/250000)⟩, ⟨59, true, (450583/1000000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 35, 37, 39, 41, 42, 45, 46, 53, 56, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 72, 73, 74, 76, 78, 80, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 131] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 31, [94, 18, 89, 34, 54, 83, 70], ⟨569, true, (139339/500000)⟩⟩, ⟨.polynomial 33, [14, 19, 36, 84, 90, 33, 71], ⟨689, true, (64207/250000)⟩⟩, ⟨.polynomial 120, [77, 89, 31, 86, 25, 42, 62], ⟨278, true, (56569/500000)⟩⟩, ⟨.polynomial 96, [45, 56, 91, 34, 25, 5, 61], ⟨47, true, (163909/1000000)⟩⟩, ⟨.polynomial 34, [42, 84, 58, 91, 41, 16, 66], ⟨37, true, (187177/1000000)⟩⟩, ⟨.polynomial 97, [39, 85, 79, 92, 23, 17, 67], ⟨137, true, (31503/250000)⟩⟩, ⟨.polynomial 98, [91, 86, 56, 30, 90, 36, 65], ⟨247, true, (14529/125000)⟩⟩, ⟨.polynomial 128, [89, 12, 85, 1, 88, 55, 51], ⟨358, true, (145109/1000000)⟩⟩]
def state49 : List Endpoint := [⟨358, true, (145109/1000000)⟩, ⟨247, true, (14529/125000)⟩, ⟨137, true, (31503/250000)⟩, ⟨37, true, (187177/1000000)⟩, ⟨47, true, (163909/1000000)⟩, ⟨278, true, (56569/500000)⟩, ⟨689, true, (64207/250000)⟩, ⟨569, true, (139339/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 40, [49, 9, 92], ⟨25, true, (246063/500000)⟩⟩, ⟨.polynomial 41, [37, 98, 24], ⟨29, true, (371337/1000000)⟩⟩, ⟨.polynomial 121, [5, 6, 62], ⟨34, true, (253717/500000)⟩⟩, ⟨.polynomial 129, [6, 12, 23], ⟨35, true, (108139/200000)⟩⟩, ⟨.polynomial 42, [39, 101, 63], ⟨39, true, (440461/1000000)⟩⟩, ⟨.polynomial 43, [8, 101, 58], ⟨38, true, (213043/500000)⟩⟩, ⟨.polynomial 44, [28, 106, 24], ⟨14, true, (446677/1000000)⟩⟩, ⟨.polynomial 45, [29, 104, 15], ⟨49, true, (236047/500000)⟩⟩]
def state50 : List Endpoint := [⟨49, true, (236047/500000)⟩, ⟨14, true, (446677/1000000)⟩, ⟨38, true, (213043/500000)⟩, ⟨39, true, (440461/1000000)⟩, ⟨35, true, (108139/200000)⟩, ⟨34, true, (253717/500000)⟩, ⟨29, true, (371337/1000000)⟩, ⟨25, true, (246063/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 46, [110, 108, 25], ⟨15, true, (222159/500000)⟩⟩, ⟨.polynomial 47, [111, 106, 16], ⟨59, true, (232339/500000)⟩⟩, ⟨.polynomial 48, [110, 31, 26], ⟨18, true, (433309/1000000)⟩⟩, ⟨.polynomial 50, [32, 108, 17], ⟨89, true, (466181/1000000)⟩⟩, ⟨.polynomial 122, [13, 59, 69], ⟨246, true, (106573/250000)⟩⟩, ⟨.polynomial 51, [14, 32, 27], ⟨249, true, (561693/1000000)⟩⟩, ⟨.polynomial 56, [19, 33, 26], ⟨289, true, (506181/1000000)⟩⟩, ⟨.polynomial 100, [75, 17, 30], ⟨134, true, (285251/500000)⟩⟩]
def state51 : List Endpoint := [⟨134, true, (285251/500000)⟩, ⟨289, true, (506181/1000000)⟩, ⟨249, true, (561693/1000000)⟩, ⟨246, true, (106573/250000)⟩, ⟨89, true, (466181/1000000)⟩, ⟨18, true, (433309/1000000)⟩, ⟨59, true, (232339/500000)⟩, ⟨15, true, (222159/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 57, [76, 104, 30], ⟨349, true, (529541/1000000)⟩⟩, ⟨.polynomial 101, [37, 19, 73], ⟨135, true, (625553/1000000)⟩⟩, ⟨.polynomial 59, [38, 106, 73], ⟨359, true, (5271/10000)⟩⟩, ⟨.polynomial 60, [72, 107, 31], ⟨389, true, (116671/250000)⟩⟩, ⟨.polynomial 64, [1, 85], ⟨589, true, (85789/500000)⟩⟩, ⟨.polynomial 65, [12], ⟨13, true, (222159/500000)⟩⟩, ⟨.polynomial 103, [4], ⟨345, false, (374447/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [102, 115, 32, 72, 20, 57, 113], ⟨347, true, (82023/500000)⟩⟩]
def state52 : List Endpoint := [⟨347, true, (82023/500000)⟩, ⟨345, false, (374447/1000000)⟩, ⟨13, true, (222159/500000)⟩, ⟨589, true, (85789/500000)⟩, ⟨389, true, (116671/250000)⟩, ⟨359, true, (5271/10000)⟩, ⟨135, true, (625553/1000000)⟩, ⟨349, true, (529541/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [103, 116, 33, 73, 18, 118, 24], ⟨378, true, (76051/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [104, 117, 34, 74, 124, 51, 107], ⟨179, true, (56497/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [104, 117, 126, 62, 4, 59], ⟨136, true, (8307/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [105, 118, 127, 63, 30, 122, 29], ⟨367, true, (30791/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [106, 119, 128, 64, 23, 60, 52], ⟨369, true, (218231/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [107, 120, 129, 65, 21, 15, 113], ⟨469, true, (3493/12500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [108, 121, 130, 66, 131, 41, 113], ⟨568, true, (907/4000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [109, 122, 131, 67, 75, 50, 5], ⟨679, true, (178757/1000000)⟩⟩]
def state53 : List Endpoint := [⟨679, true, (178757/1000000)⟩, ⟨568, true, (907/4000)⟩, ⟨469, true, (3493/12500)⟩, ⟨369, true, (218231/1000000)⟩, ⟨367, true, (30791/250000)⟩, ⟨136, true, (8307/62500)⟩, ⟨179, true, (56497/500000)⟩, ⟨378, true, (76051/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨679, true, (178757/1000000)⟩, ⟨568, true, (907/4000)⟩, ⟨469, true, (3493/12500)⟩, ⟨369, true, (218231/1000000)⟩, ⟨367, true, (30791/250000)⟩, ⟨136, true, (8307/62500)⟩, ⟨378, true, (76051/500000)⟩, ⟨347, true, (82023/500000)⟩, ⟨345, false, (374447/1000000)⟩, ⟨13, true, (222159/500000)⟩, ⟨589, true, (85789/500000)⟩, ⟨389, true, (116671/250000)⟩, ⟨359, true, (5271/10000)⟩, ⟨135, true, (625553/1000000)⟩, ⟨349, true, (529541/1000000)⟩, ⟨134, true, (285251/500000)⟩, ⟨289, true, (506181/1000000)⟩, ⟨246, true, (106573/250000)⟩, ⟨89, true, (466181/1000000)⟩, ⟨18, true, (433309/1000000)⟩, ⟨59, true, (232339/500000)⟩, ⟨15, true, (222159/500000)⟩, ⟨49, true, (236047/500000)⟩, ⟨14, true, (446677/1000000)⟩, ⟨35, true, (108139/200000)⟩, ⟨29, true, (371337/1000000)⟩, ⟨25, true, (246063/500000)⟩, ⟨358, true, (145109/1000000)⟩, ⟨247, true, (14529/125000)⟩, ⟨137, true, (31503/250000)⟩, ⟨37, true, (187177/1000000)⟩, ⟨47, true, (163909/1000000)⟩, ⟨278, true, (56569/500000)⟩, ⟨569, true, (139339/500000)⟩, ⟨57, true, (42197/200000)⟩, ⟨258, true, (38313/200000)⟩, ⟨178, true, (44857/200000)⟩, ⟨156, true, (129159/500000)⟩, ⟨279, true, (41317/250000)⟩, ⟨357, true, (142533/1000000)⟩, ⟨68, true, (116353/1000000)⟩, ⟨46, true, (337/3125)⟩, ⟨269, true, (3931/25000)⟩, ⟨189, true, (107583/1000000)⟩, ⟨129, true, (158389/1000000)⟩, ⟨489, true, (35143/250000)⟩, ⟨468, true, (34177/250000)⟩, ⟨148, true, (31599/200000)⟩, ⟨123, true, (160063/1000000)⟩, ⟨26, true, (121097/1000000)⟩, ⟨256, true, (217677/500000)⟩, ⟨125, true, (329121/500000)⟩, ⟨267, true, (150873/1000000)⟩, ⟨127, true, (104117/500000)⟩, ⟨27, true, (188141/1000000)⟩, ⟨167, true, (63113/500000)⟩, ⟨17, false, (7397/15625)⟩, ⟨156, false, (441099/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 43, 45, 49, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 65, 68, 73, 74, 79, 80, 81, 83, 86, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [72, 84, 93, 49, 18, 16, 43], ⟨689, true, (274101/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [72, 33, 90, 55, 96, 87, 80], ⟨457, true, (33061/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [73, 34, 91, 56, 43, 19, 48], ⟨467, true, (7003/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,6, false⟩, [74, 35, 92, 57, 97, 53, 4], ⟨567, true, (101177/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 2,5, true⟩, [74, 46, 94, 53, 77, 68], ⟨256, false, (299271/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [74, 11, 94, 35, 28, 20, 52], ⟨147, true, (152743/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,9, false⟩, [75, 12, 95, 36, 28, 20, 51], ⟨479, true, (14791/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [76, 13, 96, 37, 28, 20, 84], ⟨157, true, (183821/500000)⟩⟩]
def state54 : List Endpoint := [⟨157, true, (183821/500000)⟩, ⟨479, true, (14791/50000)⟩, ⟨147, true, (152743/500000)⟩, ⟨256, false, (299271/500000)⟩, ⟨567, true, (101177/500000)⟩, ⟨467, true, (7003/40000)⟩, ⟨457, true, (33061/250000)⟩, ⟨689, true, (274101/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [77, 14, 97, 38, 28, 20, 18], ⟨579, true, (310773/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 0,3, false⟩, [77, 46, 102, 103, 33, 18], ⟨36, true, (143/1000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [77, 43, 100, 104, 36, 35], ⟨26, true, (25071/200000)⟩⟩, ⟨.barycentric ⟨(0,7,1), 6, 2,3, false⟩, [67, 66, 102, 104, 107, 59, 99], ⟨236, true, (53087/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,4, false⟩, [77, 4, 65, 97, 86, 107, 35], ⟨47, false, (330207/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,6), 7, 1,9, true⟩, [8, 9, 65, 98, 57, 89, 88], ⟨179, true, (57553/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 7, 3,8, false⟩, [78, 5, 52, 99, 101, 41, 25], ⟨378, true, (9507/62500)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [77, 7, 44, 54, 97, 94, 62], ⟨478, true, (51897/500000)⟩⟩]
def state55 : List Endpoint := [⟨478, true, (51897/500000)⟩, ⟨378, true, (9507/62500)⟩, ⟨179, true, (57553/500000)⟩, ⟨47, false, (330207/1000000)⟩, ⟨236, true, (53087/500000)⟩, ⟨26, true, (25071/200000)⟩, ⟨36, true, (143/1000)⟩, ⟨579, true, (310773/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [77, 7, 97, 55, 112, 42, 41], ⟨27, true, (98839/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [78, 8, 98, 56, 65, 68, 61], ⟨127, true, (111233/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [79, 9, 99, 57, 6, 68, 60], ⟨267, true, (157827/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [80, 10, 100, 58, 24, 56, 94], ⟨167, true, (65433/500000)⟩⟩, ⟨.polynomial 66, [3, 54, 105], ⟨25, true, (501663/1000000)⟩⟩, ⟨.polynomial 0, [10, 114, 105], ⟨12, true, (62271/200000)⟩⟩, ⟨.polynomial 1, [5, 111, 54], ⟨28, true, (50477/125000)⟩⟩, ⟨.polynomial 104, [12, 113, 65], ⟨29, true, (75119/200000)⟩⟩]
def state56 : List Endpoint := [⟨29, true, (75119/200000)⟩, ⟨28, true, (50477/125000)⟩, ⟨12, true, (62271/200000)⟩, ⟨25, true, (501663/1000000)⟩, ⟨167, true, (65433/500000)⟩, ⟨267, true, (157827/1000000)⟩, ⟨127, true, (111233/500000)⟩, ⟨27, true, (98839/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨29, true, (75119/200000)⟩, ⟨28, true, (50477/125000)⟩, ⟨12, true, (62271/200000)⟩, ⟨25, true, (501663/1000000)⟩, ⟨167, true, (65433/500000)⟩, ⟨267, true, (157827/1000000)⟩, ⟨127, true, (111233/500000)⟩, ⟨27, true, (98839/500000)⟩, ⟨478, true, (51897/500000)⟩, ⟨378, true, (9507/62500)⟩, ⟨179, true, (57553/500000)⟩, ⟨47, false, (330207/1000000)⟩, ⟨36, true, (143/1000)⟩, ⟨579, true, (310773/1000000)⟩, ⟨157, true, (183821/500000)⟩, ⟨479, true, (14791/50000)⟩, ⟨147, true, (152743/500000)⟩, ⟨567, true, (101177/500000)⟩, ⟨467, true, (7003/40000)⟩, ⟨457, true, (33061/250000)⟩, ⟨689, true, (274101/1000000)⟩, ⟨679, true, (178757/1000000)⟩, ⟨469, true, (3493/12500)⟩, ⟨369, true, (218231/1000000)⟩, ⟨367, true, (30791/250000)⟩, ⟨347, true, (82023/500000)⟩, ⟨345, false, (374447/1000000)⟩, ⟨13, true, (222159/500000)⟩, ⟨18, true, (433309/1000000)⟩, ⟨59, true, (232339/500000)⟩, ⟨15, true, (222159/500000)⟩, ⟨247, true, (14529/125000)⟩, ⟨137, true, (31503/250000)⟩, ⟨37, true, (187177/1000000)⟩, ⟨47, true, (163909/1000000)⟩, ⟨278, true, (56569/500000)⟩, ⟨258, true, (38313/200000)⟩, ⟨178, true, (44857/200000)⟩, ⟨279, true, (41317/250000)⟩, ⟨357, true, (142533/1000000)⟩, ⟨68, true, (116353/1000000)⟩, ⟨46, true, (337/3125)⟩, ⟨129, true, (158389/1000000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 31, 32, 33, 43, 44, 45, 52, 53, 54, 55, 56, 59, 60, 62, 63, 64, 65, 68, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 105, [33, 34, 25], ⟨34, true, (128783/250000)⟩⟩, ⟨.polynomial 67, [34, 76, 10], ⟨38, true, (432289/1000000)⟩⟩, ⟨.polynomial 67, [57, 77, 11], ⟨37, false, (312699/1000000)⟩⟩, ⟨.polynomial 68, [15, 79, 26], ⟨39, true, (454231/1000000)⟩⟩, ⟨.polynomial 70, [45, 80, 26], ⟨49, true, (12007/25000)⟩⟩, ⟨.polynomial 72, [84, 82, 9], ⟨17, true, (158433/500000)⟩⟩, ⟨.polynomial 74, [83, 82, 27], ⟨79, true, (364757/1000000)⟩⟩, ⟨.polynomial 75, [47, 83, 27], ⟨89, true, (241727/500000)⟩⟩]
def state57 : List Endpoint := [⟨89, true, (241727/500000)⟩, ⟨79, true, (364757/1000000)⟩, ⟨17, true, (158433/500000)⟩, ⟨49, true, (12007/25000)⟩, ⟨39, true, (454231/1000000)⟩, ⟨37, false, (312699/1000000)⟩, ⟨38, true, (432289/1000000)⟩, ⟨34, true, (128783/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 106, [39, 14, 24], ⟨124, true, (80523/125000)⟩⟩, ⟨.polynomial 76, [40, 14, 27], ⟨246, true, (224567/500000)⟩⟩, ⟨.polynomial 3, [81, 16, 24], ⟨125, true, (170777/250000)⟩⟩, ⟨.polynomial 77, [82, 16, 28], ⟨256, true, (453181/1000000)⟩⟩, ⟨.polynomial 78, [83, 50, 25], ⟨259, true, (569041/1000000)⟩⟩, ⟨.polynomial 79, [19, 48, 50], ⟨128, true, (559889/1000000)⟩⟩, ⟨.polynomial 81, [39, 46, 30], ⟨134, true, (74443/125000)⟩⟩, ⟨.polynomial 108, [40, 39, 33], ⟨346, true, (92457/200000)⟩⟩]
def state58 : List Endpoint := [⟨346, true, (92457/200000)⟩, ⟨134, true, (74443/125000)⟩, ⟨128, true, (559889/1000000)⟩, ⟨259, true, (569041/1000000)⟩, ⟨256, true, (453181/1000000)⟩, ⟨125, true, (170777/250000)⟩, ⟨246, true, (224567/500000)⟩, ⟨124, true, (80523/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 82, [41, 83, 31], ⟨349, true, (276433/500000)⟩⟩, ⟨.polynomial 109, [56, 49, 31], ⟨135, true, (636187/1000000)⟩⟩, ⟨.polynomial 83, [50, 27, 55], ⟨138, true, (502409/1000000)⟩⟩, ⟨.polynomial 84, [22, 95, 19, 99, 72], ⟨26, true, (63679/500000)⟩⟩, ⟨.polynomial 125, [102, 56, 23, 93, 77], ⟨235, true, (773/6250)⟩⟩, ⟨.polynomial 111, [103, 53, 48, 95, 18], ⟨123, true, (84811/500000)⟩⟩, ⟨.polynomial 87, [104, 89, 18, 96, 19], ⟨239, true, (2543/15625)⟩⟩, ⟨.polynomial 130, [1, 91, 96, 8, 69], ⟨234, true, (103131/1000000)⟩⟩]
def state59 : List Endpoint := [⟨234, true, (103131/1000000)⟩, ⟨239, true, (2543/15625)⟩, ⟨123, true, (84811/500000)⟩, ⟨235, true, (773/6250)⟩, ⟨26, true, (63679/500000)⟩, ⟨138, true, (502409/1000000)⟩, ⟨135, true, (636187/1000000)⟩, ⟨349, true, (276433/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 113, [23, 89, 105, 92, 50], ⟨48, true, (177533/1000000)⟩⟩, ⟨.polynomial 10, [10, 90, 93, 91, 51], ⟨148, true, (45347/250000)⟩⟩, ⟨.polynomial 114, [10, 91, 94, 70, 52], ⟨468, true, (154479/1000000)⟩⟩, ⟨.polynomial 115, [54, 97, 106, 5, 85], ⟨136, true, (67507/500000)⟩⟩, ⟨.polynomial 131, [19, 90, 70, 94, 79], ⟨149, true, (24737/250000)⟩⟩, ⟨.polynomial 89, [18, 90, 99, 91, 72], ⟨129, true, (10227/62500)⟩⟩, ⟨.polynomial 116, [16, 92, 0, 93, 81], ⟨189, true, (113947/1000000)⟩⟩, ⟨.polynomial 12, [13, 92, 3, 93, 74], ⟨139, true, (162597/1000000)⟩⟩]
def state60 : List Endpoint := [⟨139, true, (162597/1000000)⟩, ⟨189, true, (113947/1000000)⟩, ⟨129, true, (10227/62500)⟩, ⟨149, true, (24737/250000)⟩, ⟨136, true, (67507/500000)⟩, ⟨468, true, (154479/1000000)⟩, ⟨148, true, (45347/250000)⟩, ⟨48, true, (177533/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 132, [105, 6, 18, 100, 78], ⟨248, true, (99911/1000000)⟩⟩, ⟨.polynomial 133, [7, 36, 19, 114, 0, 63, 85], ⟨58, true, (70919/250000)⟩⟩, ⟨.polynomial 15, [104, 63, 95, 37, 4, 114, 88], ⟨269, true, (41011/250000)⟩⟩, ⟨.polynomial 126, [107, 114, 101, 15, 26, 115, 86], ⟨46, true, (114601/1000000)⟩⟩, ⟨.polynomial 118, [99, 16, 22, 116, 72, 115, 87], ⟨68, true, (124437/1000000)⟩⟩, ⟨.polynomial 134, [109, 31, 103, 44, 26, 71, 89], ⟨57, true, (22569/100000)⟩⟩, ⟨.polynomial 135, [107, 113, 103, 71, 106, 0, 49], ⟨358, true, (2441/15625)⟩⟩, ⟨.polynomial 17, [24, 114, 13, 72, 107, 33, 85], ⟨47, true, (86091/500000)⟩⟩]
def state61 : List Endpoint := [⟨47, true, (86091/500000)⟩, ⟨358, true, (2441/15625)⟩, ⟨57, true, (22569/100000)⟩, ⟨68, true, (124437/1000000)⟩, ⟨46, true, (114601/1000000)⟩, ⟨269, true, (41011/250000)⟩, ⟨58, true, (70919/250000)⟩, ⟨248, true, (99911/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 19, [19, 115, 111, 38, 114, 6, 97], ⟨357, true, (74901/500000)⟩⟩, ⟨.polynomial 21, [115, 33, 108, 42, 18, 116, 96], ⟨279, true, (175063/1000000)⟩⟩, ⟨.polynomial 23, [33, 118, 112, 37, 32, 120, 98], ⟨146, true, (263239/1000000)⟩⟩, ⟨.polynomial 24, [32, 119, 113, 72, 31, 121, 99], ⟨156, true, (267817/1000000)⟩⟩, ⟨.polynomial 26, [4, 31, 37, 116, 39, 115, 103], ⟨479, true, (303571/1000000)⟩⟩, ⟨.polynomial 27, [39, 81, 120, 34, 73, 116, 104], ⟨178, true, (47689/200000)⟩⟩, ⟨.polynomial 28, [121, 33, 38, 117, 39, 82, 105], ⟨789, true, (389/1600)⟩⟩, ⟨.polynomial 119, [21, 26, 28, 119, 115, 36, 96], ⟨258, true, (102863/500000)⟩⟩]
def state62 : List Endpoint := [⟨258, true, (102863/500000)⟩, ⟨789, true, (389/1600)⟩, ⟨178, true, (47689/200000)⟩, ⟨479, true, (303571/1000000)⟩, ⟨156, true, (267817/1000000)⟩, ⟨146, true, (263239/1000000)⟩, ⟨279, true, (175063/1000000)⟩, ⟨357, true, (74901/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨258, true, (102863/500000)⟩, ⟨789, true, (389/1600)⟩, ⟨178, true, (47689/200000)⟩, ⟨479, true, (303571/1000000)⟩, ⟨156, true, (267817/1000000)⟩, ⟨146, true, (263239/1000000)⟩, ⟨279, true, (175063/1000000)⟩, ⟨357, true, (74901/500000)⟩, ⟨47, true, (86091/500000)⟩, ⟨358, true, (2441/15625)⟩, ⟨68, true, (124437/1000000)⟩, ⟨46, true, (114601/1000000)⟩, ⟨269, true, (41011/250000)⟩, ⟨139, true, (162597/1000000)⟩, ⟨189, true, (113947/1000000)⟩, ⟨129, true, (10227/62500)⟩, ⟨149, true, (24737/250000)⟩, ⟨468, true, (154479/1000000)⟩, ⟨148, true, (45347/250000)⟩, ⟨48, true, (177533/1000000)⟩, ⟨234, true, (103131/1000000)⟩, ⟨239, true, (2543/15625)⟩, ⟨123, true, (84811/500000)⟩, ⟨235, true, (773/6250)⟩, ⟨26, true, (63679/500000)⟩, ⟨138, true, (502409/1000000)⟩, ⟨349, true, (276433/500000)⟩, ⟨134, true, (74443/125000)⟩, ⟨128, true, (559889/1000000)⟩, ⟨256, true, (453181/1000000)⟩, ⟨125, true, (170777/250000)⟩, ⟨124, true, (80523/125000)⟩, ⟨89, true, (241727/500000)⟩, ⟨79, true, (364757/1000000)⟩, ⟨49, true, (12007/25000)⟩, ⟨29, true, (75119/200000)⟩, ⟨12, true, (62271/200000)⟩, ⟨25, true, (501663/1000000)⟩, ⟨267, true, (157827/1000000)⟩, ⟨127, true, (111233/500000)⟩, ⟨27, true, (98839/500000)⟩, ⟨478, true, (51897/500000)⟩, ⟨378, true, (9507/62500)⟩, ⟨179, true, (57553/500000)⟩, ⟨579, true, (310773/1000000)⟩, ⟨157, true, (183821/500000)⟩, ⟨467, true, (7003/40000)⟩, ⟨457, true, (33061/250000)⟩, ⟨347, true, (82023/500000)⟩, ⟨13, true, (222159/500000)⟩, ⟨59, true, (232339/500000)⟩, ⟨15, true, (222159/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 37, 39, 40, 41, 43, 48, 50, 51, 53, 54, 55, 56, 57, 58, 61, 62, 66, 67, 73, 75, 77, 78, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.polynomial 94, [43, 23, 76, 30, 13, 80, 59], ⟨137, true, (126619/1000000)⟩⟩, ⟨.polynomial 127, [91, 40, 48, 37, 9, 31, 62], ⟨57, true, (46643/200000)⟩⟩, ⟨.polynomial 136, [92, 30, 76, 38, 21, 32, 63], ⟨58, true, (300709/1000000)⟩⟩, ⟨.polynomial 30, [14, 18, 88, 34, 37, 82, 70], ⟨469, true, (291629/1000000)⟩⟩, ⟨.polynomial 31, [93, 19, 89, 34, 54, 83, 71], ⟨569, true, (288399/1000000)⟩⟩, ⟨.polynomial 33, [15, 20, 37, 84, 90, 33, 72], ⟨689, true, (55519/200000)⟩⟩, ⟨.polynomial 120, [78, 89, 31, 86, 15, 45, 63], ⟨278, true, (122431/1000000)⟩⟩, ⟨.polynomial 96, [48, 56, 91, 34, 26, 6, 62], ⟨47, true, (44921/250000)⟩⟩]
def state63 : List Endpoint := [⟨47, true, (44921/250000)⟩, ⟨278, true, (122431/1000000)⟩, ⟨689, true, (55519/200000)⟩, ⟨569, true, (288399/1000000)⟩, ⟨469, true, (291629/1000000)⟩, ⟨58, true, (300709/1000000)⟩, ⟨57, true, (46643/200000)⟩, ⟨137, true, (126619/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 34, [45, 84, 58, 91, 43, 15, 67], ⟨37, true, (49801/250000)⟩⟩, ⟨.polynomial 97, [39, 85, 80, 92, 24, 16, 68], ⟨137, true, (32951/250000)⟩⟩, ⟨.polynomial 98, [91, 86, 57, 31, 90, 36, 66], ⟨247, true, (122651/1000000)⟩⟩, ⟨.polynomial 137, [41, 3, 62, 0, 47, 58, 79], ⟨147, true, (158271/500000)⟩⟩, ⟨.polynomial 99, [93, 14, 87, 5, 42, 53, 73], ⟨578, true, (37609/250000)⟩⟩, ⟨.polynomial 40, [53, 11, 93], ⟨25, true, (523893/1000000)⟩⟩, ⟨.polynomial 41, [38, 99, 26], ⟨29, true, (192201/500000)⟩⟩, ⟨.polynomial 138, [81, 99, 8], ⟨27, false, (152917/500000)⟩⟩]
def state64 : List Endpoint := [⟨27, false, (152917/500000)⟩, ⟨29, true, (192201/500000)⟩, ⟨25, true, (523893/1000000)⟩, ⟨578, true, (37609/250000)⟩, ⟨147, true, (158271/500000)⟩, ⟨247, true, (122651/1000000)⟩, ⟨137, true, (32951/250000)⟩, ⟨37, true, (49801/250000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 121, [7, 8, 64], ⟨34, true, (271467/500000)⟩⟩, ⟨.polynomial 43, [8, 101, 59], ⟨38, true, (111079/250000)⟩⟩, ⟨.polynomial 44, [29, 106, 23], ⟨14, true, (11771/25000)⟩⟩, ⟨.polynomial 45, [30, 104, 15], ⟨49, true, (49923/100000)⟩⟩, ⟨.polynomial 46, [109, 108, 24], ⟨15, true, (453817/1000000)⟩⟩, ⟨.polynomial 47, [110, 106, 16], ⟨59, true, (474399/1000000)⟩⟩, ⟨.polynomial 50, [32, 107, 16], ⟨89, true, (61879/125000)⟩⟩, ⟨.polynomial 139, [12, 62, 11], ⟨124, true, (661659/1000000)⟩⟩]
def state65 : List Endpoint := [⟨124, true, (661659/1000000)⟩, ⟨89, true, (61879/125000)⟩, ⟨59, true, (474399/1000000)⟩, ⟨15, true, (453817/1000000)⟩, ⟨49, true, (49923/100000)⟩, ⟨14, true, (11771/25000)⟩, ⟨38, true, (111079/250000)⟩, ⟨34, true, (271467/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 122, [13, 62, 70], ⟨246, true, (455553/1000000)⟩⟩, ⟨.polynomial 51, [14, 31, 28], ⟨249, true, (120257/200000)⟩⟩, ⟨.polynomial 56, [19, 32, 27], ⟨289, true, (540619/1000000)⟩⟩, ⟨.polynomial 100, [75, 17, 15], ⟨134, true, (76549/125000)⟩⟩, ⟨.polynomial 101, [35, 18, 73], ⟨135, true, (20289/31250)⟩⟩, ⟨.polynomial 59, [36, 105, 73], ⟨359, true, (22143/40000)⟩⟩, ⟨.polynomial 140, [20, 72, 32], ⟨138, true, (522361/1000000)⟩⟩, ⟨.polynomial 64, [1, 85], ⟨589, true, (36039/200000)⟩⟩]
def state66 : List Endpoint := [⟨589, true, (36039/200000)⟩, ⟨138, true, (522361/1000000)⟩, ⟨359, true, (22143/40000)⟩, ⟨135, true, (20289/31250)⟩, ⟨134, true, (76549/125000)⟩, ⟨289, true, (540619/1000000)⟩, ⟨249, true, (120257/200000)⟩, ⟨246, true, (455553/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨589, true, (36039/200000)⟩, ⟨138, true, (522361/1000000)⟩, ⟨359, true, (22143/40000)⟩, ⟨135, true, (20289/31250)⟩, ⟨134, true, (76549/125000)⟩, ⟨289, true, (540619/1000000)⟩, ⟨249, true, (120257/200000)⟩, ⟨246, true, (455553/1000000)⟩, ⟨124, true, (661659/1000000)⟩, ⟨89, true, (61879/125000)⟩, ⟨59, true, (474399/1000000)⟩, ⟨15, true, (453817/1000000)⟩, ⟨49, true, (49923/100000)⟩, ⟨14, true, (11771/25000)⟩, ⟨38, true, (111079/250000)⟩, ⟨34, true, (271467/500000)⟩, ⟨27, false, (152917/500000)⟩, ⟨29, true, (192201/500000)⟩, ⟨25, true, (523893/1000000)⟩, ⟨578, true, (37609/250000)⟩, ⟨137, true, (32951/250000)⟩, ⟨37, true, (49801/250000)⟩, ⟨47, true, (44921/250000)⟩, ⟨278, true, (122431/1000000)⟩, ⟨569, true, (288399/1000000)⟩, ⟨58, true, (300709/1000000)⟩, ⟨57, true, (46643/200000)⟩, ⟨258, true, (102863/500000)⟩, ⟨789, true, (389/1600)⟩, ⟨178, true, (47689/200000)⟩, ⟨156, true, (267817/1000000)⟩, ⟨279, true, (175063/1000000)⟩, ⟨357, true, (74901/500000)⟩, ⟨358, true, (2441/15625)⟩, ⟨68, true, (124437/1000000)⟩, ⟨46, true, (114601/1000000)⟩, ⟨269, true, (41011/250000)⟩, ⟨189, true, (113947/1000000)⟩, ⟨129, true, (10227/62500)⟩, ⟨149, true, (24737/250000)⟩, ⟨468, true, (154479/1000000)⟩, ⟨148, true, (45347/250000)⟩, ⟨234, true, (103131/1000000)⟩, ⟨123, true, (84811/500000)⟩, ⟨235, true, (773/6250)⟩, ⟨26, true, (63679/500000)⟩, ⟨256, true, (453181/1000000)⟩, ⟨125, true, (170777/250000)⟩, ⟨79, true, (364757/1000000)⟩, ⟨127, true, (111233/500000)⟩, ⟨27, true, (98839/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 29, 30, 32, 33, 34, 36, 38, 39, 41, 42, 43, 44, 46, 47, 48, 49, 50, 52, 54, 55, 56, 61, 62, 65, 71, 72, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 65, [11], ⟨13, true, (453817/1000000)⟩⟩, ⟨.polynomial 103, [4], ⟨345, false, (10961/31250)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [68, 80, 28, 52, 17, 44, 78], ⟨347, true, (86747/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [69, 81, 29, 53, 17, 83, 36], ⟨378, true, (2476/15625)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [70, 82, 30, 54, 89, 42, 73], ⟨179, true, (116873/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,1, false⟩, [70, 82, 91, 50, 4, 48], ⟨136, true, (137103/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [71, 83, 92, 51, 27, 87, 26], ⟨367, true, (64021/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [72, 84, 93, 52, 19, 13, 46], ⟨469, true, (148723/500000)⟩⟩]
def state67 : List Endpoint := [⟨469, true, (148723/500000)⟩, ⟨367, true, (64021/500000)⟩, ⟨136, true, (137103/1000000)⟩, ⟨179, true, (116873/1000000)⟩, ⟨378, true, (2476/15625)⟩, ⟨347, true, (86747/500000)⟩, ⟨345, false, (10961/31250)⟩, ⟨13, true, (453817/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [73, 85, 94, 53, 33, 35, 78], ⟨568, true, (48209/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [74, 86, 95, 54, 57, 40, 4], ⟨679, true, (184183/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [75, 87, 96, 55, 19, 15, 47], ⟨689, true, (4556/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [75, 34, 93, 61, 99, 90, 83], ⟨457, true, (26829/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [76, 35, 94, 62, 47, 19, 52], ⟨467, true, (190553/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,1, false⟩, [77, 36, 95, 63, 24, 60, 83], ⟨157, true, (1179/3125)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,6, false⟩, [78, 37, 96, 64, 101, 60, 5], ⟨567, true, (213403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [77, 11, 97, 36, 28, 19, 56], ⟨147, true, (167737/500000)⟩⟩]
def state68 : List Endpoint := [⟨147, true, (167737/500000)⟩, ⟨567, true, (213403/1000000)⟩, ⟨157, true, (1179/3125)⟩, ⟨467, true, (190553/1000000)⟩, ⟨457, true, (26829/200000)⟩, ⟨689, true, (4556/15625)⟩, ⟨679, true, (184183/1000000)⟩, ⟨568, true, (48209/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [78, 12, 98, 37, 26, 18, 16], ⟨579, true, (40753/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [78, 47, 103, 104, 106, 61, 60], ⟨236, true, (108577/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [78, 42, 101, 105, 36, 35], ⟨26, true, (131863/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [79, 43, 102, 106, 101, 38, 47], ⟨678, true, (123133/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,4, false⟩, [78, 6, 69, 98, 87, 108, 33], ⟨47, false, (312201/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [79, 7, 70, 99, 86, 82], ⟨17, false, (234017/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [80, 8, 71, 100, 101, 30], ⟨247, true, (62279/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [81, 9, 72, 101, 103, 56, 24], ⟨378, true, (158751/1000000)⟩⟩]
def state69 : List Endpoint := [⟨378, true, (158751/1000000)⟩, ⟨247, true, (62279/500000)⟩, ⟨17, false, (234017/500000)⟩, ⟨47, false, (312201/1000000)⟩, ⟨678, true, (123133/1000000)⟩, ⟨26, true, (131863/1000000)⟩, ⟨236, true, (108577/1000000)⟩, ⟨579, true, (40753/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨378, true, (158751/1000000)⟩, ⟨247, true, (62279/500000)⟩, ⟨17, false, (234017/500000)⟩, ⟨47, false, (312201/1000000)⟩, ⟨678, true, (123133/1000000)⟩, ⟨26, true, (131863/1000000)⟩, ⟨236, true, (108577/1000000)⟩, ⟨579, true, (40753/125000)⟩, ⟨147, true, (167737/500000)⟩, ⟨567, true, (213403/1000000)⟩, ⟨157, true, (1179/3125)⟩, ⟨467, true, (190553/1000000)⟩, ⟨457, true, (26829/200000)⟩, ⟨689, true, (4556/15625)⟩, ⟨679, true, (184183/1000000)⟩, ⟨469, true, (148723/500000)⟩, ⟨367, true, (64021/500000)⟩, ⟨136, true, (137103/1000000)⟩, ⟨347, true, (86747/500000)⟩, ⟨345, false, (10961/31250)⟩, ⟨13, true, (453817/1000000)⟩, ⟨59, true, (474399/1000000)⟩, ⟨15, true, (453817/1000000)⟩, ⟨27, false, (152917/500000)⟩, ⟨29, true, (192201/500000)⟩, ⟨25, true, (523893/1000000)⟩, ⟨137, true, (32951/250000)⟩, ⟨37, true, (49801/250000)⟩, ⟨47, true, (44921/250000)⟩, ⟨278, true, (122431/1000000)⟩, ⟨57, true, (46643/200000)⟩, ⟨258, true, (102863/500000)⟩, ⟨178, true, (47689/200000)⟩, ⟨156, true, (267817/1000000)⟩, ⟨279, true, (175063/1000000)⟩, ⟨357, true, (74901/500000)⟩, ⟨68, true, (124437/1000000)⟩, ⟨46, true, (114601/1000000)⟩, ⟨269, true, (41011/250000)⟩, ⟨129, true, (10227/62500)⟩, ⟨148, true, (45347/250000)⟩, ⟨123, true, (84811/500000)⟩, ⟨256, true, (453181/1000000)⟩, ⟨125, true, (170777/250000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 34, 35, 40, 41, 42, 44, 45, 46, 47, 50, 51, 53, 54, 55, 56, 58, 59, 60, 62, 65, 67, 70, 71, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [48, 10, 26, 35, 67, 64, 40], ⟨478, true, (27107/250000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [48, 8, 67, 36, 82, 26, 25], ⟨27, true, (207131/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [49, 9, 68, 37, 43, 45, 41], ⟨127, true, (4643/20000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [50, 10, 69, 38, 9, 45, 41], ⟨267, true, (16359/100000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [51, 11, 70, 39, 21, 37, 65], ⟨167, true, (67381/500000)⟩⟩, ⟨.polynomial 66, [3, 35, 75], ⟨25, true, (266673/500000)⟩⟩, ⟨.polynomial 0, [11, 84, 75], ⟨12, true, (317863/1000000)⟩⟩, ⟨.polynomial 1, [5, 81, 36], ⟨28, true, (211281/500000)⟩⟩]
def state70 : List Endpoint := [⟨28, true, (211281/500000)⟩, ⟨12, true, (317863/1000000)⟩, ⟨25, true, (266673/500000)⟩, ⟨167, true, (67381/500000)⟩, ⟨267, true, (16359/100000)⟩, ⟨127, true, (4643/20000)⟩, ⟨27, true, (207131/1000000)⟩, ⟨478, true, (27107/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 104, [13, 83, 46], ⟨29, true, (388907/1000000)⟩⟩, ⟨.polynomial 105, [36, 37, 27], ⟨34, true, (276191/500000)⟩⟩, ⟨.polynomial 67, [37, 84, 10], ⟨38, true, (90191/200000)⟩⟩, ⟨.polynomial 67, [66, 85, 11], ⟨37, false, (15303/50000)⟩⟩, ⟨.polynomial 70, [49, 87, 27], ⟨49, true, (505047/1000000)⟩⟩, ⟨.polynomial 72, [91, 89, 8], ⟨17, true, (160381/500000)⟩⟩, ⟨.polynomial 74, [90, 89, 28], ⟨79, true, (370183/1000000)⟩⟩, ⟨.polynomial 75, [51, 90, 28], ⟨89, true, (509021/1000000)⟩⟩]
def state71 : List Endpoint := [⟨89, true, (509021/1000000)⟩, ⟨79, true, (370183/1000000)⟩, ⟨17, true, (160381/500000)⟩, ⟨49, true, (505047/1000000)⟩, ⟨37, false, (15303/50000)⟩, ⟨38, true, (90191/200000)⟩, ⟨34, true, (276191/500000)⟩, ⟨29, true, (388907/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 106, [17, 13, 24], ⟨124, true, (346091/500000)⟩⟩, ⟨.polynomial 76, [18, 13, 28], ⟨246, true, (478701/1000000)⟩⟩, ⟨.polynomial 3, [88, 15, 28], ⟨125, true, (70243/100000)⟩⟩, ⟨.polynomial 77, [89, 15, 28], ⟨256, true, (469993/1000000)⟩⟩, ⟨.polynomial 78, [90, 54, 27], ⟨259, true, (594087/1000000)⟩⟩, ⟨.polynomial 79, [18, 50, 53], ⟨128, true, (296513/500000)⟩⟩, ⟨.polynomial 80, [18, 51, 26], ⟨268, true, (204577/500000)⟩⟩, ⟨.polynomial 81, [41, 49, 31], ⟨134, true, (160193/250000)⟩⟩]
def state72 : List Endpoint := [⟨134, true, (160193/250000)⟩, ⟨268, true, (204577/500000)⟩, ⟨128, true, (296513/500000)⟩, ⟨259, true, (594087/1000000)⟩, ⟨256, true, (469993/1000000)⟩, ⟨125, true, (70243/100000)⟩, ⟨246, true, (478701/1000000)⟩, ⟨124, true, (346091/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 108, [42, 40, 35], ⟨346, true, (492089/1000000)⟩⟩, ⟨.polynomial 109, [60, 51, 35], ⟨135, true, (329443/500000)⟩⟩, ⟨.polynomial 141, [61, 92, 33], ⟨359, true, (284413/500000)⟩⟩, ⟨.polynomial 83, [53, 27, 59], ⟨138, true, (529/1000)⟩⟩, ⟨.polynomial 84, [22, 103, 19, 107, 81], ⟨26, true, (13389/100000)⟩⟩, ⟨.polynomial 125, [110, 60, 23, 101, 86], ⟨235, true, (131859/1000000)⟩⟩, ⟨.polynomial 6, [111, 64, 21, 103, 53], ⟨239, true, (34299/200000)⟩⟩, ⟨.polynomial 142, [102, 28, 14, 101, 82], ⟨247, true, (5207/40000)⟩⟩]
def state73 : List Endpoint := [⟨247, true, (5207/40000)⟩, ⟨239, true, (34299/200000)⟩, ⟨235, true, (131859/1000000)⟩, ⟨26, true, (13389/100000)⟩, ⟨138, true, (529/1000)⟩, ⟨359, true, (284413/500000)⟩, ⟨135, true, (329443/500000)⟩, ⟨346, true, (492089/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 111, [113, 58, 52, 105, 20], ⟨123, true, (177947/1000000)⟩⟩, ⟨.polynomial 130, [0, 100, 105, 9, 79], ⟨234, true, (110349/1000000)⟩⟩, ⟨.polynomial 112, [102, 6, 101, 8, 83], ⟨358, true, (78767/500000)⟩⟩, ⟨.polynomial 113, [25, 99, 115, 102, 54], ⟨48, true, (199403/1000000)⟩⟩, ⟨.polynomial 10, [12, 100, 103, 101, 55], ⟨148, true, (205633/1000000)⟩⟩, ⟨.polynomial 114, [12, 101, 104, 82, 56], ⟨468, true, (172817/1000000)⟩⟩, ⟨.polynomial 143, [3, 101, 11, 102, 57], ⟨589, true, (19259/100000)⟩⟩, ⟨.polynomial 144, [20, 2, 17, 104, 91], ⟨158, true, (51499/200000)⟩⟩]
def state74 : List Endpoint := [⟨158, true, (51499/200000)⟩, ⟨589, true, (19259/100000)⟩, ⟨468, true, (172817/1000000)⟩, ⟨148, true, (205633/1000000)⟩, ⟨48, true, (199403/1000000)⟩, ⟨358, true, (78767/500000)⟩, ⟨234, true, (110349/1000000)⟩, ⟨123, true, (177947/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨158, true, (51499/200000)⟩, ⟨589, true, (19259/100000)⟩, ⟨468, true, (172817/1000000)⟩, ⟨148, true, (205633/1000000)⟩, ⟨48, true, (199403/1000000)⟩, ⟨234, true, (110349/1000000)⟩, ⟨123, true, (177947/1000000)⟩, ⟨247, true, (5207/40000)⟩, ⟨239, true, (34299/200000)⟩, ⟨235, true, (131859/1000000)⟩, ⟨26, true, (13389/100000)⟩, ⟨138, true, (529/1000)⟩, ⟨134, true, (160193/250000)⟩, ⟨268, true, (204577/500000)⟩, ⟨128, true, (296513/500000)⟩, ⟨259, true, (594087/1000000)⟩, ⟨256, true, (469993/1000000)⟩, ⟨125, true, (70243/100000)⟩, ⟨246, true, (478701/1000000)⟩, ⟨124, true, (346091/500000)⟩, ⟨89, true, (509021/1000000)⟩, ⟨79, true, (370183/1000000)⟩, ⟨17, true, (160381/500000)⟩, ⟨49, true, (505047/1000000)⟩, ⟨37, false, (15303/50000)⟩, ⟨38, true, (90191/200000)⟩, ⟨29, true, (388907/1000000)⟩, ⟨28, true, (211281/500000)⟩, ⟨12, true, (317863/1000000)⟩, ⟨25, true, (266673/500000)⟩, ⟨267, true, (16359/100000)⟩, ⟨127, true, (4643/20000)⟩, ⟨27, true, (207131/1000000)⟩, ⟨478, true, (27107/250000)⟩, ⟨378, true, (158751/1000000)⟩, ⟨17, false, (234017/500000)⟩, ⟨47, false, (312201/1000000)⟩, ⟨579, true, (40753/125000)⟩, ⟨157, true, (1179/3125)⟩, ⟨467, true, (190553/1000000)⟩, ⟨457, true, (26829/200000)⟩, ⟨347, true, (86747/500000)⟩, ⟨13, true, (453817/1000000)⟩, ⟨59, true, (474399/1000000)⟩, ⟨15, true, (453817/1000000)⟩, ⟨137, true, (32951/250000)⟩, ⟨37, true, (49801/250000)⟩, ⟨47, true, (44921/250000)⟩, ⟨258, true, (102863/500000)⟩, ⟨129, true, (10227/62500)⟩, ⟨156, false, (441099/1000000)⟩, ⟨456, true, (159697/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38, 39, 40, 42, 43, 47, 50, 51, 52, 58, 60, 61, 62, 66, 67, 68, 71, 79, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 131, [19, 68, 49, 71, 57], ⟨149, true, (26311/250000)⟩⟩, ⟨.polynomial 89, [18, 68, 76, 69, 51], ⟨129, true, (83853/500000)⟩⟩, ⟨.polynomial 116, [16, 70, 0, 2, 59], ⟨189, true, (1871/15625)⟩⟩, ⟨.polynomial 132, [81, 6, 17, 76, 55], ⟨248, true, (21529/200000)⟩⟩, ⟨.polynomial 133, [7, 33, 18, 90, 0, 48, 62], ⟨58, true, (158911/500000)⟩⟩, ⟨.polynomial 15, [80, 48, 72, 34, 3, 90, 65], ⟨269, true, (170647/1000000)⟩⟩, ⟨.polynomial 126, [83, 90, 77, 16, 25, 91, 63], ⟨46, true, (121109/1000000)⟩⟩, ⟨.polynomial 118, [7, 17, 21, 92, 55, 91, 64], ⟨68, true, (132439/1000000)⟩⟩]
def state75 : List Endpoint := [⟨68, true, (132439/1000000)⟩, ⟨46, true, (121109/1000000)⟩, ⟨269, true, (170647/1000000)⟩, ⟨58, true, (158911/500000)⟩, ⟨248, true, (21529/200000)⟩, ⟨189, true, (1871/15625)⟩, ⟨129, true, (83853/500000)⟩, ⟨149, true, (26311/250000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 134, [85, 30, 79, 40, 25, 55, 66], ⟨57, true, (122161/500000)⟩⟩, ⟨.polynomial 135, [83, 89, 79, 55, 82, 0, 45], ⟨358, true, (174367/1000000)⟩⟩, ⟨.polynomial 17, [22, 90, 13, 56, 83, 32, 62], ⟨47, true, (47241/250000)⟩⟩, ⟨.polynomial 19, [20, 91, 87, 36, 90, 6, 74], ⟨357, true, (40171/250000)⟩⟩, ⟨.polynomial 21, [91, 32, 84, 39, 20, 92, 73], ⟨279, true, (45977/250000)⟩⟩, ⟨.polynomial 23, [32, 94, 88, 36, 31, 96, 75], ⟨146, true, (140179/500000)⟩⟩, ⟨.polynomial 24, [31, 95, 89, 57, 30, 97, 76], ⟨156, true, (8609/31250)⟩⟩, ⟨.polynomial 93, [90, 35, 28, 98, 29, 96, 77], ⟨168, true, (252801/1000000)⟩⟩]
def state76 : List Endpoint := [⟨168, true, (252801/1000000)⟩, ⟨156, true, (8609/31250)⟩, ⟨146, true, (140179/500000)⟩, ⟨279, true, (45977/250000)⟩, ⟨357, true, (40171/250000)⟩, ⟨47, true, (47241/250000)⟩, ⟨358, true, (174367/1000000)⟩, ⟨57, true, (122161/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 127, [102, 47, 56, 44, 5, 33, 74], ⟨57, true, (127231/500000)⟩⟩, ⟨.polynomial 30, [10, 15, 98, 36, 40, 92, 81], ⟨469, true, (77829/250000)⟩⟩, ⟨.polynomial 31, [103, 16, 99, 35, 61, 93, 82], ⟨569, true, (147841/500000)⟩⟩, ⟨.polynomial 33, [11, 17, 39, 94, 100, 33, 83], ⟨689, true, (294877/1000000)⟩⟩, ⟨.polynomial 145, [71, 34, 22, 37, 90, 95, 78], ⟨568, true, (10317/40000)⟩⟩, ⟨.polynomial 120, [21, 100, 32, 97, 11, 52, 75], ⟨278, true, (132401/1000000)⟩⟩, ⟨.polynomial 96, [55, 64, 102, 34, 26, 67, 74], ⟨47, true, (24471/125000)⟩⟩, ⟨.polynomial 34, [52, 95, 66, 102, 49, 11, 79], ⟨37, true, (212941/1000000)⟩⟩]
def state77 : List Endpoint := [⟨37, true, (212941/1000000)⟩, ⟨47, true, (24471/125000)⟩, ⟨278, true, (132401/1000000)⟩, ⟨568, true, (10317/40000)⟩, ⟨689, true, (294877/1000000)⟩, ⟨569, true, (147841/500000)⟩, ⟨469, true, (77829/250000)⟩, ⟨57, true, (127231/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 97, [41, 96, 92, 103, 22, 12, 80], ⟨137, true, (137573/1000000)⟩⟩, ⟨.polynomial 137, [42, 2, 69, 32, 53, 65, 90], ⟨147, true, (86677/250000)⟩⟩, ⟨.polynomial 146, [41, 3, 69, 33, 52, 66, 91], ⟨479, true, (333663/1000000)⟩⟩, ⟨.polynomial 147, [30, 15, 38, 67, 100, 65, 82], ⟨578, true, (80379/500000)⟩⟩, ⟨.polynomial 148, [115, 12, 106, 112, 53, 103, 91], ⟨136, true, (2843/20000)⟩⟩, ⟨.polynomial 149, [46, 109, 73, 7, 57, 1, 94], ⟨178, true, (63953/250000)⟩⟩, ⟨.polynomial 150, [45, 110, 73, 8, 56, 2, 95], ⟨789, true, (261711/1000000)⟩⟩, ⟨.polynomial 99, [108, 1, 102, 9, 48, 64, 89], ⟨578, true, (161667/1000000)⟩⟩]
def state78 : List Endpoint := [⟨578, true, (161667/1000000)⟩, ⟨789, true, (261711/1000000)⟩, ⟨178, true, (63953/250000)⟩, ⟨136, true, (2843/20000)⟩, ⟨578, true, (80379/500000)⟩, ⟨479, true, (333663/1000000)⟩, ⟨147, true, (86677/250000)⟩, ⟨137, true, (137573/1000000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨578, true, (161667/1000000)⟩, ⟨789, true, (261711/1000000)⟩, ⟨178, true, (63953/250000)⟩, ⟨136, true, (2843/20000)⟩, ⟨479, true, (333663/1000000)⟩, ⟨147, true, (86677/250000)⟩, ⟨137, true, (137573/1000000)⟩, ⟨37, true, (212941/1000000)⟩, ⟨47, true, (24471/125000)⟩, ⟨278, true, (132401/1000000)⟩, ⟨568, true, (10317/40000)⟩, ⟨689, true, (294877/1000000)⟩, ⟨569, true, (147841/500000)⟩, ⟨469, true, (77829/250000)⟩, ⟨57, true, (127231/500000)⟩, ⟨168, true, (252801/1000000)⟩, ⟨156, true, (8609/31250)⟩, ⟨146, true, (140179/500000)⟩, ⟨279, true, (45977/250000)⟩, ⟨357, true, (40171/250000)⟩, ⟨358, true, (174367/1000000)⟩, ⟨68, true, (132439/1000000)⟩, ⟨46, true, (121109/1000000)⟩, ⟨269, true, (170647/1000000)⟩, ⟨248, true, (21529/200000)⟩, ⟨189, true, (1871/15625)⟩, ⟨129, true, (83853/500000)⟩, ⟨149, true, (26311/250000)⟩, ⟨158, true, (51499/200000)⟩, ⟨589, true, (19259/100000)⟩, ⟨468, true, (172817/1000000)⟩, ⟨148, true, (205633/1000000)⟩, ⟨234, true, (110349/1000000)⟩, ⟨123, true, (177947/1000000)⟩, ⟨247, true, (5207/40000)⟩, ⟨235, true, (131859/1000000)⟩, ⟨26, true, (13389/100000)⟩, ⟨256, true, (469993/1000000)⟩, ⟨125, true, (70243/100000)⟩, ⟨79, true, (370183/1000000)⟩, ⟨37, false, (15303/50000)⟩, ⟨267, true, (16359/100000)⟩, ⟨127, true, (4643/20000)⟩, ⟨27, true, (207131/1000000)⟩, ⟨378, true, (158751/1000000)⟩, ⟨17, false, (234017/500000)⟩, ⟨579, true, (40753/125000)⟩, ⟨157, true, (1179/3125)⟩, ⟨467, true, (190553/1000000)⟩, ⟨347, true, (86747/500000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (5673/40000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 42, 48, 49, 53, 56, 62, 63, 64, 66, 67, 69, 70, 71, 73, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 40, [43, 14, 73], ⟨25, true, (554593/1000000)⟩⟩, ⟨.polynomial 41, [37, 79, 24], ⟨29, true, (397537/1000000)⟩⟩, ⟨.polynomial 138, [62, 79, 11], ⟨27, false, (36983/125000)⟩⟩, ⟨.polynomial 121, [10, 11, 52], ⟨34, true, (582203/1000000)⟩⟩, ⟨.polynomial 151, [44, 49, 10], ⟨13, false, (636521/1000000)⟩⟩, ⟨.polynomial 43, [12, 82, 49], ⟨38, true, (116173/250000)⟩⟩, ⟨.polynomial 44, [28, 87, 23], ⟨14, true, (494467/1000000)⟩⟩, ⟨.polynomial 45, [29, 85, 20], ⟨49, true, (21017/40000)⟩⟩]
def state79 : List Endpoint := [⟨49, true, (21017/40000)⟩, ⟨14, true, (494467/1000000)⟩, ⟨38, true, (116173/250000)⟩, ⟨13, false, (636521/1000000)⟩, ⟨34, true, (582203/1000000)⟩, ⟨27, false, (36983/125000)⟩, ⟨29, true, (397537/1000000)⟩, ⟨25, true, (554593/1000000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 46, [90, 89, 24], ⟨15, true, (28843/62500)⟩⟩, ⟨.polynomial 47, [91, 87, 21], ⟨59, true, (240841/500000)⟩⟩, ⟨.polynomial 48, [91, 31, 25], ⟨18, true, (2989/6250)⟩⟩, ⟨.polynomial 50, [32, 89, 22], ⟨89, true, (130079/250000)⟩⟩, ⟨.polynomial 139, [46, 54, 17], ⟨124, true, (709033/1000000)⟩⟩, ⟨.polynomial 122, [47, 54, 61], ⟨246, true, (242159/500000)⟩⟩, ⟨.polynomial 51, [48, 32, 18], ⟨249, true, (323873/500000)⟩⟩, ⟨.polynomial 56, [24, 33, 16], ⟨289, true, (28901/50000)⟩⟩]
def state80 : List Endpoint := [⟨289, true, (28901/50000)⟩, ⟨249, true, (323873/500000)⟩, ⟨246, true, (242159/500000)⟩, ⟨124, true, (709033/1000000)⟩, ⟨89, true, (130079/250000)⟩, ⟨18, true, (2989/6250)⟩, ⟨59, true, (240841/500000)⟩, ⟨15, true, (28843/62500)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 101, [35, 22, 63], ⟨135, true, (675537/1000000)⟩⟩, ⟨.polynomial 59, [36, 86, 63], ⟨359, true, (144927/250000)⟩⟩, ⟨.polynomial 140, [24, 62, 20], ⟨138, true, (69017/125000)⟩⟩, ⟨.polynomial 65, [10], ⟨13, true, (28843/62500)⟩⟩, ⟨.polynomial 65, [15], ⟨15, false, (636521/1000000)⟩⟩, ⟨.polynomial 103, [4], ⟨345, false, (324463/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [84, 95, 36, 65, 18, 54, 93], ⟨347, true, (36679/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [85, 96, 37, 66, 17, 98, 43], ⟨378, true, (167523/1000000)⟩⟩]
def state81 : List Endpoint := [⟨378, true, (167523/1000000)⟩, ⟨347, true, (36679/200000)⟩, ⟨345, false, (324463/1000000)⟩, ⟨15, false, (636521/1000000)⟩, ⟨13, true, (28843/62500)⟩, ⟨138, true, (69017/125000)⟩, ⟨359, true, (144927/250000)⟩, ⟨135, true, (675537/1000000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 1,9, true⟩, [86, 97, 38, 67, 104, 50, 89], ⟨179, true, (2411/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [86, 97, 106, 61, 17, 10, 52], ⟨469, true, (316951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [87, 98, 107, 62, 65, 44, 1], ⟨679, true, (189381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [88, 99, 108, 63, 15, 11, 52], ⟨689, true, (308617/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [88, 37, 105, 71, 111, 102, 95], ⟨457, true, (68093/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [89, 38, 106, 72, 22, 16, 60], ⟨147, true, (368809/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [90, 39, 107, 73, 52, 16, 60], ⟨467, true, (25807/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,1, false⟩, [91, 40, 108, 74, 22, 69, 59], ⟨157, true, (38869/100000)⟩⟩]
def state82 : List Endpoint := [⟨157, true, (38869/100000)⟩, ⟨467, true, (25807/125000)⟩, ⟨147, true, (368809/1000000)⟩, ⟨457, true, (68093/500000)⟩, ⟨689, true, (308617/1000000)⟩, ⟨679, true, (189381/1000000)⟩, ⟨469, true, (316951/1000000)⟩, ⟨179, true, (2411/20000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨157, true, (38869/100000)⟩, ⟨467, true, (25807/125000)⟩, ⟨147, true, (368809/1000000)⟩, ⟨457, true, (68093/500000)⟩, ⟨689, true, (308617/1000000)⟩, ⟨679, true, (189381/1000000)⟩, ⟨469, true, (316951/1000000)⟩, ⟨378, true, (167523/1000000)⟩, ⟨347, true, (36679/200000)⟩, ⟨345, false, (324463/1000000)⟩, ⟨15, false, (636521/1000000)⟩, ⟨13, true, (28843/62500)⟩, ⟨138, true, (69017/125000)⟩, ⟨359, true, (144927/250000)⟩, ⟨124, true, (709033/1000000)⟩, ⟨18, true, (2989/6250)⟩, ⟨59, true, (240841/500000)⟩, ⟨15, true, (28843/62500)⟩, ⟨14, true, (494467/1000000)⟩, ⟨27, false, (36983/125000)⟩, ⟨29, true, (397537/1000000)⟩, ⟨25, true, (554593/1000000)⟩, ⟨578, true, (161667/1000000)⟩, ⟨789, true, (261711/1000000)⟩, ⟨178, true, (63953/250000)⟩, ⟨136, true, (2843/20000)⟩, ⟨137, true, (137573/1000000)⟩, ⟨37, true, (212941/1000000)⟩, ⟨47, true, (24471/125000)⟩, ⟨278, true, (132401/1000000)⟩, ⟨568, true, (10317/40000)⟩, ⟨569, true, (147841/500000)⟩, ⟨57, true, (127231/500000)⟩, ⟨156, true, (8609/31250)⟩, ⟨279, true, (45977/250000)⟩, ⟨357, true, (40171/250000)⟩, ⟨358, true, (174367/1000000)⟩, ⟨68, true, (132439/1000000)⟩, ⟨46, true, (121109/1000000)⟩, ⟨269, true, (170647/1000000)⟩, ⟨248, true, (21529/200000)⟩, ⟨129, true, (83853/500000)⟩, ⟨589, true, (19259/100000)⟩, ⟨148, true, (205633/1000000)⟩, ⟨123, true, (177947/1000000)⟩, ⟨235, true, (131859/1000000)⟩, ⟨256, true, (469993/1000000)⟩, ⟨125, true, (70243/100000)⟩, ⟨127, true, (4643/20000)⟩, ⟨27, true, (207131/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 19, 21, 22, 23, 25, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 44, 46, 48, 50, 51, 52, 53, 54, 55, 56, 58, 61, 63, 65, 67, 69, 70, 74, 75, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 5,6, false⟩, [60, 29, 76, 49, 81, 46, 30], ⟨567, true, (45159/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [59, 8, 77, 28, 17, 14, 43], ⟨579, true, (21497/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [12, 35, 82, 83, 85, 47, 46], ⟨236, true, (6943/62500)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [60, 34, 80, 84, 24, 23], ⟨26, true, (138227/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [61, 35, 81, 85, 14, 69], ⟨156, false, (438203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 7,8, false⟩, [62, 36, 82, 86, 81, 27, 28], ⟨678, true, (127461/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,4, false⟩, [61, 6, 54, 78, 69, 88, 24], ⟨47, false, (4674/15625)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,1, false⟩, [62, 7, 55, 79, 68, 17], ⟨17, false, (231661/500000)⟩⟩]
def state83 : List Endpoint := [⟨17, false, (231661/500000)⟩, ⟨47, false, (4674/15625)⟩, ⟨678, true, (127461/1000000)⟩, ⟨156, false, (438203/1000000)⟩, ⟨26, true, (138227/1000000)⟩, ⟨236, true, (6943/62500)⟩, ⟨579, true, (21497/62500)⟩, ⟨567, true, (45159/200000)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [63, 8, 56, 80, 81, 22], ⟨247, true, (132083/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [64, 9, 57, 81, 83, 45, 21], ⟨378, true, (83999/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,1, true⟩, [65, 10, 58, 82, 66, 78], ⟨147, false, (488249/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [63, 11, 37, 46, 81, 78, 54], ⟨478, true, (114089/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [63, 10, 81, 47, 95, 33, 32], ⟨27, true, (218223/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [64, 11, 82, 48, 57, 60, 54], ⟨127, true, (30037/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,6, true⟩, [65, 12, 83, 49, 11, 60, 53], ⟨267, true, (169633/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [66, 13, 84, 50, 40, 48, 79], ⟨167, true, (139179/1000000)⟩⟩]
def state84 : List Endpoint := [⟨167, true, (139179/1000000)⟩, ⟨267, true, (169633/1000000)⟩, ⟨127, true, (30037/125000)⟩, ⟨27, true, (218223/1000000)⟩, ⟨478, true, (114089/1000000)⟩, ⟨147, false, (488249/1000000)⟩, ⟨378, true, (83999/500000)⟩, ⟨247, true, (132083/1000000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 123, [3, 44, 7], ⟨24, true, (273037/500000)⟩⟩, ⟨.polynomial 66, [4, 49, 89], ⟨25, true, (113137/200000)⟩⟩, ⟨.polynomial 0, [14, 98, 89], ⟨12, true, (324227/1000000)⟩⟩, ⟨.polynomial 1, [6, 95, 48], ⟨28, true, (55453/125000)⟩⟩, ⟨.polynomial 1, [80, 7, 96], ⟨278, false, (105021/500000)⟩⟩, ⟨.polynomial 104, [17, 98, 60], ⟨29, true, (200937/500000)⟩⟩, ⟨.polynomial 105, [49, 50, 30], ⟨34, true, (74013/125000)⟩⟩, ⟨.polynomial 67, [50, 99, 13], ⟨38, true, (473939/1000000)⟩⟩]
def state85 : List Endpoint := [⟨38, true, (473939/1000000)⟩, ⟨34, true, (74013/125000)⟩, ⟨29, true, (200937/500000)⟩, ⟨278, false, (105021/500000)⟩, ⟨28, true, (55453/125000)⟩, ⟨12, true, (324227/1000000)⟩, ⟨25, true, (113137/200000)⟩, ⟨24, true, (273037/500000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 67, [82, 100, 14], ⟨37, false, (296813/1000000)⟩⟩, ⟨.polynomial 70, [63, 102, 31], ⟨49, true, (26553/50000)⟩⟩, ⟨.polynomial 72, [106, 104, 10], ⟨17, true, (325179/1000000)⟩⟩, ⟨.polynomial 74, [105, 104, 32], ⟨79, true, (375381/1000000)⟩⟩, ⟨.polynomial 75, [65, 105, 32], ⟨89, true, (66757/125000)⟩⟩, ⟨.polynomial 106, [20, 15, 31], ⟨124, true, (185297/250000)⟩⟩, ⟨.polynomial 76, [21, 15, 31], ⟨246, true, (127043/250000)⟩⟩, ⟨.polynomial 3, [103, 17, 31], ⟨125, true, (360993/500000)⟩⟩]
def state86 : List Endpoint := [⟨125, true, (360993/500000)⟩, ⟨246, true, (127043/250000)⟩, ⟨124, true, (185297/250000)⟩, ⟨89, true, (66757/125000)⟩, ⟨79, true, (375381/1000000)⟩, ⟨17, true, (325179/1000000)⟩, ⟨49, true, (26553/50000)⟩, ⟨37, false, (296813/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def kept87 : List Endpoint := [⟨125, true, (360993/500000)⟩, ⟨246, true, (127043/250000)⟩, ⟨124, true, (185297/250000)⟩, ⟨89, true, (66757/125000)⟩, ⟨79, true, (375381/1000000)⟩, ⟨17, true, (325179/1000000)⟩, ⟨49, true, (26553/50000)⟩, ⟨37, false, (296813/1000000)⟩, ⟨38, true, (473939/1000000)⟩, ⟨34, true, (74013/125000)⟩, ⟨29, true, (200937/500000)⟩, ⟨278, false, (105021/500000)⟩, ⟨28, true, (55453/125000)⟩, ⟨12, true, (324227/1000000)⟩, ⟨25, true, (113137/200000)⟩, ⟨24, true, (273037/500000)⟩, ⟨267, true, (169633/1000000)⟩, ⟨127, true, (30037/125000)⟩, ⟨27, true, (218223/1000000)⟩, ⟨478, true, (114089/1000000)⟩, ⟨147, false, (488249/1000000)⟩, ⟨378, true, (83999/500000)⟩, ⟨17, false, (231661/500000)⟩, ⟨47, false, (4674/15625)⟩, ⟨678, true, (127461/1000000)⟩, ⟨156, false, (438203/1000000)⟩, ⟨579, true, (21497/62500)⟩, ⟨567, true, (45159/200000)⟩, ⟨157, true, (38869/100000)⟩, ⟨147, true, (368809/1000000)⟩, ⟨457, true, (68093/500000)⟩, ⟨347, true, (36679/200000)⟩, ⟨345, false, (324463/1000000)⟩, ⟨15, false, (636521/1000000)⟩, ⟨13, true, (28843/62500)⟩, ⟨18, true, (2989/6250)⟩, ⟨59, true, (240841/500000)⟩, ⟨15, true, (28843/62500)⟩, ⟨14, true, (494467/1000000)⟩, ⟨27, false, (36983/125000)⟩, ⟨178, true, (63953/250000)⟩, ⟨137, true, (137573/1000000)⟩, ⟨37, true, (212941/1000000)⟩, ⟨47, true, (24471/125000)⟩, ⟨278, true, (132401/1000000)⟩, ⟨279, true, (45977/250000)⟩, ⟨357, true, (40171/250000)⟩, ⟨358, true, (174367/1000000)⟩, ⟨248, true, (21529/200000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked87 : references state86 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 32, 34, 35, 40, 41, 42, 43, 47, 48, 49, 50, 51, 56, 58, 59, 60, 61, 66, 67, 68, 72, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115] = some kept87 := by decide +kernel

def steps87 : List Step := [⟨.polynomial 77, [71, 16, 27], ⟨256, true, (122107/250000)⟩⟩, ⟨.polynomial 78, [72, 46, 27], ⟨259, true, (31043/50000)⟩⟩, ⟨.polynomial 79, [19, 46, 42], ⟨128, true, (628509/1000000)⟩⟩, ⟨.polynomial 80, [19, 47, 27], ⟨268, true, (85899/200000)⟩⟩, ⟨.polynomial 81, [35, 45, 33], ⟨134, true, (689777/1000000)⟩⟩, ⟨.polynomial 109, [51, 46, 33], ⟨135, true, (686947/1000000)⟩⟩, ⟨.polynomial 141, [52, 74, 32], ⟨359, true, (149409/250000)⟩⟩, ⟨.polynomial 83, [48, 28, 47], ⟨138, true, (561383/1000000)⟩⟩]
def state87 : List Endpoint := [⟨138, true, (561383/1000000)⟩, ⟨359, true, (149409/250000)⟩, ⟨135, true, (686947/1000000)⟩, ⟨134, true, (689777/1000000)⟩, ⟨268, true, (85899/200000)⟩, ⟨128, true, (628509/1000000)⟩, ⟨259, true, (31043/50000)⟩, ⟨256, true, (122107/250000)⟩] ++ kept87
theorem checked87 : replayWithCorners facts clauses kept87 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 152, [67, 31, 23, 83, 26], ⟨48, false, (481821/1000000)⟩⟩, ⟨.polynomial 84, [23, 85, 19, 88, 65], ⟨26, true, (140467/1000000)⟩⟩, ⟨.polynomial 6, [91, 55, 20, 84, 49], ⟨239, true, (18413/100000)⟩⟩, ⟨.polynomial 142, [83, 28, 13, 82, 65], ⟨247, true, (68771/500000)⟩⟩, ⟨.polynomial 110, [84, 9, 60, 12, 67], ⟨258, true, (8853/40000)⟩⟩, ⟨.polynomial 111, [94, 54, 47, 87, 20], ⟨123, true, (93851/500000)⟩⟩, ⟨.polynomial 130, [0, 83, 87, 9, 63], ⟨234, true, (29567/250000)⟩⟩, ⟨.polynomial 153, [1, 62, 88, 9, 64], ⟨235, true, (140021/1000000)⟩⟩]
def state88 : List Endpoint := [⟨235, true, (140021/1000000)⟩, ⟨234, true, (29567/250000)⟩, ⟨123, true, (93851/500000)⟩, ⟨258, true, (8853/40000)⟩, ⟨247, true, (68771/500000)⟩, ⟨239, true, (18413/100000)⟩, ⟨26, true, (140467/1000000)⟩, ⟨48, false, (481821/1000000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 113, [25, 82, 96, 85, 48], ⟨48, true, (45389/200000)⟩⟩, ⟨.polynomial 113, [26, 83, 97, 86, 8], ⟨345, true, (152827/1000000)⟩⟩, ⟨.polynomial 10, [13, 84, 87, 85, 50], ⟨148, true, (11817/50000)⟩⟩, ⟨.polynomial 143, [66, 84, 12, 85, 51], ⟨589, true, (221277/1000000)⟩⟩, ⟨.polynomial 144, [20, 1, 17, 87, 75], ⟨158, true, (146521/500000)⟩⟩, ⟨.polynomial 89, [21, 84, 91, 85, 46], ⟨129, true, (43241/250000)⟩⟩, ⟨.polynomial 116, [19, 86, 0, 1, 76], ⟨189, true, (66449/500000)⟩⟩, ⟨.polynomial 154, [46, 34, 98, 11, 41], ⟨478, false, (114653/500000)⟩⟩]
def state89 : List Endpoint := [⟨478, false, (114653/500000)⟩, ⟨189, true, (66449/500000)⟩, ⟨129, true, (43241/250000)⟩, ⟨158, true, (146521/500000)⟩, ⟨589, true, (221277/1000000)⟩, ⟨148, true, (11817/50000)⟩, ⟨345, true, (152827/1000000)⟩, ⟨48, true, (45389/200000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 132, [97, 5, 21, 93, 73], ⟨248, true, (58283/500000)⟩⟩, ⟨.polynomial 133, [6, 39, 22, 105, 0, 62, 80], ⟨58, true, (44899/125000)⟩⟩, ⟨.polynomial 15, [96, 62, 89, 40, 4, 105, 59], ⟨269, true, (89149/500000)⟩⟩, ⟨.polynomial 126, [99, 105, 94, 17, 29, 106, 81], ⟨46, true, (63869/500000)⟩⟩, ⟨.polynomial 118, [7, 18, 25, 107, 15, 106, 82], ⟨68, true, (146367/1000000)⟩⟩, ⟨.polynomial 134, [101, 34, 96, 47, 29, 72, 84], ⟨57, true, (132163/500000)⟩⟩, ⟨.polynomial 155, [102, 105, 96, 48, 5, 0, 53], ⟨258, true, (113899/500000)⟩⟩, ⟨.polynomial 135, [13, 106, 97, 73, 100, 1, 54], ⟨358, true, (195893/1000000)⟩⟩]
def state90 : List Endpoint := [⟨358, true, (195893/1000000)⟩, ⟨258, true, (113899/500000)⟩, ⟨57, true, (132163/500000)⟩, ⟨68, true, (146367/1000000)⟩, ⟨46, true, (63869/500000)⟩, ⟨269, true, (89149/500000)⟩, ⟨58, true, (44899/125000)⟩, ⟨248, true, (58283/500000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 17, [27, 107, 13, 74, 101, 37, 81], ⟨47, true, (41947/200000)⟩⟩, ⟨.polynomial 156, [18, 108, 21, 41, 107, 16, 92], ⟨347, true, (46661/250000)⟩⟩, ⟨.polynomial 19, [18, 109, 105, 42, 108, 8, 93], ⟨357, true, (86811/500000)⟩⟩, ⟨.polynomial 21, [109, 38, 103, 47, 24, 110, 92], ⟨279, true, (1937/10000)⟩⟩, ⟨.polynomial 23, [38, 112, 106, 42, 37, 113, 94], ⟨146, true, (297837/1000000)⟩⟩, ⟨.polynomial 24, [37, 113, 107, 73, 36, 114, 95], ⟨156, true, (141531/500000)⟩⟩, ⟨.polynomial 157, [17, 48, 35, 74, 7, 115, 92], ⟨89, true, (26893/50000)⟩⟩, ⟨.polynomial 93, [109, 0, 35, 116, 36, 115, 97], ⟨168, true, (66741/250000)⟩⟩]
def state91 : List Endpoint := [⟨168, true, (66741/250000)⟩, ⟨89, true, (26893/50000)⟩, ⟨156, true, (141531/500000)⟩, ⟨146, true, (297837/1000000)⟩, ⟨279, true, (1937/10000)⟩, ⟨357, true, (86811/500000)⟩, ⟨347, true, (46661/250000)⟩, ⟨47, true, (41947/200000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨168, true, (66741/250000)⟩, ⟨156, true, (141531/500000)⟩, ⟨146, true, (297837/1000000)⟩, ⟨279, true, (1937/10000)⟩, ⟨357, true, (86811/500000)⟩, ⟨347, true, (46661/250000)⟩, ⟨47, true, (41947/200000)⟩, ⟨358, true, (195893/1000000)⟩, ⟨258, true, (113899/500000)⟩, ⟨68, true, (146367/1000000)⟩, ⟨46, true, (63869/500000)⟩, ⟨269, true, (89149/500000)⟩, ⟨248, true, (58283/500000)⟩, ⟨478, false, (114653/500000)⟩, ⟨189, true, (66449/500000)⟩, ⟨129, true, (43241/250000)⟩, ⟨158, true, (146521/500000)⟩, ⟨589, true, (221277/1000000)⟩, ⟨148, true, (11817/50000)⟩, ⟨345, true, (152827/1000000)⟩, ⟨48, true, (45389/200000)⟩, ⟨234, true, (29567/250000)⟩, ⟨123, true, (93851/500000)⟩, ⟨247, true, (68771/500000)⟩, ⟨26, true, (140467/1000000)⟩, ⟨138, true, (561383/1000000)⟩, ⟨134, true, (689777/1000000)⟩, ⟨259, true, (31043/50000)⟩, ⟨125, true, (360993/500000)⟩, ⟨79, true, (375381/1000000)⟩, ⟨17, true, (325179/1000000)⟩, ⟨37, false, (296813/1000000)⟩, ⟨38, true, (473939/1000000)⟩, ⟨29, true, (200937/500000)⟩, ⟨28, true, (55453/125000)⟩, ⟨12, true, (324227/1000000)⟩, ⟨25, true, (113137/200000)⟩, ⟨127, true, (30037/125000)⟩, ⟨27, true, (218223/1000000)⟩, ⟨478, true, (114089/1000000)⟩, ⟨147, false, (488249/1000000)⟩, ⟨378, true, (83999/500000)⟩, ⟨17, false, (231661/500000)⟩, ⟨579, true, (21497/62500)⟩, ⟨157, true, (38869/100000)⟩, ⟨457, true, (68093/500000)⟩, ⟨13, true, (28843/62500)⟩, ⟨18, true, (2989/6250)⟩, ⟨59, true, (240841/500000)⟩, ⟨15, true, (28843/62500)⟩, ⟨14, true, (494467/1000000)⟩, ⟨137, true, (137573/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 30, 32, 35, 38, 40, 44, 45, 47, 48, 50, 52, 53, 54, 57, 58, 59, 60, 61, 62, 66, 68, 70, 74, 75, 76, 77, 78, 81, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 27, [30, 8, 76, 28, 47, 72, 63], ⟨178, true, (67281/250000)⟩⟩, ⟨.polynomial 127, [81, 38, 46, 36, 7, 29, 59], ⟨57, true, (279519/1000000)⟩⟩, ⟨.polynomial 31, [81, 17, 79, 30, 50, 73, 64], ⟨569, true, (302741/1000000)⟩⟩, ⟨.polynomial 120, [19, 78, 28, 75, 10, 40, 57], ⟨278, true, (29489/200000)⟩⟩, ⟨.polynomial 96, [43, 50, 80, 30, 24, 55, 56], ⟨47, true, (214523/1000000)⟩⟩, ⟨.polynomial 34, [41, 74, 53, 80, 38, 9, 61], ⟨37, true, (56973/250000)⟩⟩, ⟨.polynomial 97, [34, 75, 72, 81, 21, 10, 62], ⟨137, true, (28851/200000)⟩⟩, ⟨.polynomial 137, [35, 2, 56, 30, 42, 52, 70], ⟨147, true, (380451/1000000)⟩⟩]
def state92 : List Endpoint := [⟨147, true, (380451/1000000)⟩, ⟨137, true, (28851/200000)⟩, ⟨37, true, (56973/250000)⟩, ⟨47, true, (214523/1000000)⟩, ⟨278, true, (29489/200000)⟩, ⟨569, true, (302741/1000000)⟩, ⟨57, true, (279519/1000000)⟩, ⟨178, true, (67281/250000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 147, [26, 12, 33, 53, 78, 52, 63], ⟨578, true, (177567/1000000)⟩⟩, ⟨.polynomial 158, [59, 0, 39, 76, 4, 25, 49], ⟨58, true, (370521/1000000)⟩⟩, ⟨.polynomial 148, [91, 10, 84, 88, 42, 81, 71], ⟨136, true, (74389/500000)⟩⟩, ⟨.polynomial 159, [84, 10, 78, 48, 23, 55, 51], ⟨258, true, (239541/1000000)⟩⟩, ⟨.polynomial 160, [0, 89, 2, 23, 46, 9, 75], ⟨689, true, (322671/1000000)⟩⟩, ⟨.polynomial 149, [41, 89, 62, 9, 48, 4, 76], ⟨178, true, (279363/1000000)⟩⟩, ⟨.polynomial 150, [41, 90, 62, 10, 47, 5, 77], ⟨789, true, (29003/100000)⟩⟩, ⟨.polynomial 40, [53, 13, 87], ⟨25, true, (295371/500000)⟩⟩]
def state93 : List Endpoint := [⟨25, true, (295371/500000)⟩, ⟨789, true, (29003/100000)⟩, ⟨178, true, (279363/1000000)⟩, ⟨689, true, (322671/1000000)⟩, ⟨258, true, (239541/1000000)⟩, ⟨136, true, (74389/500000)⟩, ⟨58, true, (370521/1000000)⟩, ⟨578, true, (177567/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.polynomial 41, [40, 93, 27], ⟨29, true, (82353/200000)⟩⟩, ⟨.polynomial 138, [78, 93, 13], ⟨27, false, (14041/50000)⟩⟩, ⟨.polynomial 121, [12, 13, 23], ⟨34, true, (629059/1000000)⟩⟩, ⟨.polynomial 151, [50, 61, 12], ⟨13, false, (15397/25000)⟩⟩, ⟨.polynomial 43, [14, 96, 61], ⟨38, true, (48889/100000)⟩⟩, ⟨.polynomial 44, [31, 99, 23], ⟨14, true, (20743/40000)⟩⟩, ⟨.polynomial 46, [101, 100, 23], ⟨15, true, (234531/500000)⟩⟩, ⟨.polynomial 47, [102, 100, 20], ⟨59, true, (488741/1000000)⟩⟩]
def state94 : List Endpoint := [⟨59, true, (488741/1000000)⟩, ⟨15, true, (234531/500000)⟩, ⟨14, true, (20743/40000)⟩, ⟨38, true, (48889/100000)⟩, ⟨13, false, (15397/25000)⟩, ⟨34, true, (629059/1000000)⟩, ⟨27, false, (14041/50000)⟩, ⟨29, true, (82353/200000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 50, [33, 101, 11], ⟨89, true, (281019/500000)⟩⟩, ⟨.polynomial 139, [48, 62, 17], ⟨124, true, (758289/1000000)⟩⟩, ⟨.polynomial 56, [22, 29, 11], ⟨289, true, (25247/40000)⟩⟩, ⟨.polynomial 101, [31, 20, 71], ⟨135, true, (706567/1000000)⟩⟩, ⟨.polynomial 59, [32, 97, 71], ⟨359, true, (305287/500000)⟩⟩, ⟨.polynomial 140, [22, 70, 15], ⟨138, true, (9244/15625)⟩⟩, ⟨.polynomial 161, [70, 43, 16], ⟨148, false, (27387/62500)⟩⟩, ⟨.polynomial 65, [8], ⟨13, true, (234531/500000)⟩⟩]
def state95 : List Endpoint := [⟨13, true, (234531/500000)⟩, ⟨148, false, (27387/62500)⟩, ⟨138, true, (9244/15625)⟩, ⟨359, true, (305287/500000)⟩, ⟨135, true, (706567/1000000)⟩, ⟨289, true, (25247/40000)⟩, ⟨124, true, (758289/1000000)⟩, ⟨89, true, (281019/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨13, true, (234531/500000)⟩, ⟨148, false, (27387/62500)⟩, ⟨138, true, (9244/15625)⟩, ⟨359, true, (305287/500000)⟩, ⟨135, true, (706567/1000000)⟩, ⟨289, true, (25247/40000)⟩, ⟨124, true, (758289/1000000)⟩, ⟨89, true, (281019/500000)⟩, ⟨59, true, (488741/1000000)⟩, ⟨15, true, (234531/500000)⟩, ⟨14, true, (20743/40000)⟩, ⟨38, true, (48889/100000)⟩, ⟨13, false, (15397/25000)⟩, ⟨34, true, (629059/1000000)⟩, ⟨27, false, (14041/50000)⟩, ⟨29, true, (82353/200000)⟩, ⟨25, true, (295371/500000)⟩, ⟨178, true, (279363/1000000)⟩, ⟨258, true, (239541/1000000)⟩, ⟨136, true, (74389/500000)⟩, ⟨137, true, (28851/200000)⟩, ⟨37, true, (56973/250000)⟩, ⟨47, true, (214523/1000000)⟩, ⟨278, true, (29489/200000)⟩, ⟨569, true, (302741/1000000)⟩, ⟨57, true, (279519/1000000)⟩, ⟨156, true, (141531/500000)⟩, ⟨279, true, (1937/10000)⟩, ⟨357, true, (86811/500000)⟩, ⟨358, true, (195893/1000000)⟩, ⟨68, true, (146367/1000000)⟩, ⟨269, true, (89149/500000)⟩, ⟨189, true, (66449/500000)⟩, ⟨129, true, (43241/250000)⟩, ⟨158, true, (146521/500000)⟩, ⟨589, true, (221277/1000000)⟩, ⟨148, true, (11817/50000)⟩, ⟨345, true, (152827/1000000)⟩, ⟨234, true, (29567/250000)⟩, ⟨123, true, (93851/500000)⟩, ⟨26, true, (140467/1000000)⟩, ⟨125, true, (360993/500000)⟩, ⟨79, true, (375381/1000000)⟩, ⟨127, true, (30037/125000)⟩, ⟨27, true, (218223/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨245, true, (7327547469/40000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 25, 26, 27, 28, 29, 30, 33, 35, 36, 39, 41, 43, 46, 47, 48, 49, 50, 51, 53, 54, 56, 60, 61, 69, 70, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.polynomial 65, [12], ⟨15, false, (15397/25000)⟩⟩, ⟨.polynomial 103, [38], ⟨135, false, (847173/1000000)⟩⟩, ⟨.polynomial 103, [6], ⟨345, false, (293433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [58, 67, 28, 47, 16, 41, 40], ⟨347, true, (198043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,8, false⟩, [59, 68, 29, 48, 15, 70, 33], ⟨378, true, (1789/10000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [59, 68, 75, 45, 12, 10, 37], ⟨689, true, (6737/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 0,3, true⟩, [59, 29, 74, 50, 79, 58], ⟨37, false, (70979/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [60, 30, 75, 51, 79, 72, 66], ⟨457, true, (2176/15625)⟩⟩]
def state96 : List Endpoint := [⟨457, true, (2176/15625)⟩, ⟨37, false, (70979/250000)⟩, ⟨689, true, (6737/20000)⟩, ⟨378, true, (1789/10000)⟩, ⟨347, true, (198043/1000000)⟩, ⟨345, false, (293433/1000000)⟩, ⟨135, false, (847173/1000000)⟩, ⟨15, false, (15397/25000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [61, 31, 76, 52, 18, 14, 44], ⟨147, true, (81859/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 5,1, false⟩, [62, 32, 77, 53, 18, 50, 43], ⟨157, true, (419359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,9, false⟩, [62, 5, 78, 31, 18, 13, 45], ⟨579, true, (185981/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,2, false⟩, [62, 35, 80, 82, 27, 26], ⟨26, true, (145541/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,7, false⟩, [63, 36, 81, 83, 37, 54], ⟨67, true, (23769/250000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [64, 37, 82, 84, 12, 71], ⟨156, false, (84711/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,4, false⟩, [63, 4, 57, 78, 70, 86, 24], ⟨47, false, (143833/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 0,5, false⟩, [64, 5, 58, 79, 70, 24], ⟨57, false, (71367/200000)⟩⟩]
def state97 : List Endpoint := [⟨57, false, (71367/200000)⟩, ⟨47, false, (143833/500000)⟩, ⟨156, false, (84711/200000)⟩, ⟨67, true, (23769/250000)⟩, ⟨26, true, (145541/1000000)⟩, ⟨579, true, (185981/500000)⟩, ⟨157, true, (419359/1000000)⟩, ⟨147, true, (81859/200000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.barycentric ⟨(2,5,1), 7, 2,4, false⟩, [65, 6, 59, 80, 81, 22], ⟨247, true, (69739/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 3,8, false⟩, [66, 7, 60, 81, 83, 46, 19], ⟨378, true, (7183/40000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [16, 8, 38, 46, 80, 77, 54], ⟨478, true, (15297/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 0,2, false⟩, [65, 8, 80, 47, 92, 35, 34], ⟨27, true, (28943/125000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 2,1, true⟩, [66, 9, 81, 48, 59, 61, 53], ⟨127, true, (125019/500000)⟩⟩, ⟨.barycentric ⟨(3,5,9), 7, 1,6, false⟩, [67, 10, 82, 49, 40, 47, 78], ⟨167, true, (4543/31250)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 1,8, false⟩, [67, 39, 4, 42, 67], ⟨178, false, (36617/100000)⟩⟩, ⟨.polynomial 123, [3, 45, 6], ⟨24, true, (117109/200000)⟩⟩]
def state98 : List Endpoint := [⟨24, true, (117109/200000)⟩, ⟨178, false, (36617/100000)⟩, ⟨167, true, (4543/31250)⟩, ⟨127, true, (125019/500000)⟩, ⟨27, true, (28943/125000)⟩, ⟨478, true, (15297/125000)⟩, ⟨378, true, (7183/40000)⟩, ⟨247, true, (69739/500000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨24, true, (117109/200000)⟩, ⟨178, false, (36617/100000)⟩, ⟨167, true, (4543/31250)⟩, ⟨127, true, (125019/500000)⟩, ⟨27, true, (28943/125000)⟩, ⟨478, true, (15297/125000)⟩, ⟨378, true, (7183/40000)⟩, ⟨247, true, (69739/500000)⟩, ⟨57, false, (71367/200000)⟩, ⟨47, false, (143833/500000)⟩, ⟨156, false, (84711/200000)⟩, ⟨67, true, (23769/250000)⟩, ⟨26, true, (145541/1000000)⟩, ⟨579, true, (185981/500000)⟩, ⟨157, true, (419359/1000000)⟩, ⟨147, true, (81859/200000)⟩, ⟨457, true, (2176/15625)⟩, ⟨37, false, (70979/250000)⟩, ⟨689, true, (6737/20000)⟩, ⟨347, true, (198043/1000000)⟩, ⟨345, false, (293433/1000000)⟩, ⟨135, false, (847173/1000000)⟩, ⟨13, true, (234531/500000)⟩, ⟨148, false, (27387/62500)⟩, ⟨15, true, (234531/500000)⟩, ⟨27, false, (14041/50000)⟩, ⟨178, true, (279363/1000000)⟩, ⟨258, true, (239541/1000000)⟩, ⟨137, true, (28851/200000)⟩, ⟨37, true, (56973/250000)⟩, ⟨47, true, (214523/1000000)⟩, ⟨278, true, (29489/200000)⟩, ⟨57, true, (279519/1000000)⟩, ⟨279, true, (1937/10000)⟩, ⟨357, true, (86811/500000)⟩, ⟨358, true, (195893/1000000)⟩, ⟨68, true, (146367/1000000)⟩, ⟨269, true, (89149/500000)⟩, ⟨148, true, (11817/50000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 33, 38, 41, 42, 44, 45, 46, 47, 49, 51, 52, 53, 54, 55, 60, 69, 70, 71, 72, 73, 74, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 96, 97] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 66, [4, 32, 55], ⟨25, true, (604063/1000000)⟩⟩, ⟨.polynomial 0, [13, 61, 55], ⟨12, true, (331541/1000000)⟩⟩, ⟨.polynomial 1, [6, 60, 33], ⟨28, true, (471989/1000000)⟩⟩, ⟨.polynomial 1, [49, 7, 61], ⟨278, false, (196721/1000000)⟩⟩, ⟨.polynomial 104, [16, 63, 41], ⟨29, true, (416839/1000000)⟩⟩, ⟨.polynomial 105, [34, 35, 24], ⟨34, true, (320229/500000)⟩⟩, ⟨.polynomial 67, [35, 64, 12], ⟨38, true, (500467/1000000)⟩⟩, ⟨.polynomial 72, [67, 18, 9], ⟨17, true, (83363/250000)⟩⟩]
def state99 : List Endpoint := [⟨17, true, (83363/250000)⟩, ⟨38, true, (500467/1000000)⟩, ⟨34, true, (320229/500000)⟩, ⟨29, true, (416839/1000000)⟩, ⟨278, false, (196721/1000000)⟩, ⟨28, true, (471989/1000000)⟩, ⟨12, true, (331541/1000000)⟩, ⟨25, true, (604063/1000000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def steps100 : List Step := [⟨.polynomial 75, [44, 67, 26], ⟨89, true, (576217/1000000)⟩⟩, ⟨.polynomial 106, [16, 12, 24], ⟨124, true, (798811/1000000)⟩⟩, ⟨.polynomial 3, [65, 13, 24], ⟨125, true, (762397/1000000)⟩⟩, ⟨.polynomial 3, [54, 66, 14], ⟨157, false, (239083/500000)⟩⟩, ⟨.polynomial 78, [67, 45, 25], ⟨259, true, (329331/500000)⟩⟩, ⟨.polynomial 79, [16, 44, 39], ⟨128, true, (338423/500000)⟩⟩, ⟨.polynomial 81, [33, 42, 29], ⟨134, true, (751593/1000000)⟩⟩, ⟨.polynomial 109, [49, 43, 29], ⟨135, true, (184309/250000)⟩⟩]
def state100 : List Endpoint := [⟨135, true, (184309/250000)⟩, ⟨134, true, (751593/1000000)⟩, ⟨128, true, (338423/500000)⟩, ⟨259, true, (329331/500000)⟩, ⟨157, false, (239083/500000)⟩, ⟨125, true, (762397/1000000)⟩, ⟨124, true, (798811/1000000)⟩, ⟨89, true, (576217/1000000)⟩] ++ state99
theorem checked100 : replayWithCorners facts clauses state99 steps100 = some state100 := by
  decide +kernel

def steps101 : List Step := [⟨.polynomial 152, [62, 25, 16, 74, 20], ⟨48, false, (16497/40000)⟩⟩, ⟨.polynomial 6, [79, 50, 12, 74, 42], ⟨239, true, (101097/500000)⟩⟩, ⟨.polynomial 162, [75, 45, 74, 73, 14], ⟨235, true, (157209/1000000)⟩⟩, ⟨.polynomial 111, [81, 47, 41, 76, 36], ⟨123, true, (200899/1000000)⟩⟩, ⟨.polynomial 130, [0, 73, 76, 5, 59], ⟨234, true, (128379/1000000)⟩⟩, ⟨.polynomial 113, [15, 71, 82, 74, 4], ⟨345, true, (94723/500000)⟩⟩, ⟨.polynomial 163, [1, 60, 12, 75, 63], ⟨248, true, (120929/1000000)⟩⟩, ⟨.polynomial 164, [13, 73, 0, 74, 46], ⟨245, true, (51683/250000)⟩⟩]
def state101 : List Endpoint := [⟨245, true, (51683/250000)⟩, ⟨248, true, (120929/1000000)⟩, ⟨345, true, (94723/500000)⟩, ⟨234, true, (128379/1000000)⟩, ⟨123, true, (200899/1000000)⟩, ⟨235, true, (157209/1000000)⟩, ⟨239, true, (101097/500000)⟩, ⟨48, false, (16497/40000)⟩] ++ state100
theorem checked101 : replayWithCorners facts clauses state100 steps101 = some state101 := by
  decide +kernel

def kept102 : List Endpoint := [⟨245, true, (51683/250000)⟩, ⟨345, true, (94723/500000)⟩, ⟨234, true, (128379/1000000)⟩, ⟨123, true, (200899/1000000)⟩, ⟨235, true, (157209/1000000)⟩, ⟨239, true, (101097/500000)⟩, ⟨135, true, (184309/250000)⟩, ⟨134, true, (751593/1000000)⟩, ⟨128, true, (338423/500000)⟩, ⟨259, true, (329331/500000)⟩, ⟨157, false, (239083/500000)⟩, ⟨125, true, (762397/1000000)⟩, ⟨89, true, (576217/1000000)⟩, ⟨17, true, (83363/250000)⟩, ⟨38, true, (500467/1000000)⟩, ⟨278, false, (196721/1000000)⟩, ⟨28, true, (471989/1000000)⟩, ⟨12, true, (331541/1000000)⟩, ⟨25, true, (604063/1000000)⟩, ⟨178, false, (36617/100000)⟩, ⟨127, true, (125019/500000)⟩, ⟨27, true, (28943/125000)⟩, ⟨478, true, (15297/125000)⟩, ⟨57, false, (71367/200000)⟩, ⟨156, false, (84711/200000)⟩, ⟨147, true, (81859/200000)⟩, ⟨457, true, (2176/15625)⟩, ⟨345, false, (293433/1000000)⟩, ⟨135, false, (847173/1000000)⟩, ⟨13, true, (234531/500000)⟩, ⟨15, true, (234531/500000)⟩, ⟨37, true, (56973/250000)⟩, ⟨358, true, (195893/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩]
theorem retainChecked102 : references state101 [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 23, 25, 27, 28, 29, 32, 34, 39, 40, 44, 45, 46, 48, 53, 59, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept102 := by decide +kernel

def steps102 : List Step := [⟨.polynomial 10, [7, 44, 47, 45, 27], ⟨148, true, (11237/40000)⟩⟩, ⟨.polynomial 165, [19, 46, 31, 1, 38], ⟨45, true, (8689/40000)⟩⟩, ⟨.polynomial 166, [8, 46, 34, 47, 29], ⟨158, true, (80909/250000)⟩⟩, ⟨.polynomial 167, [20, 0, 33, 11, 40], ⟨18, true, (258633/500000)⟩⟩, ⟨.polynomial 144, [15, 3, 12, 49, 42], ⟨158, true, (350489/1000000)⟩⟩, ⟨.polynomial 89, [16, 47, 53, 48, 29], ⟨129, true, (187819/1000000)⟩⟩, ⟨.polynomial 168, [19, 28, 58, 31, 25], ⟨47, true, (107697/500000)⟩⟩, ⟨.polynomial 169, [56, 32, 27, 33, 17], ⟨247, true, (152427/1000000)⟩⟩]
def state102 : List Endpoint := [⟨247, true, (152427/1000000)⟩, ⟨47, true, (107697/500000)⟩, ⟨129, true, (187819/1000000)⟩, ⟨158, true, (350489/1000000)⟩, ⟨18, true, (258633/500000)⟩, ⟨158, true, (80909/250000)⟩, ⟨45, true, (8689/40000)⟩, ⟨148, true, (11237/40000)⟩] ++ kept102
theorem checked102 : replayWithCorners facts clauses kept102 steps102 = some state102 := by
  decide +kernel

def steps103 : List Step := [⟨.polynomial 170, [22, 7, 4, 55, 41], ⟨48, true, (273477/1000000)⟩⟩, ⟨.polynomial 132, [59, 8, 17, 56, 42], ⟨248, true, (12909/100000)⟩⟩, ⟨.polynomial 133, [9, 28, 18, 8, 0, 40, 48], ⟨58, true, (432973/1000000)⟩⟩, ⟨.polynomial 134, [49, 34, 11, 24, 56, 32, 22], ⟨47, false, (138241/500000)⟩⟩, ⟨.polynomial 134, [12, 25, 57, 33, 23, 5, 50], ⟨57, true, (151693/500000)⟩⟩, ⟨.polynomial 155, [13, 65, 57, 34, 3, 0, 1], ⟨258, true, (144537/500000)⟩⟩, ⟨.polynomial 135, [15, 66, 58, 45, 61, 1, 2], ⟨358, true, (242429/1000000)⟩⟩, ⟨.polynomial 18, [21, 67, 10, 46, 0, 28, 38], ⟨138, true, (642523/1000000)⟩⟩]
def state103 : List Endpoint := [⟨138, true, (642523/1000000)⟩, ⟨358, true, (242429/1000000)⟩, ⟨258, true, (144537/500000)⟩, ⟨57, true, (151693/500000)⟩, ⟨47, false, (138241/500000)⟩, ⟨58, true, (432973/1000000)⟩, ⟨248, true, (12909/100000)⟩, ⟨48, true, (273477/1000000)⟩] ++ state102
theorem checked103 : replayWithCorners facts clauses state102 steps103 = some state103 := by
  decide +kernel

def steps104 : List Step := [⟨.polynomial 156, [18, 68, 8, 30, 67, 7, 56], ⟨347, true, (218041/1000000)⟩⟩, ⟨.polynomial 19, [21, 69, 66, 31, 68, 6, 57], ⟨357, true, (38917/200000)⟩⟩, ⟨.polynomial 21, [69, 30, 64, 34, 23, 70, 57], ⟨279, true, (20847/100000)⟩⟩, ⟨.polynomial 171, [19, 15, 64, 35, 30, 10, 57], ⟨58, true, (6797/15625)⟩⟩, ⟨.polynomial 172, [31, 72, 40, 0, 69, 16, 60], ⟨157, true, (43697/100000)⟩⟩, ⟨.polynomial 22, [70, 33, 2, 1, 30, 73, 61], ⟨579, true, (39429/100000)⟩⟩, ⟨.polynomial 27, [35, 8, 74, 33, 18, 71, 63], ⟨178, true, (12487/40000)⟩⟩, ⟨.polynomial 173, [5, 17, 1, 26, 69, 34, 57], ⟨127, true, (5089/20000)⟩⟩]
def state104 : List Endpoint := [⟨127, true, (5089/20000)⟩, ⟨178, true, (12487/40000)⟩, ⟨579, true, (39429/100000)⟩, ⟨157, true, (43697/100000)⟩, ⟨58, true, (6797/15625)⟩, ⟨279, true, (20847/100000)⟩, ⟨357, true, (38917/200000)⟩, ⟨347, true, (218041/1000000)⟩] ++ state103
theorem checked104 : replayWithCorners facts clauses state103 steps104 = some state104 := by
  decide +kernel

def kept105 : List Endpoint := [⟨127, true, (5089/20000)⟩, ⟨178, true, (12487/40000)⟩, ⟨157, true, (43697/100000)⟩, ⟨357, true, (38917/200000)⟩, ⟨347, true, (218041/1000000)⟩, ⟨138, true, (642523/1000000)⟩, ⟨358, true, (242429/1000000)⟩, ⟨48, true, (273477/1000000)⟩, ⟨129, true, (187819/1000000)⟩, ⟨158, true, (350489/1000000)⟩, ⟨45, true, (8689/40000)⟩, ⟨148, true, (11237/40000)⟩, ⟨345, true, (94723/500000)⟩, ⟨125, true, (762397/1000000)⟩, ⟨278, false, (196721/1000000)⟩, ⟨57, false, (71367/200000)⟩, ⟨135, false, (847173/1000000)⟩, ⟨13, true, (234531/500000)⟩, ⟨138, false, (69/100)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨259, false, (733589/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩]
theorem retainChecked105 : references state104 [0, 1, 3, 6, 7, 8, 9, 15, 18, 19, 22, 23, 25, 35, 39, 47, 52, 53, 57, 59, 60, 67, 68, 69, 70, 71, 73, 75, 76] = some kept105 := by decide +kernel

def steps105 : List Step := [⟨.polynomial 174, [19, 14, 11, 27, 25, 0, 5], ⟨247, false, (187413/1000000)⟩⟩, ⟨.polynomial 120, [10, 28, 6, 27, 7, 1, 15], ⟨135, true, (391509/500000)⟩⟩, ⟨.polynomial 120, [11, 29, 7, 28, 8, 2, 18], ⟨278, true, (181823/1000000)⟩⟩, ⟨.polynomial 175, [26, 0, 14, 29, 25, 3, 2], ⟨158, true, (39643/100000)⟩⟩, ⟨.polynomial 176, [6, 29, 5, 16, 0, 8, 23], ⟨578, true, (26903/125000)⟩⟩, ⟨.polynomial 177, [15, 10, 27, 22, 12, 3, 24], ⟨58, true, (459227/1000000)⟩⟩, ⟨.polynomial 178, [21, 24, 1, 23, 34, 4, 0], ⟨137, false, (39437/250000)⟩⟩, ⟨.polynomial 97, [27, 0, 28, 34, 15, 10, 31], ⟨125, false, (758349/1000000)⟩⟩]
def state105 : List Endpoint := [⟨125, false, (758349/1000000)⟩, ⟨137, false, (39437/250000)⟩, ⟨58, true, (459227/1000000)⟩, ⟨578, true, (26903/125000)⟩, ⟨158, true, (39643/100000)⟩, ⟨278, true, (181823/1000000)⟩, ⟨135, true, (391509/500000)⟩, ⟨247, false, (187413/1000000)⟩] ++ kept105
theorem checked105 : replayWithCorners facts clauses kept105 steps105 = some state105 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBFQ hBHP hCQS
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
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
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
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
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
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
  have hstate103 := replayWithCorners_sound hs hx hr hstate102 checked103
  have hstate104 := replayWithCorners_sound hs hx hr hstate103 checked104
  have hkept105 := retain_endpoints hstate104 retainChecked105
  have hstate105 := replayWithCorners_sound hs hx hr hkept105 checked105
  exact false_of_endpoints (index := areaIndex (2,5,1))
    (l := 21) (u := 0) (low := (762397/1000000)) (high := (758349/1000000))
    hstate105 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hAFP hAEQ hAPS hAQR hBEQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBFQ hBHP hCQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpppppp
