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

/-! The scalar contradiction of the HA/CR route Rpmpppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpppmpp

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,2) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,0) false) :: (Bracket.fact (6,4,0) false) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,9,8) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (2,6,5) false) :: tb10
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  let tb21 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,2) true) :: tb18
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht18 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨146, false, (25491270627/50000000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨345, false, (93547/200000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨17, false, (2562407569/4000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨13, false, (2562407569/4000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨157, true, (39318029027/200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨268, true, (279/1000)⟩, ⟨128, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (358488972497/1000000000000)⟩, ⟨249, true, (343055035509/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,6,8) false (1536596567929/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((1536596567929/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (83615158069/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((83615158069/100000000000))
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
    cap_seed hs (2,4,1) true (21783968371/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((21783968371/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (733589/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((733589/1000000))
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
    cap_seed hs (0,4,1) true (74647/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((74647/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (10132735709/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((10132735709/12500000000))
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
    cap_seed hs (0,3,1) true (2562407569/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((2562407569/4000000000))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (106453/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-106453/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (8920896873/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-8920896873/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (358488972497/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-358488972497/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (343055035509/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-343055035509/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (3993502677/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-3993502677/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (106453/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-106453/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,5,1) 6
def clause : Clause := [[(1,[15]), (-1,[56]), (-1,[156]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,9⟩
def clause : Clause := [[(-1,[35, 69]), (1,[36, 59]), (-1,[39, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,3,5,9⟩
def clause : Clause := [[(-1,[23, 259]), (1,[25, 239]), (-1,[29, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(1,[12, 136]), (-1,[13, 126]), (-1,[16, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,2,5,6⟩
def clause : Clause := [[(1,[12, 156]), (-1,[15, 126]), (-1,[16, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,6,9⟩
def clause : Clause := [[(-1,[124, 169]), (-1,[126, 149]), (1,[129, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,5,6,9⟩
def clause : Clause := [[(-1,[135, 169]), (-1,[136, 159]), (1,[139, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,0,2,1,8⟩
def clause : Clause := [[(1,[26, 168]), (-1,[16, 268]), (-1,[68, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 5 3 1 6 9
def clause : Clause := [[(-1,[136, 59]), (-1,[169, 35]), (1,[369, 15]), (-1,[139, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(-1,[134, 78]), (-1,[148, 37]), (1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 3 1 7
def clause : Clause := [[(-1,[123, 78]), (-1,[137, 28]), (1,[127, 38]), (-1,[237, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [[(-1,[245, 78]), (1,[457, 28]), (-1,[257, 48]), (-1,[247, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 9 2 4 1 6
def clause : Clause := [[(-1,[124, 69]), (1,[146, 29]), (-1,[126, 49]), (-1,[246, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 4 0 1 7 8
def clause : Clause := [[(-1,[17, 248]), (1,[178, 24]), (-1,[78, 124]), (-1,[18, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 4 0 7 8 9
def clause : Clause := [[(-1,[78, 249]), (1,[789, 24]), (-1,[89, 247]), (-1,[79, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (1,[469, 12]), (-1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 5 6 9
def clause : Clause := [[(-1,[56, 129]), (1,[569, 12]), (-1,[69, 125]), (-1,[59, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 1 0 6 7 9
def clause : Clause := [[(-1,[67, 129]), (1,[679, 12]), (-1,[79, 126]), (-1,[69, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 1 0 6 8 9
def clause : Clause := [[(-1,[68, 129]), (1,[689, 12]), (-1,[89, 126]), (-1,[69, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 0 2 7 8
def clause : Clause := [[(1,[27, 138]), (-1,[278, 13]), (-1,[78, 123]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 7 0 2 5 1
def clause : Clause := [[(-1,[25, 137]), (1,[125, 37]), (-1,[15, 237]), (-1,[12, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 7 0 2 3 5
def clause : Clause := [[(-1,[23, 157]), (-1,[235, 17]), (1,[35, 127]), (-1,[25, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 7 8 0 2 4 5
def clause : Clause := [[(1,[24, 578]), (-1,[245, 78]), (-1,[45, 278]), (-1,[25, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,9)
def clause : Clause := [[(-1,[56]), (-1,[69]), (1,[59]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (1,[79]), (-1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,1,7,8)
def clause : Clause := [[(-1,[127]), (-1,[278]), (1,[128]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (9,5,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,2,3,7,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (1,7,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := earSupportTerms (3,2,0,9,5) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,8) 7
def clause : Clause := [[(1,[28]), (-1,[27]), (-1,[278]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,5,9) 6
def clause : Clause := [[(1,[59]), (-1,[56]), (-1,[569]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (0,7,9) 6
def clause : Clause := [[(1,[79]), (-1,[67]), (-1,[679]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,6,8) 7
def clause : Clause := [[(1,[268]), (-1,[267]), (-1,[678]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨8,3,4,5,6⟩
def clause : Clause := [[(-1,[348, 568]), (1,[358, 468]), (-1,[368, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 9 2 1 6 8
def clause : Clause := [[(-1,[126, 89]), (1,[168, 29]), (-1,[268, 19]), (-1,[128, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 9 3 5 1 6
def clause : Clause := [[(-1,[135, 69]), (1,[156, 39]), (-1,[136, 59]), (-1,[356, 19])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 4 0 5 1 8
def clause : Clause := [[(-1,[15, 248]), (-1,[158, 24]), (-1,[18, 245]), (1,[58, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 4 5 1 7 8
def clause : Clause := [[(-1,[157, 248]), (-1,[178, 245]), (1,[578, 124]), (-1,[158, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 7 0 3 5 1
def clause : Clause := [[(1,[35, 127]), (-1,[135, 27]), (-1,[15, 237]), (-1,[13, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(1,[47, 138]), (-1,[478, 13]), (-1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 7 0 2 1 8
def clause : Clause := [[(-1,[12, 378]), (1,[128, 37]), (-1,[18, 237]), (-1,[28, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (1,[124, 57]), (-1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 7 8 0 2 4 1
def clause : Clause := [[(1,[24, 178]), (-1,[124, 78]), (-1,[14, 278]), (-1,[12, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def terms : SignedPoly := earSupportTerms (4,5,1,0,2) true (2024929/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C85

namespace C86
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 0 6 2 4 5 9
def clause : Clause := [[(-1,[245, 69]), (-1,[459, 26]), (1,[259, 46]), (-1,[249, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,0,2,4,1⟩
def clause : Clause := [[(1,[26, 146]), (-1,[46, 126]), (-1,[16, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 4 7 2 3 6 8
def clause : Clause := [[(-1,[236, 478]), (-1,[368, 247]), (1,[268, 347]), (-1,[238, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (-1,[169, 24]), (1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,5,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,7,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,3,2,0) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 2 0 9 5 false (38/125) (66/125) (66/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,9,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 4 5 1 0 2 true (367/1000) (66/125) (66/125) (2024929/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (4,5,1) true (367/1000) (1347809109/10000000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,5,1) true (1347809109/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1347809109/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,0) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 72, 50], ⟨26, false, (59223/250000)⟩⟩, ⟨.polynomial 1, [16, 76, 73], ⟨156, false, (227301/500000)⟩⟩, ⟨.polynomial 2, [90, 78, 89, 85, 22], ⟨25, true, (851/3125)⟩⟩, ⟨.polynomial 3, [86, 69, 82, 78, 17], ⟨36, true, (117777/1000000)⟩⟩, ⟨.polynomial 4, [92, 57, 91, 66, 29], ⟨123, true, (161131/1000000)⟩⟩, ⟨.polynomial 5, [93, 56, 89, 67, 30], ⟨239, true, (125347/1000000)⟩⟩, ⟨.polynomial 6, [51, 42, 49, 43, 12], ⟨148, true, (23097/200000)⟩⟩, ⟨.polynomial 7, [89, 57, 79, 2, 31], ⟨136, true, (96791/1000000)⟩⟩]
def state0 : List Endpoint := [⟨136, true, (96791/1000000)⟩, ⟨148, true, (23097/200000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨123, true, (161131/1000000)⟩, ⟨36, true, (117777/1000000)⟩, ⟨25, true, (851/3125)⟩, ⟨156, false, (227301/500000)⟩, ⟨26, false, (59223/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [84, 58, 80, 61, 32], ⟨156, true, (140193/1000000)⟩⟩, ⟨.polynomial 9, [67, 37, 59, 43, 9], ⟨129, true, (53123/500000)⟩⟩, ⟨.polynomial 10, [52, 38, 2, 39, 8], ⟨139, true, (8043/62500)⟩⟩, ⟨.polynomial 11, [83, 59, 78, 61, 10], ⟨168, true, (146041/1000000)⟩⟩, ⟨.polynomial 12, [92, 48, 86, 55, 15], ⟨48, true, (54651/500000)⟩⟩, ⟨.polynomial 13, [5, 86, 41, 96, 2, 88, 28], ⟨369, true, (138109/1000000)⟩⟩, ⟨.polynomial 14, [73, 86, 51, 100, 72, 89, 23], ⟨46, true, (6393/62500)⟩⟩, ⟨.polynomial 15, [60, 80, 8, 96, 58, 86, 16], ⟨47, true, (14161/125000)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (14161/125000)⟩, ⟨46, true, (6393/62500)⟩, ⟨369, true, (138109/1000000)⟩, ⟨48, true, (54651/500000)⟩, ⟨168, true, (146041/1000000)⟩, ⟨139, true, (8043/62500)⟩, ⟨129, true, (53123/500000)⟩, ⟨156, true, (140193/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [11, 81, 56, 101, 77, 86, 35], ⟨127, true, (23979/200000)⟩⟩, ⟨.polynomial 17, [76, 82, 69, 4, 73, 91, 40], ⟨457, true, (58789/500000)⟩⟩, ⟨.polynomial 18, [76, 84, 68, 95, 75, 87, 40], ⟨146, true, (175221/1000000)⟩⟩, ⟨.polynomial 19, [90, 74, 84, 77, 89, 75, 45], ⟨178, true, (142967/1000000)⟩⟩, ⟨.polynomial 20, [85, 74, 83, 76, 84, 75, 46], ⟨789, true, (61493/500000)⟩⟩, ⟨.polynomial 21, [6, 11, 87, 79, 98, 71, 45], ⟨469, true, (19469/100000)⟩⟩, ⟨.polynomial 22, [97, 12, 88, 75, 95, 72, 46], ⟨569, true, (81779/500000)⟩⟩, ⟨.polynomial 23, [91, 13, 87, 73, 89, 6, 47], ⟨679, true, (111087/1000000)⟩⟩]
def state2 : List Endpoint := [⟨679, true, (111087/1000000)⟩, ⟨569, true, (81779/500000)⟩, ⟨469, true, (19469/100000)⟩, ⟨789, true, (61493/500000)⟩, ⟨178, true, (142967/1000000)⟩, ⟨146, true, (175221/1000000)⟩, ⟨457, true, (58789/500000)⟩, ⟨127, true, (23979/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 14, 87, 74, 90, 73, 48], ⟨689, true, (146077/1000000)⟩⟩, ⟨.polynomial 25, [72, 107, 90, 20, 110, 65, 26], ⟨27, true, (48463/500000)⟩⟩, ⟨.polynomial 26, [23, 66, 102, 87, 113, 67, 35], ⟨37, true, (5877/62500)⟩⟩, ⟨.polynomial 27, [115, 18, 89, 99, 110, 77, 52], ⟨136, true, (128239/1000000)⟩⟩, ⟨.polynomial 28, [116, 59, 90, 99, 25, 68, 49], ⟨127, true, (1769/12500)⟩⟩, ⟨.polynomial 29, [88, 94, 107, 76, 26, 62, 55], ⟨578, true, (12813/125000)⟩⟩, ⟨.polynomial 30, [4, 14, 86], ⟨24, true, (151607/500000)⟩⟩, ⟨.polynomial 31, [5, 96, 78], ⟨28, true, (141463/500000)⟩⟩]
def state3 : List Endpoint := [⟨28, true, (141463/500000)⟩, ⟨24, true, (151607/500000)⟩, ⟨578, true, (12813/125000)⟩, ⟨127, true, (1769/12500)⟩, ⟨136, true, (128239/1000000)⟩, ⟨37, true, (5877/62500)⟩, ⟨27, true, (48463/500000)⟩, ⟨689, true, (146077/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [28, 104, 4], ⟨13, true, (42377/125000)⟩⟩, ⟨.polynomial 33, [29, 99, 19], ⟨39, true, (174443/500000)⟩⟩, ⟨.polynomial 34, [7, 99, 72], ⟨38, true, (8751/31250)⟩⟩, ⟨.polynomial 35, [20, 107, 16], ⟨14, true, (370509/1000000)⟩⟩, ⟨.polynomial 36, [21, 102, 14], ⟨49, true, (194989/500000)⟩⟩, ⟨.polynomial 37, [112, 109, 28], ⟨15, true, (326193/1000000)⟩⟩, ⟨.polynomial 38, [113, 104, 15], ⟨59, true, (174779/500000)⟩⟩, ⟨.polynomial 39, [111, 106, 27], ⟨18, true, (332041/1000000)⟩⟩]
def state4 : List Endpoint := [⟨18, true, (332041/1000000)⟩, ⟨59, true, (174779/500000)⟩, ⟨15, true, (326193/1000000)⟩, ⟨49, true, (194989/500000)⟩, ⟨14, true, (370509/1000000)⟩, ⟨38, true, (8751/31250)⟩, ⟨39, true, (174443/500000)⟩, ⟨13, true, (42377/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨18, true, (332041/1000000)⟩, ⟨59, true, (174779/500000)⟩, ⟨15, true, (326193/1000000)⟩, ⟨49, true, (194989/500000)⟩, ⟨14, true, (370509/1000000)⟩, ⟨38, true, (8751/31250)⟩, ⟨39, true, (174443/500000)⟩, ⟨13, true, (42377/125000)⟩, ⟨28, true, (141463/500000)⟩, ⟨24, true, (151607/500000)⟩, ⟨578, true, (12813/125000)⟩, ⟨127, true, (1769/12500)⟩, ⟨136, true, (128239/1000000)⟩, ⟨37, true, (5877/62500)⟩, ⟨689, true, (146077/1000000)⟩, ⟨679, true, (111087/1000000)⟩, ⟨789, true, (61493/500000)⟩, ⟨178, true, (142967/1000000)⟩, ⟨457, true, (58789/500000)⟩, ⟨47, true, (14161/125000)⟩, ⟨46, true, (6393/62500)⟩, ⟨139, true, (8043/62500)⟩, ⟨129, true, (53123/500000)⟩, ⟨148, true, (23097/200000)⟩, ⟨239, true, (125347/1000000)⟩, ⟨123, true, (161131/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨17, false, (2562407569/4000000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨368, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (358488972497/1000000000000)⟩, ⟨249, true, (343055035509/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨35, true, (106453/200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 22, 24, 25, 29, 30, 33, 34, 35, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 92, 93, 94, 95, 96, 98, 100, 101, 102, 105, 106, 107, 108, 109, 111, 112, 114, 115, 118, 123, 126, 127, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [81, 79, 15], ⟨79, true, (297087/1000000)⟩⟩, ⟨.polynomial 41, [81, 80, 15], ⟨89, true, (332077/1000000)⟩⟩, ⟨.polynomial 42, [75, 71, 20], ⟨245, true, (151789/500000)⟩⟩, ⟨.polynomial 43, [72, 70, 13], ⟨258, true, (36063/125000)⟩⟩, ⟨.polynomial 44, [15, 71, 21], ⟨128, true, (377487/1000000)⟩⟩, ⟨.polynomial 45, [72, 71, 21], ⟨289, true, (154493/500000)⟩⟩, ⟨.polynomial 46, [7, 51], ⟨259, true, (79797/500000)⟩⟩, ⟨.polynomial 47, [97, 44], ⟨27, true, (10429/100000)⟩⟩]
def state5 : List Endpoint := [⟨27, true, (10429/100000)⟩, ⟨259, true, (79797/500000)⟩, ⟨289, true, (154493/500000)⟩, ⟨128, true, (377487/1000000)⟩, ⟨258, true, (36063/125000)⟩, ⟨245, true, (151789/500000)⟩, ⟨89, true, (332077/1000000)⟩, ⟨79, true, (297087/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 48, [91, 55], ⟨127, true, (32733/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [58, 82, 28, 1, 14, 84, 72], ⟨378, true, (1852/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 1,9, true⟩, [59, 83, 29, 2, 92, 32, 65], ⟨179, true, (47601/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, true⟩, [58, 79, 95, 100, 60, 45], ⟨246, false, (637951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [59, 80, 96, 101, 100, 89, 74], ⟨356, true, (390393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [60, 81, 97, 102, 26, 89, 73], ⟨367, true, (46613/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [61, 82, 98, 103, 20, 38, 35], ⟨369, true, (175241/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, false⟩, [62, 83, 99, 104, 19, 89], ⟨146, true, (37823/200000)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (37823/200000)⟩, ⟨369, true, (175241/1000000)⟩, ⟨367, true, (46613/500000)⟩, ⟨356, true, (390393/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨179, true, (47601/500000)⟩, ⟨378, true, (1852/15625)⟩, ⟨127, true, (32733/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [63, 84, 100, 105, 19, 87, 71], ⟨469, true, (2133/10000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,1, false⟩, [64, 85, 101, 106, 19, 87], ⟨156, true, (150571/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [65, 86, 102, 107, 103, 14, 71], ⟨568, true, (265067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [66, 87, 103, 108, 20, 12, 71], ⟨569, true, (32813/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [67, 88, 104, 109, 20, 15], ⟨168, true, (31207/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [68, 89, 105, 110, 20, 87, 10], ⟨679, true, (27673/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [69, 90, 106, 111, 20, 16, 72], ⟨689, true, (96537/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [69, 90, 101, 15, 110, 20, 80], ⟨457, true, (149601/1000000)⟩⟩]
def state7 : List Endpoint := [⟨457, true, (149601/1000000)⟩, ⟨689, true, (96537/500000)⟩, ⟨679, true, (27673/200000)⟩, ⟨168, true, (31207/200000)⟩, ⟨569, true, (32813/200000)⟩, ⟨568, true, (265067/1000000)⟩, ⟨156, true, (150571/1000000)⟩, ⟨469, true, (2133/10000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [70, 91, 102, 16, 28, 98, 47], ⟨147, true, (227703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [71, 92, 103, 17, 28, 96, 79], ⟨479, true, (190597/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [69, 16, 104, 39, 28, 88, 79], ⟨157, true, (39439/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,6, false⟩, [70, 17, 105, 40, 113, 14, 8], ⟨567, true, (42897/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [67, 10, 112, 114, 119, 105, 53], ⟨236, true, (129893/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [68, 11, 113, 115, 38, 26, 103], ⟨246, true, (165151/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [69, 12, 114, 116, 22, 99, 21], ⟨267, true, (13239/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [70, 13, 115, 117, 50, 7, 6], ⟨467, true, (13517/100000)⟩⟩]
def state8 : List Endpoint := [⟨467, true, (13517/100000)⟩, ⟨267, true, (13239/125000)⟩, ⟨246, true, (165151/500000)⟩, ⟨236, true, (129893/1000000)⟩, ⟨567, true, (42897/250000)⟩, ⟨157, true, (39439/125000)⟩, ⟨479, true, (190597/1000000)⟩, ⟨147, true, (227703/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [71, 14, 116, 118, 110, 42, 49], ⟨678, true, (101633/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [71, 13, 112, 119, 121, 39], ⟨36, true, (127923/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 3,5, true⟩, [72, 14, 113, 120, 78, 61], ⟨356, false, (715501/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 4,1, true⟩, [73, 15, 114, 121, 75, 93, 90], ⟨146, false, (496661/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 5,1, true⟩, [74, 16, 115, 122, 75, 88], ⟨156, false, (441099/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [73, 98, 106, 113, 126, 3, 123], ⟨67, true, (97427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [73, 14, 107, 111, 106, 22, 20], ⟨167, true, (56857/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [27, 7, 8, 112, 114, 102, 98], ⟨378, true, (60057/500000)⟩⟩]
def state9 : List Endpoint := [⟨378, true, (60057/500000)⟩, ⟨167, true, (56857/500000)⟩, ⟨67, true, (97427/1000000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨356, false, (715501/1000000)⟩, ⟨36, true, (127923/1000000)⟩, ⟨678, true, (101633/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨378, true, (60057/500000)⟩, ⟨167, true, (56857/500000)⟩, ⟨67, true, (97427/1000000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨356, false, (715501/1000000)⟩, ⟨36, true, (127923/1000000)⟩, ⟨678, true, (101633/1000000)⟩, ⟨467, true, (13517/100000)⟩, ⟨246, true, (165151/500000)⟩, ⟨236, true, (129893/1000000)⟩, ⟨567, true, (42897/250000)⟩, ⟨157, true, (39439/125000)⟩, ⟨479, true, (190597/1000000)⟩, ⟨147, true, (227703/1000000)⟩, ⟨457, true, (149601/1000000)⟩, ⟨689, true, (96537/500000)⟩, ⟨679, true, (27673/200000)⟩, ⟨168, true, (31207/200000)⟩, ⟨569, true, (32813/200000)⟩, ⟨568, true, (265067/1000000)⟩, ⟨156, true, (150571/1000000)⟩, ⟨469, true, (2133/10000)⟩, ⟨146, true, (37823/200000)⟩, ⟨369, true, (175241/1000000)⟩, ⟨367, true, (46613/500000)⟩, ⟨356, true, (390393/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨127, true, (32733/200000)⟩, ⟨258, true, (36063/125000)⟩, ⟨38, true, (8751/31250)⟩, ⟨13, true, (42377/125000)⟩, ⟨28, true, (141463/500000)⟩, ⟨136, true, (128239/1000000)⟩, ⟨178, true, (142967/1000000)⟩, ⟨47, true, (14161/125000)⟩, ⟨46, true, (6393/62500)⟩, ⟨139, true, (8043/62500)⟩, ⟨148, true, (23097/200000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (733589/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (358488972497/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 36, 45, 47, 48, 52, 57, 59, 60, 61, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 128, 129, 130, 131] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [43, 14, 71, 75, 10, 9, 79], ⟨267, true, (16027/125000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [43, 13, 72, 73, 75, 70, 39], ⟨478, true, (23859/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [7, 13, 27, 74, 39, 66, 65], ⟨179, true, (50779/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [42, 37, 3, 74, 101, 100, 35], ⟨27, true, (150977/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,3, false⟩, [43, 38, 4, 75, 35, 34], ⟨37, true, (48379/500000)⟩⟩, ⟨.polynomial 49, [92, 45], ⟨239, true, (84171/500000)⟩⟩, ⟨.polynomial 50, [2, 41, 89], ⟨24, true, (71453/200000)⟩⟩, ⟨.polynomial 51, [3, 95, 85], ⟨28, true, (336977/1000000)⟩⟩]
def state10 : List Endpoint := [⟨28, true, (336977/1000000)⟩, ⟨24, true, (71453/200000)⟩, ⟨239, true, (84171/500000)⟩, ⟨37, true, (48379/500000)⟩, ⟨27, true, (150977/1000000)⟩, ⟨179, true, (50779/500000)⟩, ⟨478, true, (23859/250000)⟩, ⟨267, true, (16027/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 52, [14, 100, 41], ⟨13, true, (174581/500000)⟩⟩, ⟨.polynomial 53, [4, 97, 9], ⟨38, true, (19367/62500)⟩⟩, ⟨.polynomial 54, [16, 99, 34], ⟨39, true, (99041/250000)⟩⟩, ⟨.polynomial 55, [47, 103, 34], ⟨14, true, (384403/1000000)⟩⟩, ⟨.polynomial 56, [48, 101, 34], ⟨49, true, (102147/250000)⟩⟩, ⟨.polynomial 1, [107, 105, 34], ⟨15, true, (336571/1000000)⟩⟩, ⟨.polynomial 57, [108, 103, 33], ⟨59, true, (70013/200000)⟩⟩, ⟨.polynomial 58, [107, 17, 16], ⟨17, true, (304141/1000000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (304141/1000000)⟩, ⟨59, true, (70013/200000)⟩, ⟨15, true, (336571/1000000)⟩, ⟨49, true, (102147/250000)⟩, ⟨14, true, (384403/1000000)⟩, ⟨39, true, (99041/250000)⟩, ⟨38, true, (19367/62500)⟩, ⟨13, true, (174581/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [108, 106, 34], ⟨18, true, (68407/200000)⟩⟩, ⟨.polynomial 60, [19, 106, 34], ⟨79, true, (41099/125000)⟩⟩, ⟨.polynomial 61, [108, 107, 34], ⟨89, true, (189537/500000)⟩⟩, ⟨.polynomial 62, [102, 99, 34], ⟨245, true, (335601/1000000)⟩⟩, ⟨.polynomial 63, [103, 19, 28], ⟨246, true, (178193/500000)⟩⟩, ⟨.polynomial 64, [104, 98, 34], ⟨249, true, (376597/1000000)⟩⟩, ⟨.polynomial 65, [50, 100, 56], ⟨128, true, (24977/62500)⟩⟩, ⟨.polynomial 66, [22, 101, 30], ⟨268, true, (322849/1000000)⟩⟩]
def state12 : List Endpoint := [⟨268, true, (322849/1000000)⟩, ⟨128, true, (24977/62500)⟩, ⟨249, true, (376597/1000000)⟩, ⟨246, true, (178193/500000)⟩, ⟨245, true, (335601/1000000)⟩, ⟨89, true, (189537/500000)⟩, ⟨79, true, (41099/125000)⟩, ⟨18, true, (68407/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [95, 24, 58], ⟨138, true, (356081/1000000)⟩⟩, ⟨.polynomial 68, [50, 25, 32], ⟨368, true, (314973/1000000)⟩⟩, ⟨.polynomial 3, [121, 115, 15, 120, 76], ⟨36, true, (67393/500000)⟩⟩, ⟨.polynomial 69, [125, 100, 18, 114, 83], ⟨123, true, (42799/250000)⟩⟩, ⟨.polynomial 70, [21, 98, 16, 8, 75], ⟨45, true, (12707/62500)⟩⟩, ⟨.polynomial 9, [113, 92, 108, 96, 33], ⟨129, true, (54531/500000)⟩⟩, ⟨.polynomial 10, [103, 93, 63, 94, 33], ⟨139, true, (69629/500000)⟩⟩, ⟨.polynomial 12, [21, 100, 124, 105, 72], ⟨48, true, (1443/12500)⟩⟩]
def state13 : List Endpoint := [⟨48, true, (1443/12500)⟩, ⟨139, true, (69629/500000)⟩, ⟨129, true, (54531/500000)⟩, ⟨45, true, (12707/62500)⟩, ⟨123, true, (42799/250000)⟩, ⟨36, true, (67393/500000)⟩, ⟨368, true, (314973/1000000)⟩, ⟨138, true, (356081/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨48, true, (1443/12500)⟩, ⟨139, true, (69629/500000)⟩, ⟨129, true, (54531/500000)⟩, ⟨45, true, (12707/62500)⟩, ⟨123, true, (42799/250000)⟩, ⟨36, true, (67393/500000)⟩, ⟨368, true, (314973/1000000)⟩, ⟨138, true, (356081/1000000)⟩, ⟨268, true, (322849/1000000)⟩, ⟨128, true, (24977/62500)⟩, ⟨249, true, (376597/1000000)⟩, ⟨246, true, (178193/500000)⟩, ⟨245, true, (335601/1000000)⟩, ⟨89, true, (189537/500000)⟩, ⟨79, true, (41099/125000)⟩, ⟨18, true, (68407/200000)⟩, ⟨17, true, (304141/1000000)⟩, ⟨59, true, (70013/200000)⟩, ⟨15, true, (336571/1000000)⟩, ⟨49, true, (102147/250000)⟩, ⟨14, true, (384403/1000000)⟩, ⟨13, true, (174581/500000)⟩, ⟨28, true, (336977/1000000)⟩, ⟨24, true, (71453/200000)⟩, ⟨239, true, (84171/500000)⟩, ⟨27, true, (150977/1000000)⟩, ⟨179, true, (50779/500000)⟩, ⟨478, true, (23859/250000)⟩, ⟨267, true, (16027/125000)⟩, ⟨378, true, (60057/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨157, true, (39439/125000)⟩, ⟨479, true, (190597/1000000)⟩, ⟨457, true, (149601/1000000)⟩, ⟨568, true, (265067/1000000)⟩, ⟨369, true, (175241/1000000)⟩, ⟨356, true, (390393/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨258, true, (36063/125000)⟩, ⟨136, true, (128239/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (358488972497/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (122360848339/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 28, 29, 30, 31, 32, 35, 36, 44, 45, 47, 52, 56, 58, 59, 61, 65, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 126, 127, 128, 129, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [75, 66, 7, 70, 42], ⟨148, true, (121231/1000000)⟩⟩, ⟨.polynomial 72, [76, 36, 7, 71, 43], ⟨468, true, (115329/1000000)⟩⟩, ⟨.polynomial 14, [14, 92, 73, 95, 85, 93, 49], ⟨46, true, (54349/500000)⟩⟩, ⟨.polynomial 73, [69, 96, 12, 94, 42, 93, 50], ⟨68, true, (21331/200000)⟩⟩, ⟨.polynomial 18, [87, 92, 82, 23, 15, 93, 62], ⟨146, true, (41969/200000)⟩⟩, ⟨.polynomial 74, [83, 18, 13, 94, 14, 93, 63], ⟨168, true, (184273/1000000)⟩⟩, ⟨.polynomial 75, [80, 94, 46, 23, 43, 95, 61], ⟨156, true, (161233/1000000)⟩⟩, ⟨.polynomial 76, [25, 88, 73, 30, 22, 19, 55], ⟨58, true, (67913/250000)⟩⟩]
def state14 : List Endpoint := [⟨58, true, (67913/250000)⟩, ⟨156, true, (161233/1000000)⟩, ⟨168, true, (184273/1000000)⟩, ⟨146, true, (41969/200000)⟩, ⟨68, true, (21331/200000)⟩, ⟨46, true, (54349/500000)⟩, ⟨468, true, (115329/1000000)⟩, ⟨148, true, (121231/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [24, 89, 95, 91, 23, 90, 70], ⟨178, true, (77501/500000)⟩⟩, ⟨.polynomial 20, [96, 19, 22, 91, 23, 90, 71], ⟨789, true, (7401/50000)⟩⟩, ⟨.polynomial 77, [42, 91, 1, 22, 76, 92, 58], ⟨578, true, (30111/250000)⟩⟩, ⟨.polynomial 21, [8, 13, 99, 94, 30, 89, 71], ⟨469, true, (112761/500000)⟩⟩, ⟨.polynomial 22, [103, 14, 100, 92, 29, 90, 72], ⟨569, true, (35961/200000)⟩⟩, ⟨.polynomial 24, [9, 15, 26, 91, 101, 22, 73], ⟨689, true, (99377/500000)⟩⟩, ⟨.polynomial 78, [88, 39, 32, 99, 35, 93, 71], ⟨127, true, (10497/62500)⟩⟩, ⟨.polynomial 79, [84, 40, 32, 97, 34, 94, 69], ⟨279, true, (61301/500000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (61301/500000)⟩, ⟨127, true, (10497/62500)⟩, ⟨689, true, (99377/500000)⟩, ⟨569, true, (35961/200000)⟩, ⟨469, true, (112761/500000)⟩, ⟨578, true, (30111/250000)⟩, ⟨789, true, (7401/50000)⟩, ⟨178, true, (77501/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 80, [43, 37, 103, 92, 16, 88, 57], ⟨47, true, (30993/250000)⟩⟩, ⟨.polynomial 81, [111, 46, 32, 102, 39, 89, 63], ⟨37, true, (289/2500)⟩⟩, ⟨.polynomial 82, [41, 50, 38, 97, 112, 52, 66], ⟨57, true, (21829/100000)⟩⟩, ⟨.polynomial 27, [114, 12, 105, 109, 111, 97, 80], ⟨136, true, (5243/40000)⟩⟩, ⟨.polynomial 83, [103, 107, 40, 97, 114, 47, 82], ⟨178, true, (158351/1000000)⟩⟩, ⟨.polynomial 30, [46, 4, 103], ⟨24, true, (367949/1000000)⟩⟩, ⟨.polynomial 33, [27, 110, 58], ⟨39, true, (403027/1000000)⟩⟩, ⟨.polynomial 34, [5, 110, 52], ⟨38, true, (164357/500000)⟩⟩]
def state16 : List Endpoint := [⟨38, true, (164357/500000)⟩, ⟨39, true, (403027/1000000)⟩, ⟨24, true, (367949/1000000)⟩, ⟨178, true, (158351/1000000)⟩, ⟨136, true, (5243/40000)⟩, ⟨57, true, (21829/100000)⟩, ⟨37, true, (289/2500)⟩, ⟨47, true, (30993/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [21, 114, 19], ⟨14, true, (411543/1000000)⟩⟩, ⟨.polynomial 36, [22, 113, 13], ⟨49, true, (21361/50000)⟩⟩, ⟨.polynomial 37, [117, 116, 19], ⟨15, true, (347233/1000000)⟩⟩, ⟨.polynomial 38, [118, 115, 14], ⟨59, true, (73161/200000)⟩⟩, ⟨.polynomial 39, [118, 24, 22], ⟨18, true, (47991/125000)⟩⟩, ⟨.polynomial 41, [25, 117, 15], ⟨89, true, (398409/1000000)⟩⟩, ⟨.polynomial 84, [112, 14, 63], ⟨249, true, (406199/1000000)⟩⟩, ⟨.polynomial 43, [110, 108, 20], ⟨258, true, (76611/250000)⟩⟩]
def state17 : List Endpoint := [⟨258, true, (76611/250000)⟩, ⟨249, true, (406199/1000000)⟩, ⟨89, true, (398409/1000000)⟩, ⟨18, true, (47991/125000)⟩, ⟨59, true, (73161/200000)⟩, ⟨15, true, (347233/1000000)⟩, ⟨49, true, (21361/50000)⟩, ⟨14, true, (411543/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 44, [17, 109, 11], ⟨128, true, (419303/1000000)⟩⟩, ⟨.polynomial 45, [110, 17, 23], ⟨289, true, (181811/500000)⟩⟩, ⟨.polynomial 48, [50, 94], ⟨127, true, (89207/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [97, 117, 18, 60, 11, 119, 110], ⟨378, true, (125173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [96, 114, 126, 129, 14, 89], ⟨46, false, (168617/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [97, 115, 127, 130, 19, 122, 109], ⟨367, true, (9797/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [98, 116, 128, 131, 15, 62, 39], ⟨369, true, (10183/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,5, false⟩, [99, 117, 129, 132, 42, 51, 110], ⟨456, true, (38803/200000)⟩⟩]
def state18 : List Endpoint := [⟨456, true, (38803/200000)⟩, ⟨369, true, (10183/50000)⟩, ⟨367, true, (9797/100000)⟩, ⟨46, false, (168617/500000)⟩, ⟨378, true, (125173/1000000)⟩, ⟨127, true, (89207/500000)⟩, ⟨289, true, (181811/500000)⟩, ⟨128, true, (419303/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨456, true, (38803/200000)⟩, ⟨369, true, (10183/50000)⟩, ⟨367, true, (9797/100000)⟩, ⟨46, false, (168617/500000)⟩, ⟨378, true, (125173/1000000)⟩, ⟨127, true, (89207/500000)⟩, ⟨289, true, (181811/500000)⟩, ⟨128, true, (419303/1000000)⟩, ⟨258, true, (76611/250000)⟩, ⟨249, true, (406199/1000000)⟩, ⟨89, true, (398409/1000000)⟩, ⟨18, true, (47991/125000)⟩, ⟨59, true, (73161/200000)⟩, ⟨15, true, (347233/1000000)⟩, ⟨49, true, (21361/50000)⟩, ⟨14, true, (411543/1000000)⟩, ⟨39, true, (403027/1000000)⟩, ⟨178, true, (158351/1000000)⟩, ⟨136, true, (5243/40000)⟩, ⟨57, true, (21829/100000)⟩, ⟨37, true, (289/2500)⟩, ⟨47, true, (30993/250000)⟩, ⟨279, true, (61301/500000)⟩, ⟨569, true, (35961/200000)⟩, ⟨578, true, (30111/250000)⟩, ⟨58, true, (67913/250000)⟩, ⟨156, true, (161233/1000000)⟩, ⟨146, true, (41969/200000)⟩, ⟨68, true, (21331/200000)⟩, ⟨46, true, (54349/500000)⟩, ⟨468, true, (115329/1000000)⟩, ⟨148, true, (121231/1000000)⟩, ⟨139, true, (69629/500000)⟩, ⟨45, true, (12707/62500)⟩, ⟨123, true, (42799/250000)⟩, ⟨368, true, (314973/1000000)⟩, ⟨246, true, (178193/500000)⟩, ⟨245, true, (335601/1000000)⟩, ⟨79, true, (41099/125000)⟩, ⟨28, true, (336977/1000000)⟩, ⟨239, true, (84171/500000)⟩, ⟨27, true, (150977/1000000)⟩, ⟨179, true, (50779/500000)⟩, ⟨267, true, (16027/125000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨356, true, (390393/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (358488972497/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 27, 29, 32, 33, 35, 36, 37, 38, 39, 41, 43, 44, 46, 51, 52, 54, 62, 64, 65, 66, 68, 70, 71, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [67, 85, 96, 99, 14, 9, 75], ⟨469, true, (14711/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [68, 86, 97, 100, 26, 9, 74], ⟨568, true, (53843/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [69, 87, 98, 101, 40, 24, 44], ⟨679, true, (156157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [70, 88, 99, 102, 13, 9, 73], ⟨689, true, (219677/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [70, 88, 97, 45, 37, 41, 81], ⟨457, true, (155963/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [71, 89, 98, 46, 34, 41, 35], ⟨467, true, (154809/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [72, 90, 99, 47, 20, 15, 80], ⟨479, true, (208507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [71, 87, 26, 27, 102, 39, 79], ⟨179, true, (52383/500000)⟩⟩]
def state19 : List Endpoint := [⟨179, true, (52383/500000)⟩, ⟨479, true, (208507/1000000)⟩, ⟨467, true, (154809/1000000)⟩, ⟨457, true, (155963/1000000)⟩, ⟨689, true, (219677/1000000)⟩, ⟨679, true, (156157/1000000)⟩, ⟨568, true, (53843/200000)⟩, ⟨469, true, (14711/62500)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 4,1, false⟩, [71, 12, 101, 28, 23, 91, 39], ⟨147, true, (240531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [72, 13, 102, 29, 22, 90, 82], ⟨157, true, (160549/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [69, 36, 106, 107, 111, 102, 44], ⟨236, true, (65677/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [70, 37, 107, 108, 50, 19, 18], ⟨268, true, (330513/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [71, 38, 108, 109, 105, 36, 29], ⟨678, true, (106471/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [71, 36, 107, 110, 111, 29], ⟨36, true, (135783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [71, 94, 100, 105, 113, 0, 111], ⟨67, true, (98423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [71, 10, 101, 104, 100, 42, 41], ⟨167, true, (23589/200000)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (23589/200000)⟩, ⟨67, true, (98423/1000000)⟩, ⟨36, true, (135783/1000000)⟩, ⟨678, true, (106471/1000000)⟩, ⟨268, true, (330513/1000000)⟩, ⟨236, true, (65677/500000)⟩, ⟨157, true, (160549/500000)⟩, ⟨147, true, (240531/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [63, 10, 59, 105, 106, 98, 51], ⟨378, true, (125359/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,5, false⟩, [69, 4, 101, 60, 54, 17, 94], ⟨457, true, (156039/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [68, 8, 97, 98, 100, 95, 49], ⟨478, true, (96059/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [67, 36, 2, 98, 120, 119, 58], ⟨27, true, (39919/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [68, 37, 3, 99, 9, 105, 8], ⟨267, true, (66907/500000)⟩⟩, ⟨.polynomial 85, [58, 90], ⟨45, true, (8907/40000)⟩⟩, ⟨.polynomial 50, [2, 43, 111], ⟨24, true, (47081/125000)⟩⟩, ⟨.polynomial 51, [3, 116, 107], ⟨28, true, (86419/250000)⟩⟩]
def state21 : List Endpoint := [⟨28, true, (86419/250000)⟩, ⟨24, true, (47081/125000)⟩, ⟨45, true, (8907/40000)⟩, ⟨267, true, (66907/500000)⟩, ⟨27, true, (39919/250000)⟩, ⟨478, true, (96059/1000000)⟩, ⟨457, true, (156039/1000000)⟩, ⟨378, true, (125359/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 52, [10, 120, 42], ⟨13, true, (179929/500000)⟩⟩, ⟨.polynomial 53, [45, 118, 8], ⟨38, true, (333959/1000000)⟩⟩, ⟨.polynomial 54, [12, 120, 27], ⟨39, true, (432443/1000000)⟩⟩, ⟨.polynomial 56, [56, 121, 26], ⟨49, true, (218537/500000)⟩⟩, ⟨.polynomial 58, [124, 13, 12], ⟨17, true, (38671/125000)⟩⟩, ⟨.polynomial 60, [14, 123, 26], ⟨79, true, (17379/50000)⟩⟩, ⟨.polynomial 61, [58, 124, 26], ⟨89, true, (104833/250000)⟩⟩, ⟨.polynomial 62, [120, 117, 13], ⟨245, true, (342039/1000000)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (342039/1000000)⟩, ⟨89, true, (104833/250000)⟩, ⟨79, true, (17379/50000)⟩, ⟨17, true, (38671/125000)⟩, ⟨49, true, (218537/500000)⟩, ⟨39, true, (432443/1000000)⟩, ⟨38, true, (333959/1000000)⟩, ⟨13, true, (179929/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨245, true, (342039/1000000)⟩, ⟨89, true, (104833/250000)⟩, ⟨79, true, (17379/50000)⟩, ⟨17, true, (38671/125000)⟩, ⟨49, true, (218537/500000)⟩, ⟨39, true, (432443/1000000)⟩, ⟨38, true, (333959/1000000)⟩, ⟨13, true, (179929/500000)⟩, ⟨28, true, (86419/250000)⟩, ⟨24, true, (47081/125000)⟩, ⟨45, true, (8907/40000)⟩, ⟨267, true, (66907/500000)⟩, ⟨27, true, (39919/250000)⟩, ⟨478, true, (96059/1000000)⟩, ⟨457, true, (156039/1000000)⟩, ⟨378, true, (125359/1000000)⟩, ⟨678, true, (106471/1000000)⟩, ⟨157, true, (160549/500000)⟩, ⟨147, true, (240531/1000000)⟩, ⟨179, true, (52383/500000)⟩, ⟨479, true, (208507/1000000)⟩, ⟨467, true, (154809/1000000)⟩, ⟨689, true, (219677/1000000)⟩, ⟨568, true, (53843/200000)⟩, ⟨369, true, (10183/50000)⟩, ⟨367, true, (9797/100000)⟩, ⟨46, false, (168617/500000)⟩, ⟨127, true, (89207/500000)⟩, ⟨258, true, (76611/250000)⟩, ⟨18, true, (47991/125000)⟩, ⟨59, true, (73161/200000)⟩, ⟨15, true, (347233/1000000)⟩, ⟨14, true, (411543/1000000)⟩, ⟨178, true, (158351/1000000)⟩, ⟨136, true, (5243/40000)⟩, ⟨279, true, (61301/500000)⟩, ⟨58, true, (67913/250000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨356, true, (390393/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (358488972497/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 22, 23, 24, 25, 26, 28, 30, 33, 34, 35, 37, 40, 43, 44, 45, 47, 49, 50, 54, 57, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 86, [83, 27, 18], ⟨124, true, (102389/200000)⟩⟩, ⟨.polynomial 63, [84, 12, 22], ⟨246, true, (381623/1000000)⟩⟩, ⟨.polynomial 64, [85, 37, 22], ⟨249, true, (424109/1000000)⟩⟩, ⟨.polynomial 65, [30, 81, 36], ⟨128, true, (85953/200000)⟩⟩, ⟨.polynomial 66, [15, 82, 20], ⟨268, true, (66657/200000)⟩⟩, ⟨.polynomial 67, [78, 20, 38], ⟨138, true, (37671/100000)⟩⟩, ⟨.polynomial 68, [31, 21, 22], ⟨368, true, (1649/5000)⟩⟩, ⟨.polynomial 3, [99, 95, 12, 98, 59], ⟨36, true, (140053/1000000)⟩⟩]
def state23 : List Endpoint := [⟨36, true, (140053/1000000)⟩, ⟨368, true, (1649/5000)⟩, ⟨138, true, (37671/100000)⟩, ⟨268, true, (66657/200000)⟩, ⟨128, true, (85953/200000)⟩, ⟨249, true, (424109/1000000)⟩, ⟨246, true, (381623/1000000)⟩, ⟨124, true, (102389/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [103, 83, 15, 94, 66], ⟨123, true, (87337/500000)⟩⟩, ⟨.polynomial 9, [8, 74, 88, 78, 48], ⟨129, true, (28319/250000)⟩⟩, ⟨.polynomial 10, [85, 75, 44, 76, 48], ⟨139, true, (8741/62500)⟩⟩, ⟨.polynomial 12, [17, 82, 47, 87, 54], ⟨48, true, (120413/1000000)⟩⟩, ⟨.polynomial 71, [88, 79, 6, 83, 55], ⟨148, true, (125333/1000000)⟩⟩, ⟨.polynomial 72, [89, 36, 6, 84, 56], ⟨468, true, (59551/500000)⟩⟩, ⟨.polynomial 14, [14, 104, 86, 107, 13, 105, 62], ⟨46, true, (13997/125000)⟩⟩, ⟨.polynomial 87, [15, 103, 85, 108, 12, 106, 41], ⟨259, true, (236929/1000000)⟩⟩]
def state24 : List Endpoint := [⟨259, true, (236929/1000000)⟩, ⟨46, true, (13997/125000)⟩, ⟨468, true, (59551/500000)⟩, ⟨148, true, (125333/1000000)⟩, ⟨48, true, (120413/1000000)⟩, ⟨139, true, (8741/62500)⟩, ⟨129, true, (28319/250000)⟩, ⟨123, true, (87337/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 73, [83, 109, 12, 107, 44, 106, 64], ⟨68, true, (112099/1000000)⟩⟩, ⟨.polynomial 18, [16, 105, 96, 21, 15, 106, 76], ⟨146, true, (55649/250000)⟩⟩, ⟨.polynomial 74, [97, 19, 13, 107, 14, 106, 77], ⟨168, true, (98897/500000)⟩⟩, ⟨.polynomial 75, [94, 107, 53, 49, 59, 108, 75], ⟨156, true, (165003/1000000)⟩⟩, ⟨.polynomial 76, [51, 102, 87, 29, 49, 20, 69], ⟨58, true, (297403/1000000)⟩⟩, ⟨.polynomial 19, [24, 103, 108, 20, 50, 104, 84], ⟨178, true, (32901/200000)⟩⟩, ⟨.polynomial 20, [109, 19, 23, 105, 24, 104, 85], ⟨789, true, (40641/250000)⟩⟩, ⟨.polynomial 77, [40, 105, 1, 23, 90, 106, 72], ⟨578, true, (31479/250000)⟩⟩]
def state25 : List Endpoint := [⟨578, true, (31479/250000)⟩, ⟨789, true, (40641/250000)⟩, ⟨178, true, (32901/200000)⟩, ⟨58, true, (297403/1000000)⟩, ⟨156, true, (165003/1000000)⟩, ⟨168, true, (98897/500000)⟩, ⟨146, true, (55649/250000)⟩, ⟨68, true, (112099/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 21, [9, 14, 112, 23, 28, 103, 85], ⟨469, true, (29837/125000)⟩⟩, ⟨.polynomial 22, [116, 15, 113, 106, 55, 104, 86], ⟨569, true, (184193/1000000)⟩⟩, ⟨.polynomial 79, [96, 38, 56, 109, 30, 106, 81], ⟨279, true, (25947/200000)⟩⟩, ⟨.polynomial 80, [40, 34, 114, 104, 15, 100, 69], ⟨47, true, (63223/500000)⟩⟩, ⟨.polynomial 81, [122, 43, 57, 113, 36, 101, 75], ⟨37, true, (61489/500000)⟩⟩, ⟨.polynomial 82, [38, 46, 61, 109, 123, 43, 78], ⟨57, true, (232681/1000000)⟩⟩, ⟨.polynomial 27, [125, 10, 116, 120, 122, 109, 92], ⟨136, true, (131583/1000000)⟩⟩, ⟨.polynomial 83, [30, 118, 63, 109, 125, 44, 94], ⟨178, true, (82691/500000)⟩⟩]
def state26 : List Endpoint := [⟨178, true, (82691/500000)⟩, ⟨136, true, (131583/1000000)⟩, ⟨57, true, (232681/1000000)⟩, ⟨37, true, (61489/500000)⟩, ⟨47, true, (63223/500000)⟩, ⟨279, true, (25947/200000)⟩, ⟨569, true, (184193/1000000)⟩, ⟨469, true, (29837/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 30, [44, 4, 115], ⟨24, true, (189561/500000)⟩⟩, ⟨.polynomial 33, [25, 121, 57], ⟨39, true, (436713/1000000)⟩⟩, ⟨.polynomial 34, [5, 121, 49], ⟨38, true, (341337/1000000)⟩⟩, ⟨.polynomial 35, [20, 125, 17], ⟨14, true, (106893/250000)⟩⟩, ⟨.polynomial 36, [21, 124, 11], ⟨49, true, (55459/125000)⟩⟩, ⟨.polynomial 37, [128, 127, 17], ⟨15, true, (351003/1000000)⟩⟩, ⟨.polynomial 38, [129, 126, 12], ⟨59, true, (370193/1000000)⟩⟩, ⟨.polynomial 39, [129, 22, 20], ⟨18, true, (402893/1000000)⟩⟩]
def state27 : List Endpoint := [⟨18, true, (402893/1000000)⟩, ⟨59, true, (370193/1000000)⟩, ⟨15, true, (351003/1000000)⟩, ⟨49, true, (55459/125000)⟩, ⟨14, true, (106893/250000)⟩, ⟨38, true, (341337/1000000)⟩, ⟨39, true, (436713/1000000)⟩, ⟨24, true, (189561/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨18, true, (402893/1000000)⟩, ⟨59, true, (370193/1000000)⟩, ⟨15, true, (351003/1000000)⟩, ⟨49, true, (55459/125000)⟩, ⟨14, true, (106893/250000)⟩, ⟨38, true, (341337/1000000)⟩, ⟨39, true, (436713/1000000)⟩, ⟨24, true, (189561/500000)⟩, ⟨178, true, (82691/500000)⟩, ⟨136, true, (131583/1000000)⟩, ⟨57, true, (232681/1000000)⟩, ⟨37, true, (61489/500000)⟩, ⟨47, true, (63223/500000)⟩, ⟨279, true, (25947/200000)⟩, ⟨578, true, (31479/250000)⟩, ⟨789, true, (40641/250000)⟩, ⟨58, true, (297403/1000000)⟩, ⟨156, true, (165003/1000000)⟩, ⟨146, true, (55649/250000)⟩, ⟨68, true, (112099/1000000)⟩, ⟨259, true, (236929/1000000)⟩, ⟨46, true, (13997/125000)⟩, ⟨468, true, (59551/500000)⟩, ⟨148, true, (125333/1000000)⟩, ⟨139, true, (8741/62500)⟩, ⟨123, true, (87337/500000)⟩, ⟨368, true, (1649/5000)⟩, ⟨246, true, (381623/1000000)⟩, ⟨124, true, (102389/200000)⟩, ⟨245, true, (342039/1000000)⟩, ⟨79, true, (17379/50000)⟩, ⟨17, true, (38671/125000)⟩, ⟨28, true, (86419/250000)⟩, ⟨45, true, (8907/40000)⟩, ⟨267, true, (66907/500000)⟩, ⟨27, true, (39919/250000)⟩, ⟨179, true, (52383/500000)⟩, ⟨479, true, (208507/1000000)⟩, ⟨689, true, (219677/1000000)⟩, ⟨127, true, (89207/500000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨356, true, (390393/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨135, false, (34327/40000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (358488972497/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 29, 31, 33, 38, 39, 40, 42, 43, 48, 50, 51, 52, 59, 60, 62, 67, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 41, [19, 91, 38], ⟨89, true, (53097/125000)⟩⟩, ⟨.polynomial 84, [87, 14, 38], ⟨249, true, (215621/500000)⟩⟩, ⟨.polynomial 43, [85, 83, 16], ⟨258, true, (77979/250000)⟩⟩, ⟨.polynomial 44, [42, 84, 11], ⟨128, true, (109199/250000)⟩⟩, ⟨.polynomial 45, [85, 17, 19], ⟨289, true, (385299/1000000)⟩⟩, ⟨.polynomial 48, [36, 69], ⟨127, true, (4537/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [72, 92, 18, 41, 11, 93, 85], ⟨378, true, (25379/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [71, 89, 100, 103, 14, 64], ⟨46, false, (334777/1000000)⟩⟩]
def state28 : List Endpoint := [⟨46, false, (334777/1000000)⟩, ⟨378, true, (25379/200000)⟩, ⟨127, true, (4537/25000)⟩, ⟨289, true, (385299/1000000)⟩, ⟨128, true, (109199/250000)⟩, ⟨258, true, (77979/250000)⟩, ⟨249, true, (215621/500000)⟩, ⟨89, true, (53097/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [72, 90, 101, 104, 19, 96, 84], ⟨367, true, (12449/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [73, 91, 102, 105, 15, 49, 33], ⟨369, true, (211403/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [74, 92, 103, 106, 13, 8, 82], ⟨469, true, (122251/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [75, 93, 104, 107, 27, 8, 81], ⟨568, true, (138041/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [76, 94, 105, 108, 13, 32, 81], ⟨569, true, (18561/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [77, 95, 106, 109, 43, 26, 49], ⟨679, true, (32731/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [78, 96, 107, 110, 13, 9, 81], ⟨689, true, (230243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [78, 96, 105, 50, 48, 44, 89], ⟨457, true, (160567/1000000)⟩⟩]
def state29 : List Endpoint := [⟨457, true, (160567/1000000)⟩, ⟨689, true, (230243/1000000)⟩, ⟨679, true, (32731/200000)⟩, ⟨569, true, (18561/100000)⟩, ⟨568, true, (138041/500000)⟩, ⟨469, true, (122251/500000)⟩, ⟨369, true, (211403/1000000)⟩, ⟨367, true, (12449/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [79, 97, 106, 51, 20, 44, 39], ⟨147, true, (31029/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [80, 98, 107, 52, 38, 44, 39], ⟨467, true, (162267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [81, 99, 108, 53, 21, 16, 89], ⟨479, true, (21591/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [80, 96, 29, 30, 111, 43, 88], ⟨179, true, (13213/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [80, 13, 110, 31, 22, 98, 90], ⟨157, true, (80561/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [77, 38, 114, 115, 119, 110, 46], ⟨236, true, (131859/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [78, 39, 115, 116, 54, 19, 18], ⟨268, true, (338741/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [79, 40, 116, 117, 113, 37, 31], ⟨678, true, (54143/500000)⟩⟩]
def state30 : List Endpoint := [⟨678, true, (54143/500000)⟩, ⟨268, true, (338741/1000000)⟩, ⟨236, true, (131859/1000000)⟩, ⟨157, true, (80561/250000)⟩, ⟨179, true, (13213/125000)⟩, ⟨479, true, (21591/100000)⟩, ⟨467, true, (162267/1000000)⟩, ⟨147, true, (31029/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [79, 11, 115, 118, 119, 30], ⟨36, true, (140673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [79, 102, 108, 113, 121, 0, 119], ⟨67, true, (99043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [79, 10, 109, 112, 108, 44, 43], ⟨167, true, (30043/250000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [71, 9, 61, 113, 114, 106, 53], ⟨378, true, (797/6250)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,8, true⟩, [75, 7, 104, 105, 107, 102, 51], ⟨478, true, (96503/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [74, 37, 1, 105, 127, 126, 61], ⟨27, true, (161431/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 2,6, true⟩, [75, 38, 2, 106, 8, 112, 7], ⟨267, true, (27087/200000)⟩⟩, ⟨.polynomial 50, [1, 43, 117], ⟨24, true, (380877/1000000)⟩⟩]
def state31 : List Endpoint := [⟨24, true, (380877/1000000)⟩, ⟨267, true, (27087/200000)⟩, ⟨27, true, (161431/1000000)⟩, ⟨478, true, (96503/1000000)⟩, ⟨378, true, (797/6250)⟩, ⟨167, true, (30043/250000)⟩, ⟨67, true, (99043/1000000)⟩, ⟨36, true, (140673/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨24, true, (380877/1000000)⟩, ⟨267, true, (27087/200000)⟩, ⟨27, true, (161431/1000000)⟩, ⟨478, true, (96503/1000000)⟩, ⟨378, true, (797/6250)⟩, ⟨167, true, (30043/250000)⟩, ⟨67, true, (99043/1000000)⟩, ⟨36, true, (140673/1000000)⟩, ⟨678, true, (54143/500000)⟩, ⟨268, true, (338741/1000000)⟩, ⟨236, true, (131859/1000000)⟩, ⟨157, true, (80561/250000)⟩, ⟨179, true, (13213/125000)⟩, ⟨479, true, (21591/100000)⟩, ⟨467, true, (162267/1000000)⟩, ⟨147, true, (31029/125000)⟩, ⟨457, true, (160567/1000000)⟩, ⟨689, true, (230243/1000000)⟩, ⟨679, true, (32731/200000)⟩, ⟨569, true, (18561/100000)⟩, ⟨568, true, (138041/500000)⟩, ⟨469, true, (122251/500000)⟩, ⟨369, true, (211403/1000000)⟩, ⟨367, true, (12449/125000)⟩, ⟨46, false, (334777/1000000)⟩, ⟨127, true, (4537/25000)⟩, ⟨258, true, (77979/250000)⟩, ⟨18, true, (402893/1000000)⟩, ⟨15, true, (351003/1000000)⟩, ⟨14, true, (106893/250000)⟩, ⟨178, true, (82691/500000)⟩, ⟨136, true, (131583/1000000)⟩, ⟨37, true, (61489/500000)⟩, ⟨279, true, (25947/200000)⟩, ⟨58, true, (297403/1000000)⟩, ⟨68, true, (112099/1000000)⟩, ⟨46, true, (13997/125000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨356, true, (390393/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (358488972497/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 29, 32, 34, 36, 40, 41, 43, 45, 48, 51, 53, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129, 130] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 51, [2, 85, 76], ⟨28, true, (347431/1000000)⟩⟩, ⟨.polynomial 52, [8, 89, 32], ⟨13, true, (45657/125000)⟩⟩, ⟨.polynomial 53, [34, 87, 6], ⟨38, true, (171749/500000)⟩⟩, ⟨.polynomial 54, [10, 89, 25], ⟨39, true, (111269/250000)⟩⟩, ⟨.polynomial 56, [40, 90, 25], ⟨49, true, (224739/500000)⟩⟩, ⟨.polynomial 57, [94, 91, 24], ⟨59, true, (37161/100000)⟩⟩, ⟨.polynomial 58, [94, 12, 11], ⟨17, true, (62443/200000)⟩⟩, ⟨.polynomial 60, [13, 93, 25], ⟨79, true, (177849/500000)⟩⟩]
def state32 : List Endpoint := [⟨79, true, (177849/500000)⟩, ⟨17, true, (62443/200000)⟩, ⟨59, true, (37161/100000)⟩, ⟨49, true, (224739/500000)⟩, ⟨39, true, (111269/250000)⟩, ⟨38, true, (171749/500000)⟩, ⟨13, true, (45657/125000)⟩, ⟨28, true, (347431/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 61, [43, 94, 25], ⟨89, true, (217671/500000)⟩⟩, ⟨.polynomial 62, [90, 87, 25], ⟨245, true, (346567/1000000)⟩⟩, ⟨.polynomial 86, [91, 35, 25], ⟨124, true, (65339/125000)⟩⟩, ⟨.polynomial 63, [92, 12, 25], ⟨246, true, (195351/500000)⟩⟩, ⟨.polynomial 64, [93, 45, 25], ⟨249, true, (87729/200000)⟩⟩, ⟨.polynomial 65, [38, 89, 43], ⟨128, true, (219931/500000)⟩⟩, ⟨.polynomial 67, [85, 18, 44], ⟨138, true, (192951/500000)⟩⟩, ⟨.polynomial 68, [38, 19, 23], ⟨368, true, (167699/500000)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (167699/500000)⟩, ⟨138, true, (192951/500000)⟩, ⟨128, true, (219931/500000)⟩, ⟨249, true, (87729/200000)⟩, ⟨246, true, (195351/500000)⟩, ⟨124, true, (65339/125000)⟩, ⟨245, true, (346567/1000000)⟩, ⟨89, true, (217671/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 3, [106, 102, 12, 105, 67], ⟨36, true, (141887/1000000)⟩⟩, ⟨.polynomial 69, [109, 90, 15, 101, 74], ⟨123, true, (176429/1000000)⟩⟩, ⟨.polynomial 70, [18, 88, 47, 8, 66], ⟨45, true, (57243/250000)⟩⟩, ⟨.polynomial 88, [46, 83, 106, 84, 71], ⟨189, true, (95313/1000000)⟩⟩, ⟨.polynomial 9, [9, 83, 97, 87, 59], ⟨129, true, (28823/250000)⟩⟩, ⟨.polynomial 10, [94, 84, 52, 85, 59], ⟨139, true, (139963/1000000)⟩⟩, ⟨.polynomial 89, [58, 99, 110, 10, 61], ⟨26, true, (47063/500000)⟩⟩, ⟨.polynomial 12, [20, 92, 57, 97, 66], ⟨48, true, (12743/100000)⟩⟩]
def state34 : List Endpoint := [⟨48, true, (12743/100000)⟩, ⟨26, true, (47063/500000)⟩, ⟨139, true, (139963/1000000)⟩, ⟨129, true, (28823/250000)⟩, ⟨189, true, (95313/1000000)⟩, ⟨45, true, (57243/250000)⟩, ⟨123, true, (176429/1000000)⟩, ⟨36, true, (141887/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 71, [98, 89, 9, 93, 67], ⟨148, true, (127161/1000000)⟩⟩, ⟨.polynomial 72, [99, 45, 9, 94, 68], ⟨468, true, (6079/50000)⟩⟩, ⟨.polynomial 14, [16, 114, 96, 3, 15, 115, 73], ⟨46, true, (28473/250000)⟩⟩, ⟨.polynomial 87, [17, 113, 95, 4, 14, 116, 51], ⟨259, true, (244277/1000000)⟩⟩, ⟨.polynomial 73, [93, 5, 14, 117, 54, 116, 75], ⟨68, true, (11421/100000)⟩⟩, ⟨.polynomial 18, [18, 115, 106, 24, 17, 116, 87], ⟨146, true, (227991/1000000)⟩⟩, ⟨.polynomial 74, [107, 21, 39, 117, 16, 116, 88], ⟨168, true, (101537/500000)⟩⟩, ⟨.polynomial 75, [104, 117, 62, 25, 71, 118, 86], ⟨156, true, (6647/40000)⟩⟩]
def state35 : List Endpoint := [⟨156, true, (6647/40000)⟩, ⟨168, true, (101537/500000)⟩, ⟨146, true, (227991/1000000)⟩, ⟨68, true, (11421/100000)⟩, ⟨259, true, (244277/1000000)⟩, ⟨46, true, (28473/250000)⟩, ⟨468, true, (6079/50000)⟩, ⟨148, true, (127161/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 76, [60, 112, 97, 32, 59, 22, 80], ⟨58, true, (12343/40000)⟩⟩, ⟨.polynomial 19, [26, 113, 118, 22, 60, 114, 95], ⟨178, true, (21119/125000)⟩⟩, ⟨.polynomial 20, [119, 21, 25, 115, 26, 114, 96], ⟨789, true, (167841/1000000)⟩⟩, ⟨.polynomial 77, [46, 115, 1, 25, 100, 116, 83], ⟨578, true, (64331/500000)⟩⟩, ⟨.polynomial 21, [9, 15, 122, 25, 31, 113, 96], ⟨469, true, (15303/62500)⟩⟩, ⟨.polynomial 22, [126, 16, 123, 116, 31, 114, 97], ⟨569, true, (185913/1000000)⟩⟩, ⟨.polynomial 79, [106, 40, 32, 119, 33, 116, 92], ⟨279, true, (66213/500000)⟩⟩, ⟨.polynomial 80, [42, 37, 124, 114, 15, 110, 81], ⟨47, true, (64189/500000)⟩⟩]
def state36 : List Endpoint := [⟨47, true, (64189/500000)⟩, ⟨279, true, (66213/500000)⟩, ⟨569, true, (185913/1000000)⟩, ⟨469, true, (15303/62500)⟩, ⟨578, true, (64331/500000)⟩, ⟨789, true, (167841/1000000)⟩, ⟨178, true, (21119/125000)⟩, ⟨58, true, (12343/40000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨47, true, (64189/500000)⟩, ⟨279, true, (66213/500000)⟩, ⟨569, true, (185913/1000000)⟩, ⟨469, true, (15303/62500)⟩, ⟨578, true, (64331/500000)⟩, ⟨789, true, (167841/1000000)⟩, ⟨58, true, (12343/40000)⟩, ⟨156, true, (6647/40000)⟩, ⟨168, true, (101537/500000)⟩, ⟨146, true, (227991/1000000)⟩, ⟨68, true, (11421/100000)⟩, ⟨259, true, (244277/1000000)⟩, ⟨46, true, (28473/250000)⟩, ⟨468, true, (6079/50000)⟩, ⟨148, true, (127161/1000000)⟩, ⟨48, true, (12743/100000)⟩, ⟨26, true, (47063/500000)⟩, ⟨139, true, (139963/1000000)⟩, ⟨189, true, (95313/1000000)⟩, ⟨45, true, (57243/250000)⟩, ⟨123, true, (176429/1000000)⟩, ⟨36, true, (141887/1000000)⟩, ⟨368, true, (167699/500000)⟩, ⟨246, true, (195351/500000)⟩, ⟨124, true, (65339/125000)⟩, ⟨245, true, (346567/1000000)⟩, ⟨79, true, (177849/500000)⟩, ⟨17, true, (62443/200000)⟩, ⟨28, true, (347431/1000000)⟩, ⟨24, true, (380877/1000000)⟩, ⟨267, true, (27087/200000)⟩, ⟨27, true, (161431/1000000)⟩, ⟨478, true, (96503/1000000)⟩, ⟨378, true, (797/6250)⟩, ⟨236, true, (131859/1000000)⟩, ⟨157, true, (80561/250000)⟩, ⟨179, true, (13213/125000)⟩, ⟨479, true, (21591/100000)⟩, ⟨467, true, (162267/1000000)⟩, ⟨457, true, (160567/1000000)⟩, ⟨689, true, (230243/1000000)⟩, ⟨369, true, (211403/1000000)⟩, ⟨127, true, (4537/25000)⟩, ⟨18, true, (402893/1000000)⟩, ⟨14, true, (106893/250000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 28, 29, 30, 32, 33, 39, 40, 41, 42, 43, 44, 50, 51, 52, 53, 54, 56, 57, 62, 65, 67, 69, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 81, [96, 33, 43, 88, 28, 78, 53], ⟨37, true, (126003/1000000)⟩⟩, ⟨.polynomial 90, [35, 33, 23, 87, 88, 39, 53], ⟨347, true, (26401/250000)⟩⟩, ⟨.polynomial 82, [31, 37, 46, 86, 98, 41, 57], ⟨57, true, (237901/1000000)⟩⟩, ⟨.polynomial 27, [100, 10, 92, 96, 98, 86, 71], ⟨136, true, (131741/1000000)⟩⟩, ⟨.polynomial 83, [28, 94, 48, 86, 100, 36, 73], ⟨178, true, (169221/1000000)⟩⟩, ⟨.polynomial 30, [36, 5, 91], ⟨24, true, (382809/1000000)⟩⟩, ⟨.polynomial 91, [22, 99, 89], ⟨12, true, (140063/500000)⟩⟩, ⟨.polynomial 33, [28, 98, 48], ⟨39, true, (44629/100000)⟩⟩]
def state37 : List Endpoint := [⟨39, true, (44629/100000)⟩, ⟨12, true, (140063/500000)⟩, ⟨24, true, (382809/1000000)⟩, ⟨178, true, (169221/1000000)⟩, ⟨136, true, (131741/1000000)⟩, ⟨57, true, (237901/1000000)⟩, ⟨347, true, (26401/250000)⟩, ⟨37, true, (126003/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 34, [7, 98, 41], ⟨38, true, (346523/1000000)⟩⟩, ⟨.polynomial 35, [21, 102, 18], ⟨14, true, (434883/1000000)⟩⟩, ⟨.polynomial 36, [22, 101, 13], ⟨49, true, (22587/50000)⟩⟩, ⟨.polynomial 37, [105, 104, 18], ⟨15, true, (14087/40000)⟩⟩, ⟨.polynomial 38, [106, 103, 14], ⟨59, true, (371913/1000000)⟩⟩, ⟨.polynomial 39, [106, 23, 21], ⟨18, true, (102571/250000)⟩⟩, ⟨.polynomial 41, [24, 105, 54], ⟨89, true, (437453/1000000)⟩⟩, ⟨.polynomial 84, [101, 16, 52], ⟨249, true, (55167/125000)⟩⟩]
def state38 : List Endpoint := [⟨249, true, (55167/125000)⟩, ⟨89, true, (437453/1000000)⟩, ⟨18, true, (102571/250000)⟩, ⟨59, true, (371913/1000000)⟩, ⟨15, true, (14087/40000)⟩, ⟨49, true, (22587/50000)⟩, ⟨14, true, (434883/1000000)⟩, ⟨38, true, (346523/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 43, [100, 98, 20], ⟨258, true, (157331/500000)⟩⟩, ⟨.polynomial 44, [59, 99, 12], ⟨128, true, (443701/1000000)⟩⟩, ⟨.polynomial 45, [100, 19, 23], ⟨289, true, (393267/1000000)⟩⟩, ⟨.polynomial 48, [46, 86], ⟨127, true, (3663/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [89, 106, 20, 51, 11, 107, 101], ⟨378, true, (127603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [88, 104, 114, 37, 15, 81], ⟨46, false, (166983/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [89, 105, 115, 38, 117, 111, 102], ⟨356, true, (391067/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [90, 106, 116, 39, 22, 111, 101], ⟨367, true, (100257/1000000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (100257/1000000)⟩, ⟨356, true, (391067/1000000)⟩, ⟨46, false, (166983/500000)⟩, ⟨378, true, (127603/1000000)⟩, ⟨127, true, (3663/20000)⟩, ⟨289, true, (393267/1000000)⟩, ⟨128, true, (443701/1000000)⟩, ⟨258, true, (157331/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [91, 107, 117, 40, 16, 69, 41], ⟨369, true, (213569/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [92, 108, 118, 41, 14, 9, 99], ⟨469, true, (15531/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [93, 109, 119, 42, 32, 9, 98], ⟨568, true, (139571/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [94, 110, 120, 43, 14, 38, 98], ⟨569, true, (37521/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [95, 111, 121, 44, 54, 29, 64], ⟨679, true, (166557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [96, 112, 122, 45, 14, 10, 47], ⟨689, true, (118039/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [96, 112, 120, 61, 49, 55, 106], ⟨457, true, (81249/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [97, 113, 121, 62, 21, 55, 45], ⟨147, true, (252633/1000000)⟩⟩]
def state40 : List Endpoint := [⟨147, true, (252633/1000000)⟩, ⟨457, true, (81249/500000)⟩, ⟨689, true, (118039/500000)⟩, ⟨679, true, (166557/1000000)⟩, ⟨569, true, (37521/200000)⟩, ⟨568, true, (139571/500000)⟩, ⟨469, true, (15531/62500)⟩, ⟨369, true, (213569/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨147, true, (252633/1000000)⟩, ⟨457, true, (81249/500000)⟩, ⟨689, true, (118039/500000)⟩, ⟨679, true, (166557/1000000)⟩, ⟨569, true, (37521/200000)⟩, ⟨568, true, (139571/500000)⟩, ⟨469, true, (15531/62500)⟩, ⟨369, true, (213569/1000000)⟩, ⟨367, true, (100257/1000000)⟩, ⟨356, true, (391067/1000000)⟩, ⟨46, false, (166983/500000)⟩, ⟨378, true, (127603/1000000)⟩, ⟨127, true, (3663/20000)⟩, ⟨128, true, (443701/1000000)⟩, ⟨258, true, (157331/500000)⟩, ⟨249, true, (55167/125000)⟩, ⟨18, true, (102571/250000)⟩, ⟨15, true, (14087/40000)⟩, ⟨49, true, (22587/50000)⟩, ⟨14, true, (434883/1000000)⟩, ⟨39, true, (44629/100000)⟩, ⟨12, true, (140063/500000)⟩, ⟨178, true, (169221/1000000)⟩, ⟨136, true, (131741/1000000)⟩, ⟨57, true, (237901/1000000)⟩, ⟨347, true, (26401/250000)⟩, ⟨37, true, (126003/1000000)⟩, ⟨47, true, (64189/500000)⟩, ⟨279, true, (66213/500000)⟩, ⟨578, true, (64331/500000)⟩, ⟨58, true, (12343/40000)⟩, ⟨156, true, (6647/40000)⟩, ⟨146, true, (227991/1000000)⟩, ⟨68, true, (11421/100000)⟩, ⟨46, true, (28473/250000)⟩, ⟨468, true, (6079/50000)⟩, ⟨48, true, (12743/100000)⟩, ⟨26, true, (47063/500000)⟩, ⟨139, true, (139963/1000000)⟩, ⟨123, true, (176429/1000000)⟩, ⟨368, true, (167699/500000)⟩, ⟨246, true, (195351/500000)⟩, ⟨28, true, (347431/1000000)⟩, ⟨267, true, (27087/200000)⟩, ⟨27, true, (161431/1000000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 36, 38, 39, 41, 42, 44, 45, 47, 48, 49, 52, 54, 55, 60, 62, 63, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 129] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [66, 82, 90, 44, 34, 41, 35], ⟨467, true, (165659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [67, 83, 91, 45, 19, 16, 74], ⟨479, true, (4383/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [66, 81, 26, 28, 38, 83, 78], ⟨478, true, (96731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [67, 82, 27, 29, 95, 41, 74], ⟨179, true, (53009/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [67, 15, 94, 30, 21, 84, 76], ⟨157, true, (80659/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [64, 36, 98, 99, 101, 94, 44], ⟨236, true, (66057/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [65, 37, 99, 100, 48, 20, 19], ⟨268, true, (68379/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [66, 38, 100, 101, 97, 36, 29], ⟨678, true, (54621/500000)⟩⟩]
def state41 : List Endpoint := [⟨678, true, (54621/500000)⟩, ⟨268, true, (68379/200000)⟩, ⟨236, true, (66057/500000)⟩, ⟨157, true, (80659/250000)⟩, ⟨179, true, (53009/500000)⟩, ⟨478, true, (96731/1000000)⟩, ⟨479, true, (4383/20000)⟩, ⟨467, true, (165659/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [66, 12, 99, 102, 103, 28], ⟨36, true, (8879/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [66, 88, 93, 97, 46, 0, 103], ⟨67, true, (49681/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [66, 11, 94, 96, 93, 42, 41], ⟨167, true, (121057/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [59, 10, 54, 97, 98, 92, 51], ⟨378, true, (8021/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [63, 12, 90, 37, 6, 53, 95], ⟨267, true, (136419/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [62, 35, 1, 91, 109, 34, 55], ⟨27, true, (162097/1000000)⟩⟩, ⟨.polynomial 50, [0, 41, 100], ⟨24, true, (15339/40000)⟩⟩, ⟨.polynomial 51, [1, 105, 97], ⟨28, true, (348097/1000000)⟩⟩]
def state42 : List Endpoint := [⟨28, true, (348097/1000000)⟩, ⟨24, true, (15339/40000)⟩, ⟨27, true, (162097/1000000)⟩, ⟨267, true, (136419/1000000)⟩, ⟨378, true, (8021/62500)⟩, ⟨167, true, (121057/1000000)⟩, ⟨67, true, (49681/500000)⟩, ⟨36, true, (8879/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 52, [7, 109, 39], ⟨13, true, (73361/200000)⟩⟩, ⟨.polynomial 53, [43, 107, 5], ⟨38, true, (347339/1000000)⟩⟩, ⟨.polynomial 54, [9, 109, 25], ⟨39, true, (448633/1000000)⟩⟩, ⟨.polynomial 56, [53, 110, 25], ⟨49, true, (113847/250000)⟩⟩, ⟨.polynomial 57, [114, 111, 24], ⟨59, true, (74721/200000)⟩⟩, ⟨.polynomial 58, [114, 11, 10], ⟨17, true, (313419/1000000)⟩⟩, ⟨.polynomial 60, [12, 113, 25], ⟨79, true, (358919/1000000)⟩⟩, ⟨.polynomial 61, [56, 114, 25], ⟨89, true, (55411/125000)⟩⟩]
def state43 : List Endpoint := [⟨89, true, (55411/125000)⟩, ⟨79, true, (358919/1000000)⟩, ⟨17, true, (313419/1000000)⟩, ⟨59, true, (74721/200000)⟩, ⟨49, true, (113847/250000)⟩, ⟨39, true, (448633/1000000)⟩, ⟨38, true, (347339/1000000)⟩, ⟨13, true, (73361/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 62, [110, 108, 25], ⟨245, true, (174249/500000)⟩⟩, ⟨.polynomial 86, [111, 37, 25], ⟨124, true, (528783/1000000)⟩⟩, ⟨.polynomial 63, [112, 13, 25], ⟨246, true, (197539/500000)⟩⟩, ⟨.polynomial 64, [113, 55, 25], ⟨249, true, (13893/31250)⟩⟩, ⟨.polynomial 65, [40, 110, 50], ⟨128, true, (445371/1000000)⟩⟩, ⟨.polynomial 92, [54, 107, 29], ⟨134, true, (451237/1000000)⟩⟩, ⟨.polynomial 67, [108, 18, 52], ⟨138, true, (390557/1000000)⟩⟩, ⟨.polynomial 68, [39, 19, 23], ⟨368, true, (67567/200000)⟩⟩]
def state44 : List Endpoint := [⟨368, true, (67567/200000)⟩, ⟨138, true, (390557/1000000)⟩, ⟨134, true, (451237/1000000)⟩, ⟨128, true, (445371/1000000)⟩, ⟨249, true, (13893/31250)⟩, ⟨246, true, (197539/500000)⟩, ⟨124, true, (528783/1000000)⟩, ⟨245, true, (174249/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨368, true, (67567/200000)⟩, ⟨138, true, (390557/1000000)⟩, ⟨134, true, (451237/1000000)⟩, ⟨128, true, (445371/1000000)⟩, ⟨249, true, (13893/31250)⟩, ⟨246, true, (197539/500000)⟩, ⟨124, true, (528783/1000000)⟩, ⟨245, true, (174249/500000)⟩, ⟨89, true, (55411/125000)⟩, ⟨79, true, (358919/1000000)⟩, ⟨17, true, (313419/1000000)⟩, ⟨59, true, (74721/200000)⟩, ⟨49, true, (113847/250000)⟩, ⟨39, true, (448633/1000000)⟩, ⟨38, true, (347339/1000000)⟩, ⟨13, true, (73361/200000)⟩, ⟨28, true, (348097/1000000)⟩, ⟨24, true, (15339/40000)⟩, ⟨27, true, (162097/1000000)⟩, ⟨267, true, (136419/1000000)⟩, ⟨378, true, (8021/62500)⟩, ⟨268, true, (68379/200000)⟩, ⟨236, true, (66057/500000)⟩, ⟨157, true, (80659/250000)⟩, ⟨179, true, (53009/500000)⟩, ⟨478, true, (96731/1000000)⟩, ⟨479, true, (4383/20000)⟩, ⟨467, true, (165659/1000000)⟩, ⟨457, true, (81249/500000)⟩, ⟨689, true, (118039/500000)⟩, ⟨568, true, (139571/500000)⟩, ⟨469, true, (15531/62500)⟩, ⟨369, true, (213569/1000000)⟩, ⟨356, true, (391067/1000000)⟩, ⟨46, false, (166983/500000)⟩, ⟨127, true, (3663/20000)⟩, ⟨258, true, (157331/500000)⟩, ⟨18, true, (102571/250000)⟩, ⟨15, true, (14087/40000)⟩, ⟨14, true, (434883/1000000)⟩, ⟨12, true, (140063/500000)⟩, ⟨136, true, (131741/1000000)⟩, ⟨58, true, (12343/40000)⟩, ⟨46, true, (28473/250000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 27, 28, 29, 30, 31, 33, 34, 37, 38, 39, 41, 42, 44, 46, 48, 49, 51, 53, 55, 62, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 3, [94, 90, 13, 93, 57], ⟨36, true, (35601/250000)⟩⟩, ⟨.polynomial 69, [96, 80, 16, 89, 64], ⟨123, true, (44233/250000)⟩⟩, ⟨.polynomial 70, [19, 78, 41, 9, 56], ⟨45, true, (116623/500000)⟩⟩, ⟨.polynomial 88, [40, 73, 94, 74, 61], ⟨189, true, (48193/500000)⟩⟩, ⟨.polynomial 10, [83, 73, 45, 74, 49], ⟨139, true, (139997/1000000)⟩⟩, ⟨.polynomial 89, [48, 87, 97, 10, 51], ⟨26, true, (11913/125000)⟩⟩, ⟨.polynomial 12, [20, 81, 48, 86, 55], ⟨48, true, (26083/200000)⟩⟩, ⟨.polynomial 71, [87, 78, 8, 82, 56], ⟨148, true, (64043/500000)⟩⟩]
def state45 : List Endpoint := [⟨148, true, (64043/500000)⟩, ⟨48, true, (26083/200000)⟩, ⟨26, true, (11913/125000)⟩, ⟨139, true, (139997/1000000)⟩, ⟨189, true, (48193/500000)⟩, ⟨45, true, (116623/500000)⟩, ⟨123, true, (44233/250000)⟩, ⟨36, true, (35601/250000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 72, [88, 38, 8, 83, 57], ⟨468, true, (122673/1000000)⟩⟩, ⟨.polynomial 14, [16, 101, 85, 3, 15, 102, 62], ⟨46, true, (7187/62500)⟩⟩, ⟨.polynomial 87, [17, 100, 84, 4, 14, 103, 44], ⟨259, true, (247387/1000000)⟩⟩, ⟨.polynomial 73, [82, 5, 14, 104, 47, 103, 64], ⟨68, true, (28877/250000)⟩⟩, ⟨.polynomial 18, [18, 102, 94, 24, 17, 103, 76], ⟨146, true, (230727/1000000)⟩⟩, ⟨.polynomial 74, [95, 21, 34, 104, 16, 103, 77], ⟨168, true, (205853/1000000)⟩⟩, ⟨.polynomial 75, [93, 104, 55, 25, 47, 105, 75], ⟨156, true, (166649/1000000)⟩⟩, ⟨.polynomial 76, [53, 99, 86, 32, 52, 22, 69], ⟨58, true, (62661/200000)⟩⟩]
def state46 : List Endpoint := [⟨58, true, (62661/200000)⟩, ⟨156, true, (166649/1000000)⟩, ⟨168, true, (205853/1000000)⟩, ⟨146, true, (230727/1000000)⟩, ⟨68, true, (28877/250000)⟩, ⟨259, true, (247387/1000000)⟩, ⟨46, true, (7187/62500)⟩, ⟨468, true, (122673/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 19, [26, 100, 105, 22, 53, 101, 84], ⟨178, true, (170953/1000000)⟩⟩, ⟨.polynomial 20, [106, 21, 25, 102, 26, 101, 85], ⟨789, true, (6807/40000)⟩⟩, ⟨.polynomial 77, [41, 102, 1, 25, 89, 103, 72], ⟨578, true, (64939/500000)⟩⟩, ⟨.polynomial 79, [93, 37, 30, 104, 31, 102, 79], ⟨279, true, (133581/1000000)⟩⟩, ⟨.polynomial 80, [45, 35, 109, 22, 13, 97, 68], ⟨47, true, (64909/500000)⟩⟩, ⟨.polynomial 81, [61, 41, 58, 108, 37, 98, 73], ⟨37, true, (7959/62500)⟩⟩, ⟨.polynomial 90, [44, 47, 22, 107, 108, 49, 73], ⟨347, true, (6667/62500)⟩⟩, ⟨.polynomial 82, [40, 46, 62, 106, 63, 51, 77], ⟨57, true, (240643/1000000)⟩⟩]
def state47 : List Endpoint := [⟨57, true, (240643/1000000)⟩, ⟨347, true, (6667/62500)⟩, ⟨37, true, (7959/62500)⟩, ⟨47, true, (64909/500000)⟩, ⟨279, true, (133581/1000000)⟩, ⟨578, true, (64939/500000)⟩, ⟨789, true, (6807/40000)⟩, ⟨178, true, (170953/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 27, [119, 9, 112, 116, 118, 106, 91], ⟨136, true, (26361/200000)⟩⟩, ⟨.polynomial 83, [31, 114, 64, 106, 65, 50, 93], ⟨178, true, (171301/1000000)⟩⟩, ⟨.polynomial 30, [44, 5, 111], ⟨24, true, (76983/200000)⟩⟩, ⟨.polynomial 91, [21, 119, 109], ⟨12, true, (35163/125000)⟩⟩, ⟨.polynomial 33, [27, 118, 60], ⟨39, true, (448973/1000000)⟩⟩, ⟨.polynomial 35, [19, 121, 16], ⟨14, true, (438719/1000000)⟩⟩, ⟨.polynomial 36, [20, 120, 61], ⟨49, true, (57061/125000)⟩⟩, ⟨.polynomial 37, [124, 123, 16], ⟨15, true, (352649/1000000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (352649/1000000)⟩, ⟨49, true, (57061/125000)⟩, ⟨14, true, (438719/1000000)⟩, ⟨39, true, (448973/1000000)⟩, ⟨12, true, (35163/125000)⟩, ⟨24, true, (76983/200000)⟩, ⟨178, true, (171301/1000000)⟩, ⟨136, true, (26361/200000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 39, [124, 20, 18], ⟨18, true, (414361/1000000)⟩⟩, ⟨.polynomial 41, [21, 123, 62], ⟨89, true, (222293/500000)⟩⟩, ⟨.polynomial 84, [119, 14, 60], ⟨249, true, (445731/1000000)⟩⟩, ⟨.polynomial 43, [118, 116, 16], ⟨258, true, (157939/500000)⟩⟩, ⟨.polynomial 44, [71, 117, 10], ⟨128, true, (447451/1000000)⟩⟩, ⟨.polynomial 45, [118, 17, 19], ⟨289, true, (99189/250000)⟩⟩, ⟨.polynomial 48, [48, 104], ⟨127, true, (11491/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [105, 121, 131, 33, 12, 98], ⟨46, false, (333503/1000000)⟩⟩]
def state49 : List Endpoint := [⟨46, false, (333503/1000000)⟩, ⟨127, true, (11491/62500)⟩, ⟨289, true, (99189/250000)⟩, ⟨128, true, (447451/1000000)⟩, ⟨258, true, (157939/500000)⟩, ⟨249, true, (445731/1000000)⟩, ⟨89, true, (222293/500000)⟩, ⟨18, true, (414361/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨46, false, (333503/1000000)⟩, ⟨127, true, (11491/62500)⟩, ⟨289, true, (99189/250000)⟩, ⟨128, true, (447451/1000000)⟩, ⟨258, true, (157939/500000)⟩, ⟨249, true, (445731/1000000)⟩, ⟨89, true, (222293/500000)⟩, ⟨18, true, (414361/1000000)⟩, ⟨15, true, (352649/1000000)⟩, ⟨49, true, (57061/125000)⟩, ⟨14, true, (438719/1000000)⟩, ⟨39, true, (448973/1000000)⟩, ⟨12, true, (35163/125000)⟩, ⟨178, true, (171301/1000000)⟩, ⟨136, true, (26361/200000)⟩, ⟨57, true, (240643/1000000)⟩, ⟨347, true, (6667/62500)⟩, ⟨37, true, (7959/62500)⟩, ⟨47, true, (64909/500000)⟩, ⟨279, true, (133581/1000000)⟩, ⟨578, true, (64939/500000)⟩, ⟨58, true, (62661/200000)⟩, ⟨156, true, (166649/1000000)⟩, ⟨146, true, (230727/1000000)⟩, ⟨68, true, (28877/250000)⟩, ⟨259, true, (247387/1000000)⟩, ⟨46, true, (7187/62500)⟩, ⟨468, true, (122673/1000000)⟩, ⟨148, true, (64043/500000)⟩, ⟨48, true, (26083/200000)⟩, ⟨26, true, (11913/125000)⟩, ⟨139, true, (139997/1000000)⟩, ⟨189, true, (48193/500000)⟩, ⟨45, true, (116623/500000)⟩, ⟨123, true, (44233/250000)⟩, ⟨368, true, (67567/200000)⟩, ⟨246, true, (197539/500000)⟩, ⟨124, true, (528783/1000000)⟩, ⟨245, true, (174249/500000)⟩, ⟨79, true, (358919/1000000)⟩, ⟨59, true, (74721/200000)⟩, ⟨28, true, (348097/1000000)⟩, ⟨27, true, (162097/1000000)⟩, ⟨267, true, (136419/1000000)⟩, ⟨378, true, (8021/62500)⟩, ⟨179, true, (53009/500000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 45, 46, 47, 49, 51, 56, 58, 59, 60, 64, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [68, 84, 94, 30, 96, 90, 81], ⟨356, true, (391773/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [69, 85, 95, 31, 18, 90, 80], ⟨367, true, (12569/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [70, 86, 96, 32, 13, 48, 33], ⟨369, true, (107089/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [71, 87, 97, 33, 12, 8, 78], ⟨469, true, (125253/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [72, 88, 98, 34, 25, 8, 77], ⟨568, true, (5609/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [73, 89, 99, 35, 45, 30, 77], ⟨569, true, (188661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [74, 90, 100, 36, 45, 25, 51], ⟨679, true, (10481/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [75, 91, 101, 37, 13, 9, 39], ⟨689, true, (47803/200000)⟩⟩]
def state50 : List Endpoint := [⟨689, true, (47803/200000)⟩, ⟨679, true, (10481/62500)⟩, ⟨569, true, (188661/1000000)⟩, ⟨568, true, (5609/20000)⟩, ⟨469, true, (125253/500000)⟩, ⟨369, true, (107089/500000)⟩, ⟨367, true, (12569/125000)⟩, ⟨356, true, (391773/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [75, 91, 99, 50, 41, 46, 85], ⟨457, true, (32721/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [76, 92, 100, 51, 19, 46, 37], ⟨147, true, (50999/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [77, 93, 101, 52, 36, 46, 37], ⟨467, true, (167351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [78, 94, 102, 53, 20, 16, 85], ⟨479, true, (110391/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [77, 92, 27, 29, 41, 94, 89], ⟨478, true, (48527/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [78, 93, 28, 30, 106, 44, 85], ⟨179, true, (53089/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [78, 58, 105, 31, 22, 95, 87], ⟨157, true, (161437/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [75, 37, 109, 110, 112, 105, 49], ⟨236, true, (132187/1000000)⟩⟩]
def state51 : List Endpoint := [⟨236, true, (132187/1000000)⟩, ⟨157, true, (161437/500000)⟩, ⟨179, true, (53089/500000)⟩, ⟨478, true, (48527/500000)⟩, ⟨479, true, (110391/500000)⟩, ⟨467, true, (167351/1000000)⟩, ⟨147, true, (50999/200000)⟩, ⟨457, true, (32721/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [76, 38, 110, 111, 57, 20, 19], ⟨268, true, (1073/3125)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [77, 39, 111, 112, 108, 37, 30], ⟨678, true, (109721/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [77, 12, 110, 113, 114, 29], ⟨36, true, (142453/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [77, 99, 104, 108, 49, 0, 114], ⟨67, true, (99561/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [77, 11, 105, 107, 104, 43, 42], ⟨167, true, (121489/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [70, 10, 64, 108, 109, 103, 56], ⟨378, true, (128691/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [74, 12, 101, 38, 6, 58, 106], ⟨267, true, (68509/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [73, 36, 1, 102, 120, 35, 64], ⟨27, true, (81251/500000)⟩⟩]
def state52 : List Endpoint := [⟨27, true, (81251/500000)⟩, ⟨267, true, (68509/500000)⟩, ⟨378, true, (128691/1000000)⟩, ⟨167, true, (121489/1000000)⟩, ⟨67, true, (99561/1000000)⟩, ⟨36, true, (142453/1000000)⟩, ⟨678, true, (109721/1000000)⟩, ⟨268, true, (1073/3125)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 50, [0, 42, 111], ⟨24, true, (9633/25000)⟩⟩, ⟨.polynomial 51, [1, 116, 108], ⟨28, true, (174251/500000)⟩⟩, ⟨.polynomial 52, [7, 120, 40], ⟨13, true, (183629/500000)⟩⟩, ⟨.polynomial 53, [44, 118, 5], ⟨38, true, (69807/200000)⟩⟩, ⟨.polynomial 54, [9, 120, 25], ⟨39, true, (449631/1000000)⟩⟩, ⟨.polynomial 56, [55, 121, 25], ⟨49, true, (229249/500000)⟩⟩, ⟨.polynomial 57, [125, 122, 24], ⟨59, true, (374661/1000000)⟩⟩, ⟨.polynomial 58, [125, 11, 10], ⟨17, true, (6281/20000)⟩⟩]
def state53 : List Endpoint := [⟨17, true, (6281/20000)⟩, ⟨59, true, (374661/1000000)⟩, ⟨49, true, (229249/500000)⟩, ⟨39, true, (449631/1000000)⟩, ⟨38, true, (69807/200000)⟩, ⟨13, true, (183629/500000)⟩, ⟨28, true, (174251/500000)⟩, ⟨24, true, (9633/25000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨17, true, (6281/20000)⟩, ⟨59, true, (374661/1000000)⟩, ⟨49, true, (229249/500000)⟩, ⟨39, true, (449631/1000000)⟩, ⟨38, true, (69807/200000)⟩, ⟨13, true, (183629/500000)⟩, ⟨28, true, (174251/500000)⟩, ⟨24, true, (9633/25000)⟩, ⟨27, true, (81251/500000)⟩, ⟨267, true, (68509/500000)⟩, ⟨378, true, (128691/1000000)⟩, ⟨67, true, (99561/1000000)⟩, ⟨678, true, (109721/1000000)⟩, ⟨268, true, (1073/3125)⟩, ⟨236, true, (132187/1000000)⟩, ⟨157, true, (161437/500000)⟩, ⟨179, true, (53089/500000)⟩, ⟨478, true, (48527/500000)⟩, ⟨479, true, (110391/500000)⟩, ⟨467, true, (167351/1000000)⟩, ⟨147, true, (50999/200000)⟩, ⟨457, true, (32721/200000)⟩, ⟨689, true, (47803/200000)⟩, ⟨679, true, (10481/62500)⟩, ⟨568, true, (5609/20000)⟩, ⟨469, true, (125253/500000)⟩, ⟨369, true, (107089/500000)⟩, ⟨367, true, (12569/125000)⟩, ⟨356, true, (391773/1000000)⟩, ⟨46, false, (333503/1000000)⟩, ⟨127, true, (11491/62500)⟩, ⟨258, true, (157939/500000)⟩, ⟨18, true, (414361/1000000)⟩, ⟨15, true, (352649/1000000)⟩, ⟨14, true, (438719/1000000)⟩, ⟨12, true, (35163/125000)⟩, ⟨178, true, (171301/1000000)⟩, ⟨136, true, (26361/200000)⟩, ⟨347, true, (6667/62500)⟩, ⟨279, true, (133581/1000000)⟩, ⟨58, true, (62661/200000)⟩, ⟨68, true, (28877/250000)⟩, ⟨46, true, (7187/62500)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 36, 39, 40, 42, 44, 45, 46, 48, 51, 53, 56, 58, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 60, [11, 89, 23], ⟨79, true, (360257/1000000)⟩⟩, ⟨.polynomial 61, [42, 90, 23], ⟨89, true, (447523/1000000)⟩⟩, ⟨.polynomial 62, [86, 84, 23], ⟨245, true, (69921/200000)⟩⟩, ⟨.polynomial 86, [87, 33, 23], ⟨124, true, (531851/1000000)⟩⟩, ⟨.polynomial 63, [88, 13, 23], ⟨246, true, (397369/1000000)⟩⟩, ⟨.polynomial 64, [89, 44, 23], ⟨249, true, (447363/1000000)⟩⟩, ⟨.polynomial 65, [36, 86, 42], ⟨128, true, (448157/1000000)⟩⟩, ⟨.polynomial 92, [45, 83, 27], ⟨134, true, (454667/1000000)⟩⟩]
def state54 : List Endpoint := [⟨134, true, (454667/1000000)⟩, ⟨128, true, (448157/1000000)⟩, ⟨249, true, (447363/1000000)⟩, ⟨246, true, (397369/1000000)⟩, ⟨124, true, (531851/1000000)⟩, ⟨245, true, (69921/200000)⟩, ⟨89, true, (447523/1000000)⟩, ⟨79, true, (360257/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 67, [84, 18, 44], ⟨138, true, (12281/31250)⟩⟩, ⟨.polynomial 68, [36, 19, 21], ⟨368, true, (84741/250000)⟩⟩, ⟨.polynomial 3, [103, 99, 13, 102, 66], ⟨36, true, (142549/1000000)⟩⟩, ⟨.polynomial 69, [105, 89, 16, 98, 73], ⟨123, true, (177079/1000000)⟩⟩, ⟨.polynomial 70, [19, 87, 46, 9, 65], ⟨45, true, (117811/500000)⟩⟩, ⟨.polynomial 88, [45, 82, 103, 83, 70], ⟨189, true, (48489/500000)⟩⟩, ⟨.polynomial 10, [92, 82, 51, 83, 58], ⟨139, true, (14001/100000)⟩⟩, ⟨.polynomial 89, [57, 96, 106, 10, 60], ⟨26, true, (95939/1000000)⟩⟩]
def state55 : List Endpoint := [⟨26, true, (95939/1000000)⟩, ⟨139, true, (14001/100000)⟩, ⟨189, true, (48489/500000)⟩, ⟨45, true, (117811/500000)⟩, ⟨123, true, (177079/1000000)⟩, ⟨36, true, (142549/1000000)⟩, ⟨368, true, (84741/250000)⟩, ⟨138, true, (12281/31250)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 12, [20, 90, 56, 95, 64], ⟨48, true, (131693/1000000)⟩⟩, ⟨.polynomial 71, [96, 87, 8, 91, 65], ⟨148, true, (12857/100000)⟩⟩, ⟨.polynomial 72, [97, 42, 8, 92, 66], ⟨468, true, (61579/500000)⟩⟩, ⟨.polynomial 14, [16, 110, 94, 3, 15, 111, 71], ⟨46, true, (115569/1000000)⟩⟩, ⟨.polynomial 87, [17, 109, 93, 4, 14, 112, 49], ⟨259, true, (124497/500000)⟩⟩, ⟨.polynomial 73, [91, 5, 14, 113, 52, 112, 73], ⟨68, true, (58079/500000)⟩⟩, ⟨.polynomial 18, [18, 111, 103, 24, 17, 112, 85], ⟨146, true, (14509/62500)⟩⟩, ⟨.polynomial 74, [104, 21, 36, 113, 16, 112, 86], ⟨168, true, (25909/125000)⟩⟩]
def state56 : List Endpoint := [⟨168, true, (25909/125000)⟩, ⟨146, true, (14509/62500)⟩, ⟨68, true, (58079/500000)⟩, ⟨259, true, (124497/500000)⟩, ⟨46, true, (115569/1000000)⟩, ⟨468, true, (61579/500000)⟩, ⟨148, true, (12857/100000)⟩, ⟨48, true, (131693/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 75, [102, 113, 61, 25, 52, 114, 84], ⟨156, true, (166931/1000000)⟩⟩, ⟨.polynomial 76, [58, 108, 95, 32, 57, 22, 78], ⟨58, true, (6321/20000)⟩⟩, ⟨.polynomial 19, [26, 109, 114, 22, 58, 110, 93], ⟨178, true, (34403/200000)⟩⟩, ⟨.polynomial 20, [115, 21, 25, 111, 26, 110, 94], ⟨789, true, (42829/250000)⟩⟩, ⟨.polynomial 77, [43, 111, 1, 25, 98, 112, 81], ⟨578, true, (130547/1000000)⟩⟩, ⟨.polynomial 79, [102, 37, 30, 113, 31, 111, 88], ⟨279, true, (134197/1000000)⟩⟩, ⟨.polynomial 80, [47, 35, 118, 22, 13, 106, 77], ⟨47, true, (2042/15625)⟩⟩, ⟨.polynomial 81, [66, 41, 63, 117, 37, 107, 82], ⟨37, true, (128143/1000000)⟩⟩]
def state57 : List Endpoint := [⟨37, true, (128143/1000000)⟩, ⟨47, true, (2042/15625)⟩, ⟨279, true, (134197/1000000)⟩, ⟨578, true, (130547/1000000)⟩, ⟨789, true, (42829/250000)⟩, ⟨178, true, (34403/200000)⟩, ⟨58, true, (6321/20000)⟩, ⟨156, true, (166931/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 90, [46, 49, 22, 116, 117, 51, 82], ⟨347, true, (10723/100000)⟩⟩, ⟨.polynomial 82, [40, 48, 67, 115, 68, 54, 86], ⟨57, true, (121209/500000)⟩⟩, ⟨.polynomial 27, [128, 9, 121, 125, 127, 115, 100], ⟨136, true, (131843/1000000)⟩⟩, ⟨.polynomial 83, [31, 123, 69, 115, 70, 52, 102], ⟨178, true, (2696/15625)⟩⟩, ⟨.polynomial 30, [44, 5, 120], ⟨24, true, (38619/100000)⟩⟩, ⟨.polynomial 91, [21, 128, 118], ⟨12, true, (281939/1000000)⟩⟩, ⟨.polynomial 33, [27, 127, 64], ⟨39, true, (449727/1000000)⟩⟩, ⟨.polynomial 35, [19, 130, 16], ⟨14, true, (440713/1000000)⟩⟩]
def state58 : List Endpoint := [⟨14, true, (440713/1000000)⟩, ⟨39, true, (449727/1000000)⟩, ⟨12, true, (281939/1000000)⟩, ⟨24, true, (38619/100000)⟩, ⟨178, true, (2696/15625)⟩, ⟨136, true, (131843/1000000)⟩, ⟨57, true, (121209/500000)⟩, ⟨347, true, (10723/100000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨14, true, (440713/1000000)⟩, ⟨39, true, (449727/1000000)⟩, ⟨12, true, (281939/1000000)⟩, ⟨24, true, (38619/100000)⟩, ⟨178, true, (2696/15625)⟩, ⟨136, true, (131843/1000000)⟩, ⟨57, true, (121209/500000)⟩, ⟨347, true, (10723/100000)⟩, ⟨37, true, (128143/1000000)⟩, ⟨47, true, (2042/15625)⟩, ⟨279, true, (134197/1000000)⟩, ⟨578, true, (130547/1000000)⟩, ⟨789, true, (42829/250000)⟩, ⟨58, true, (6321/20000)⟩, ⟨156, true, (166931/1000000)⟩, ⟨168, true, (25909/125000)⟩, ⟨146, true, (14509/62500)⟩, ⟨68, true, (58079/500000)⟩, ⟨259, true, (124497/500000)⟩, ⟨46, true, (115569/1000000)⟩, ⟨468, true, (61579/500000)⟩, ⟨148, true, (12857/100000)⟩, ⟨48, true, (131693/1000000)⟩, ⟨26, true, (95939/1000000)⟩, ⟨139, true, (14001/100000)⟩, ⟨189, true, (48489/500000)⟩, ⟨45, true, (117811/500000)⟩, ⟨123, true, (177079/1000000)⟩, ⟨368, true, (84741/250000)⟩, ⟨246, true, (397369/1000000)⟩, ⟨124, true, (531851/1000000)⟩, ⟨245, true, (69921/200000)⟩, ⟨79, true, (360257/1000000)⟩, ⟨17, true, (6281/20000)⟩, ⟨59, true, (374661/1000000)⟩, ⟨28, true, (174251/500000)⟩, ⟨27, true, (81251/500000)⟩, ⟨267, true, (68509/500000)⟩, ⟨378, true, (128691/1000000)⟩, ⟨179, true, (53089/500000)⟩, ⟨479, true, (110391/500000)⟩, ⟨689, true, (47803/200000)⟩, ⟨469, true, (125253/500000)⟩, ⟨127, true, (11491/62500)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 35, 36, 37, 39, 40, 41, 46, 48, 49, 50, 56, 58, 62, 65, 70, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 36, [19, 90, 42], ⟨49, true, (18363/40000)⟩⟩, ⟨.polynomial 37, [94, 93, 15], ⟨15, true, (352931/1000000)⟩⟩, ⟨.polynomial 39, [94, 19, 17], ⟨18, true, (41643/100000)⟩⟩, ⟨.polynomial 41, [20, 93, 44], ⟨89, true, (448173/1000000)⟩⟩, ⟨.polynomial 84, [89, 14, 44], ⟨249, true, (447979/1000000)⟩⟩, ⟨.polynomial 43, [88, 86, 16], ⟨258, true, (316547/1000000)⟩⟩, ⟨.polynomial 44, [49, 87, 10], ⟨128, true, (2247/5000)⟩⟩, ⟨.polynomial 45, [88, 17, 19], ⟨289, true, (398513/1000000)⟩⟩]
def state59 : List Endpoint := [⟨289, true, (398513/1000000)⟩, ⟨128, true, (2247/5000)⟩, ⟨258, true, (316547/1000000)⟩, ⟨249, true, (447979/1000000)⟩, ⟨89, true, (448173/1000000)⟩, ⟨18, true, (41643/100000)⟩, ⟨15, true, (352931/1000000)⟩, ⟨49, true, (18363/40000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 48, [41, 74], ⟨127, true, (92113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [75, 91, 101, 32, 12, 68], ⟨46, false, (333223/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [76, 92, 102, 33, 104, 98, 89], ⟨356, true, (392153/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [77, 93, 103, 34, 19, 98, 88], ⟨367, true, (12591/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [78, 94, 104, 35, 13, 56, 36], ⟨369, true, (214351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [79, 95, 105, 36, 12, 8, 86], ⟨469, true, (25157/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [80, 96, 106, 37, 27, 8, 85], ⟨568, true, (281201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [81, 97, 107, 38, 49, 33, 85], ⟨569, true, (94623/500000)⟩⟩]
def state60 : List Endpoint := [⟨569, true, (94623/500000)⟩, ⟨568, true, (281201/1000000)⟩, ⟨469, true, (25157/100000)⟩, ⟨369, true, (214351/1000000)⟩, ⟨367, true, (12591/125000)⟩, ⟨356, true, (392153/1000000)⟩, ⟨46, false, (333223/1000000)⟩, ⟨127, true, (92113/500000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [82, 98, 108, 39, 48, 26, 55], ⟨679, true, (33643/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [83, 99, 109, 40, 13, 9, 42], ⟨689, true, (120261/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [83, 99, 107, 54, 44, 49, 93], ⟨457, true, (82113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [84, 100, 108, 55, 19, 49, 40], ⟨147, true, (25621/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [85, 101, 109, 56, 39, 49, 40], ⟨467, true, (168211/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [86, 102, 110, 57, 20, 16, 93], ⟨479, true, (55411/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [85, 100, 28, 30, 44, 102, 97], ⟨478, true, (97193/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [86, 101, 29, 31, 114, 47, 93], ⟨179, true, (106279/1000000)⟩⟩]
def state61 : List Endpoint := [⟨179, true, (106279/1000000)⟩, ⟨478, true, (97193/1000000)⟩, ⟨479, true, (55411/250000)⟩, ⟨467, true, (168211/1000000)⟩, ⟨147, true, (25621/100000)⟩, ⟨457, true, (82113/500000)⟩, ⟨689, true, (120261/500000)⟩, ⟨679, true, (33643/200000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [86, 62, 113, 32, 22, 103, 95], ⟨157, true, (161501/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [83, 39, 117, 118, 120, 113, 52], ⟨236, true, (8263/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [84, 40, 118, 119, 61, 20, 19], ⟨268, true, (344161/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [85, 41, 119, 120, 116, 38, 31], ⟨678, true, (54999/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [85, 12, 118, 121, 122, 29], ⟨36, true, (142563/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [85, 107, 112, 116, 52, 0, 122], ⟨67, true, (19931/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [85, 11, 113, 115, 112, 46, 44], ⟨167, true, (60859/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [78, 10, 68, 116, 117, 111, 59], ⟨378, true, (16107/125000)⟩⟩]
def state62 : List Endpoint := [⟨378, true, (16107/125000)⟩, ⟨167, true, (60859/500000)⟩, ⟨67, true, (19931/200000)⟩, ⟨36, true, (142563/1000000)⟩, ⟨678, true, (54999/500000)⟩, ⟨268, true, (344161/1000000)⟩, ⟨236, true, (8263/62500)⟩, ⟨157, true, (161501/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨378, true, (16107/125000)⟩, ⟨167, true, (60859/500000)⟩, ⟨67, true, (19931/200000)⟩, ⟨36, true, (142563/1000000)⟩, ⟨678, true, (54999/500000)⟩, ⟨268, true, (344161/1000000)⟩, ⟨236, true, (8263/62500)⟩, ⟨157, true, (161501/500000)⟩, ⟨179, true, (106279/1000000)⟩, ⟨478, true, (97193/1000000)⟩, ⟨479, true, (55411/250000)⟩, ⟨467, true, (168211/1000000)⟩, ⟨147, true, (25621/100000)⟩, ⟨457, true, (82113/500000)⟩, ⟨689, true, (120261/500000)⟩, ⟨679, true, (33643/200000)⟩, ⟨569, true, (94623/500000)⟩, ⟨568, true, (281201/1000000)⟩, ⟨469, true, (25157/100000)⟩, ⟨369, true, (214351/1000000)⟩, ⟨367, true, (12591/125000)⟩, ⟨356, true, (392153/1000000)⟩, ⟨46, false, (333223/1000000)⟩, ⟨127, true, (92113/500000)⟩, ⟨258, true, (316547/1000000)⟩, ⟨18, true, (41643/100000)⟩, ⟨15, true, (352931/1000000)⟩, ⟨14, true, (440713/1000000)⟩, ⟨12, true, (281939/1000000)⟩, ⟨178, true, (2696/15625)⟩, ⟨136, true, (131843/1000000)⟩, ⟨347, true, (10723/100000)⟩, ⟨37, true, (128143/1000000)⟩, ⟨47, true, (2042/15625)⟩, ⟨279, true, (134197/1000000)⟩, ⟨58, true, (6321/20000)⟩, ⟨68, true, (58079/500000)⟩, ⟨46, true, (115569/1000000)⟩, ⟨246, true, (397369/1000000)⟩, ⟨28, true, (174251/500000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 29, 30, 32, 34, 36, 37, 39, 40, 41, 42, 45, 49, 51, 61, 67, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [46, 12, 73, 31, 6, 38, 78], ⟨267, true, (68663/500000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [45, 30, 1, 74, 92, 29, 40], ⟨27, true, (162721/1000000)⟩⟩, ⟨.polynomial 50, [0, 35, 83], ⟨24, true, (386409/1000000)⟩⟩, ⟨.polynomial 51, [1, 88, 80], ⟨28, true, (348721/1000000)⟩⟩, ⟨.polynomial 52, [7, 92, 34], ⟨13, true, (183703/500000)⟩⟩, ⟨.polynomial 53, [37, 90, 5], ⟨38, true, (349999/1000000)⟩⟩, ⟨.polynomial 54, [9, 92, 25], ⟨39, true, (224957/500000)⟩⟩, ⟨.polynomial 56, [44, 93, 25], ⟨49, true, (460139/1000000)⟩⟩]
def state63 : List Endpoint := [⟨49, true, (460139/1000000)⟩, ⟨39, true, (224957/500000)⟩, ⟨38, true, (349999/1000000)⟩, ⟨13, true, (183703/500000)⟩, ⟨28, true, (348721/1000000)⟩, ⟨24, true, (386409/1000000)⟩, ⟨27, true, (162721/1000000)⟩, ⟨267, true, (68663/500000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 57, [97, 94, 24], ⟨59, true, (187623/500000)⟩⟩, ⟨.polynomial 58, [97, 11, 10], ⟨17, true, (314373/1000000)⟩⟩, ⟨.polynomial 60, [12, 96, 25], ⟨79, true, (36087/100000)⟩⟩, ⟨.polynomial 61, [47, 97, 25], ⟨89, true, (5621/12500)⟩⟩, ⟨.polynomial 62, [93, 91, 25], ⟨245, true, (175113/500000)⟩⟩, ⟨.polynomial 86, [94, 36, 25], ⟨124, true, (133359/250000)⟩⟩, ⟨.polynomial 63, [95, 13, 25], ⟨246, true, (398537/1000000)⟩⟩, ⟨.polynomial 64, [96, 49, 25], ⟨249, true, (448841/1000000)⟩⟩]
def state64 : List Endpoint := [⟨249, true, (448841/1000000)⟩, ⟨246, true, (398537/1000000)⟩, ⟨124, true, (133359/250000)⟩, ⟨245, true, (175113/500000)⟩, ⟨89, true, (5621/12500)⟩, ⟨79, true, (36087/100000)⟩, ⟨17, true, (314373/1000000)⟩, ⟨59, true, (187623/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 65, [39, 93, 45], ⟨128, true, (44977/100000)⟩⟩, ⟨.polynomial 92, [48, 90, 29], ⟨134, true, (11411/25000)⟩⟩, ⟨.polynomial 67, [91, 18, 47], ⟨138, true, (493/1250)⟩⟩, ⟨.polynomial 68, [39, 19, 23], ⟨368, true, (169791/500000)⟩⟩, ⟨.polynomial 3, [110, 106, 13, 109, 73], ⟨36, true, (14259/100000)⟩⟩, ⟨.polynomial 69, [112, 96, 16, 105, 80], ⟨123, true, (22141/125000)⟩⟩, ⟨.polynomial 70, [19, 94, 49, 9, 72], ⟨45, true, (47381/200000)⟩⟩, ⟨.polynomial 88, [48, 89, 110, 90, 77], ⟨189, true, (48639/500000)⟩⟩]
def state65 : List Endpoint := [⟨189, true, (48639/500000)⟩, ⟨45, true, (47381/200000)⟩, ⟨123, true, (22141/125000)⟩, ⟨36, true, (14259/100000)⟩, ⟨368, true, (169791/500000)⟩, ⟨138, true, (493/1250)⟩, ⟨134, true, (11411/25000)⟩, ⟨128, true, (44977/100000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 10, [99, 89, 54, 90, 65], ⟨139, true, (70009/500000)⟩⟩, ⟨.polynomial 89, [62, 103, 113, 10, 67], ⟨26, true, (48133/500000)⟩⟩, ⟨.polynomial 12, [20, 97, 61, 102, 71], ⟨48, true, (13243/100000)⟩⟩, ⟨.polynomial 71, [103, 94, 8, 98, 72], ⟨148, true, (2577/20000)⟩⟩, ⟨.polynomial 72, [104, 45, 8, 99, 73], ⟨468, true, (12343/100000)⟩⟩, ⟨.polynomial 14, [16, 117, 101, 3, 15, 118, 78], ⟨46, true, (115873/1000000)⟩⟩, ⟨.polynomial 87, [17, 116, 100, 4, 14, 119, 52], ⟨259, true, (6247/25000)⟩⟩, ⟨.polynomial 73, [98, 5, 14, 120, 55, 119, 80], ⟨68, true, (116517/1000000)⟩⟩]
def state66 : List Endpoint := [⟨68, true, (116517/1000000)⟩, ⟨259, true, (6247/25000)⟩, ⟨46, true, (115873/1000000)⟩, ⟨468, true, (12343/100000)⟩, ⟨148, true, (2577/20000)⟩, ⟨48, true, (13243/100000)⟩, ⟨26, true, (48133/500000)⟩, ⟨139, true, (70009/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 18, [18, 118, 110, 24, 17, 119, 92], ⟨146, true, (232879/1000000)⟩⟩, ⟨.polynomial 74, [111, 21, 38, 120, 16, 119, 93], ⟨168, true, (208037/1000000)⟩⟩, ⟨.polynomial 75, [109, 120, 64, 25, 55, 121, 91], ⟨156, true, (167087/1000000)⟩⟩, ⟨.polynomial 76, [61, 115, 102, 32, 60, 22, 85], ⟨58, true, (79381/250000)⟩⟩, ⟨.polynomial 19, [26, 116, 121, 22, 61, 117, 100], ⟨178, true, (86279/500000)⟩⟩, ⟨.polynomial 20, [122, 21, 25, 118, 26, 117, 101], ⟨789, true, (21487/125000)⟩⟩, ⟨.polynomial 77, [45, 118, 1, 25, 105, 119, 88], ⟨578, true, (130901/1000000)⟩⟩, ⟨.polynomial 79, [109, 37, 30, 120, 31, 118, 95], ⟨279, true, (134527/1000000)⟩⟩]
def state67 : List Endpoint := [⟨279, true, (134527/1000000)⟩, ⟨578, true, (130901/1000000)⟩, ⟨789, true, (21487/125000)⟩, ⟨178, true, (86279/500000)⟩, ⟨58, true, (79381/250000)⟩, ⟨156, true, (167087/1000000)⟩, ⟨168, true, (208037/1000000)⟩, ⟨146, true, (232879/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨279, true, (134527/1000000)⟩, ⟨578, true, (130901/1000000)⟩, ⟨789, true, (21487/125000)⟩, ⟨58, true, (79381/250000)⟩, ⟨156, true, (167087/1000000)⟩, ⟨168, true, (208037/1000000)⟩, ⟨146, true, (232879/1000000)⟩, ⟨68, true, (116517/1000000)⟩, ⟨259, true, (6247/25000)⟩, ⟨46, true, (115873/1000000)⟩, ⟨468, true, (12343/100000)⟩, ⟨148, true, (2577/20000)⟩, ⟨48, true, (13243/100000)⟩, ⟨26, true, (48133/500000)⟩, ⟨139, true, (70009/500000)⟩, ⟨189, true, (48639/500000)⟩, ⟨45, true, (47381/200000)⟩, ⟨123, true, (22141/125000)⟩, ⟨36, true, (14259/100000)⟩, ⟨368, true, (169791/500000)⟩, ⟨134, true, (11411/25000)⟩, ⟨246, true, (398537/1000000)⟩, ⟨124, true, (133359/250000)⟩, ⟨245, true, (175113/500000)⟩, ⟨79, true, (36087/100000)⟩, ⟨17, true, (314373/1000000)⟩, ⟨59, true, (187623/500000)⟩, ⟨13, true, (183703/500000)⟩, ⟨28, true, (348721/1000000)⟩, ⟨24, true, (386409/1000000)⟩, ⟨27, true, (162721/1000000)⟩, ⟨267, true, (68663/500000)⟩, ⟨378, true, (16107/125000)⟩, ⟨236, true, (8263/62500)⟩, ⟨157, true, (161501/500000)⟩, ⟨179, true, (106279/1000000)⟩, ⟨478, true, (97193/1000000)⟩, ⟨479, true, (55411/250000)⟩, ⟨467, true, (168211/1000000)⟩, ⟨457, true, (82113/500000)⟩, ⟨689, true, (120261/500000)⟩, ⟨469, true, (25157/100000)⟩, ⟨369, true, (214351/1000000)⟩, ⟨127, true, (92113/500000)⟩, ⟨18, true, (41643/100000)⟩, ⟨14, true, (440713/1000000)⟩, ⟨12, true, (281939/1000000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 25, 26, 27, 29, 30, 31, 35, 36, 37, 38, 39, 40, 46, 47, 48, 49, 50, 51, 53, 54, 58, 59, 63, 65, 67, 68, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 80, [36, 27, 92, 20, 12, 80, 51], ⟨47, true, (65561/500000)⟩⟩, ⟨.polynomial 81, [47, 33, 45, 91, 29, 81, 56], ⟨37, true, (128551/1000000)⟩⟩, ⟨.polynomial 90, [35, 38, 21, 90, 91, 40, 56], ⟨347, true, (107513/1000000)⟩⟩, ⟨.polynomial 82, [32, 37, 48, 89, 49, 42, 60], ⟨57, true, (243411/1000000)⟩⟩, ⟨.polynomial 27, [102, 8, 95, 99, 101, 89, 74], ⟨136, true, (16483/125000)⟩⟩, ⟨.polynomial 83, [27, 97, 50, 89, 51, 41, 76], ⟨178, true, (8659/50000)⟩⟩, ⟨.polynomial 30, [36, 5, 94], ⟨24, true, (386843/1000000)⟩⟩, ⟨.polynomial 91, [20, 102, 92], ⟨12, true, (141133/500000)⟩⟩]
def state68 : List Endpoint := [⟨12, true, (141133/500000)⟩, ⟨24, true, (386843/1000000)⟩, ⟨178, true, (8659/50000)⟩, ⟨136, true, (16483/125000)⟩, ⟨57, true, (243411/1000000)⟩, ⟨347, true, (107513/1000000)⟩, ⟨37, true, (128551/1000000)⟩, ⟨47, true, (65561/500000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 33, [26, 101, 50], ⟨39, true, (449941/1000000)⟩⟩, ⟨.polynomial 35, [18, 104, 15], ⟨14, true, (55219/125000)⟩⟩, ⟨.polynomial 36, [19, 103, 51], ⟨49, true, (460443/1000000)⟩⟩, ⟨.polynomial 37, [107, 106, 15], ⟨15, true, (353087/1000000)⟩⟩, ⟨.polynomial 39, [107, 19, 17], ⟨18, true, (208777/500000)⟩⟩, ⟨.polynomial 41, [20, 106, 53], ⟨89, true, (450039/1000000)⟩⟩, ⟨.polynomial 84, [102, 14, 51], ⟨249, true, (449171/1000000)⟩⟩, ⟨.polynomial 43, [101, 99, 16], ⟨258, true, (316901/1000000)⟩⟩]
def state69 : List Endpoint := [⟨258, true, (316901/1000000)⟩, ⟨249, true, (449171/1000000)⟩, ⟨89, true, (450039/1000000)⟩, ⟨18, true, (208777/500000)⟩, ⟨15, true, (353087/1000000)⟩, ⟨49, true, (460443/1000000)⟩, ⟨14, true, (55219/125000)⟩, ⟨39, true, (449941/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 44, [59, 100, 10], ⟨128, true, (225203/500000)⟩⟩, ⟨.polynomial 45, [101, 17, 19], ⟨289, true, (399423/1000000)⟩⟩, ⟨.polynomial 48, [43, 87], ⟨127, true, (5763/31250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [88, 104, 114, 32, 12, 81], ⟨46, false, (333079/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [89, 105, 115, 33, 117, 111, 102], ⟨356, true, (392349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [90, 106, 116, 34, 19, 111, 101], ⟨367, true, (50409/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [91, 107, 117, 35, 13, 69, 36], ⟨369, true, (214403/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [92, 108, 118, 36, 12, 8, 99], ⟨469, true, (252133/1000000)⟩⟩]
def state70 : List Endpoint := [⟨469, true, (252133/1000000)⟩, ⟨369, true, (214403/1000000)⟩, ⟨367, true, (50409/500000)⟩, ⟨356, true, (392349/1000000)⟩, ⟨46, false, (333079/1000000)⟩, ⟨127, true, (5763/31250)⟩, ⟨289, true, (399423/1000000)⟩, ⟨128, true, (225203/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [93, 109, 119, 37, 27, 8, 98], ⟨568, true, (281603/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [94, 110, 120, 38, 51, 33, 98], ⟨569, true, (18957/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,9, false⟩, [95, 111, 121, 39, 50, 26, 61], ⟨679, true, (168479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [96, 112, 122, 40, 13, 9, 42], ⟨689, true, (241301/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [96, 112, 120, 58, 44, 51, 106], ⟨457, true, (82283/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [97, 113, 121, 59, 19, 51, 40], ⟨147, true, (128429/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [98, 114, 122, 60, 39, 51, 40], ⟨467, true, (84331/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [99, 115, 123, 61, 20, 16, 106], ⟨479, true, (222101/1000000)⟩⟩]
def state71 : List Endpoint := [⟨479, true, (222101/1000000)⟩, ⟨467, true, (84331/500000)⟩, ⟨147, true, (128429/500000)⟩, ⟨457, true, (82283/500000)⟩, ⟨689, true, (241301/1000000)⟩, ⟨679, true, (168479/1000000)⟩, ⟨569, true, (18957/100000)⟩, ⟨568, true, (281603/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨479, true, (222101/1000000)⟩, ⟨467, true, (84331/500000)⟩, ⟨147, true, (128429/500000)⟩, ⟨457, true, (82283/500000)⟩, ⟨689, true, (241301/1000000)⟩, ⟨679, true, (168479/1000000)⟩, ⟨569, true, (18957/100000)⟩, ⟨568, true, (281603/1000000)⟩, ⟨469, true, (252133/1000000)⟩, ⟨369, true, (214403/1000000)⟩, ⟨367, true, (50409/500000)⟩, ⟨356, true, (392349/1000000)⟩, ⟨46, false, (333079/1000000)⟩, ⟨127, true, (5763/31250)⟩, ⟨128, true, (225203/500000)⟩, ⟨258, true, (316901/1000000)⟩, ⟨18, true, (208777/500000)⟩, ⟨15, true, (353087/1000000)⟩, ⟨14, true, (55219/125000)⟩, ⟨39, true, (449941/1000000)⟩, ⟨12, true, (141133/500000)⟩, ⟨178, true, (8659/50000)⟩, ⟨136, true, (16483/125000)⟩, ⟨57, true, (243411/1000000)⟩, ⟨347, true, (107513/1000000)⟩, ⟨37, true, (128551/1000000)⟩, ⟨47, true, (65561/500000)⟩, ⟨279, true, (134527/1000000)⟩, ⟨578, true, (130901/1000000)⟩, ⟨58, true, (79381/250000)⟩, ⟨156, true, (167087/1000000)⟩, ⟨146, true, (232879/1000000)⟩, ⟨68, true, (116517/1000000)⟩, ⟨46, true, (115873/1000000)⟩, ⟨48, true, (13243/100000)⟩, ⟨26, true, (48133/500000)⟩, ⟨123, true, (22141/125000)⟩, ⟨368, true, (169791/500000)⟩, ⟨246, true, (398537/1000000)⟩, ⟨28, true, (348721/1000000)⟩, ⟨267, true, (68663/500000)⟩, ⟨378, true, (16107/125000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 20, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 41, 44, 45, 49, 51, 53, 60, 63, 64, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [61, 76, 23, 25, 34, 78, 73], ⟨478, true, (97273/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [61, 42, 88, 26, 18, 78, 70], ⟨157, true, (80767/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [58, 32, 92, 93, 95, 88, 38], ⟨236, true, (16527/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [59, 33, 93, 94, 42, 18, 17], ⟨268, true, (172291/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [60, 34, 94, 95, 91, 32, 25], ⟨678, true, (55071/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [60, 11, 93, 96, 97, 24], ⟨36, true, (71297/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [60, 82, 87, 91, 41, 0, 97], ⟨67, true, (99701/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [60, 10, 88, 90, 87, 38, 37], ⟨167, true, (60919/500000)⟩⟩]
def state72 : List Endpoint := [⟨167, true, (60919/500000)⟩, ⟨67, true, (99701/1000000)⟩, ⟨36, true, (71297/500000)⟩, ⟨678, true, (55071/500000)⟩, ⟨268, true, (172291/500000)⟩, ⟨236, true, (16527/125000)⟩, ⟨157, true, (80767/250000)⟩, ⟨478, true, (97273/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [53, 9, 48, 91, 92, 86, 45], ⟨378, true, (64473/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [57, 11, 84, 33, 6, 47, 89], ⟨267, true, (137483/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [56, 31, 1, 85, 103, 30, 49], ⟨27, true, (40709/250000)⟩⟩, ⟨.polynomial 50, [0, 37, 94], ⟨24, true, (193479/500000)⟩⟩, ⟨.polynomial 51, [1, 99, 91], ⟨28, true, (87209/250000)⟩⟩, ⟨.polynomial 52, [7, 103, 35], ⟨13, true, (183729/500000)⟩⟩, ⟨.polynomial 53, [39, 101, 5], ⟨38, true, (350497/1000000)⟩⟩, ⟨.polynomial 54, [9, 103, 24], ⟨39, true, (449997/1000000)⟩⟩]
def state73 : List Endpoint := [⟨39, true, (449997/1000000)⟩, ⟨38, true, (350497/1000000)⟩, ⟨13, true, (183729/500000)⟩, ⟨28, true, (87209/250000)⟩, ⟨24, true, (193479/500000)⟩, ⟨27, true, (40709/250000)⟩, ⟨267, true, (137483/1000000)⟩, ⟨378, true, (64473/500000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 56, [49, 104, 24], ⟨49, true, (230503/500000)⟩⟩, ⟨.polynomial 57, [108, 105, 23], ⟨59, true, (37557/100000)⟩⟩, ⟨.polynomial 58, [108, 11, 10], ⟨17, true, (314539/1000000)⟩⟩, ⟨.polynomial 60, [12, 107, 24], ⟨79, true, (18059/50000)⟩⟩, ⟨.polynomial 61, [52, 108, 24], ⟨89, true, (225409/500000)⟩⟩, ⟨.polynomial 62, [104, 102, 24], ⟨245, true, (175283/500000)⟩⟩, ⟨.polynomial 86, [105, 35, 24], ⟨124, true, (267137/500000)⟩⟩, ⟨.polynomial 63, [106, 13, 24], ⟨246, true, (79829/200000)⟩⟩]
def state74 : List Endpoint := [⟨246, true, (79829/200000)⟩, ⟨124, true, (267137/500000)⟩, ⟨245, true, (175283/500000)⟩, ⟨89, true, (225409/500000)⟩, ⟨79, true, (18059/50000)⟩, ⟨17, true, (314539/1000000)⟩, ⟨59, true, (37557/100000)⟩, ⟨49, true, (230503/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 64, [107, 51, 24], ⟨249, true, (112407/250000)⟩⟩, ⟨.polynomial 65, [38, 104, 46], ⟨128, true, (112649/250000)⟩⟩, ⟨.polynomial 92, [50, 101, 28], ⟨134, true, (457371/1000000)⟩⟩, ⟨.polynomial 67, [102, 18, 48], ⟨138, true, (197563/500000)⟩⟩, ⟨.polynomial 68, [38, 19, 23], ⟨368, true, (169953/500000)⟩⟩, ⟨.polynomial 3, [121, 117, 13, 120, 84], ⟨36, true, (71301/500000)⟩⟩, ⟨.polynomial 69, [123, 107, 16, 116, 91], ⟨123, true, (35429/200000)⟩⟩, ⟨.polynomial 70, [19, 105, 49, 9, 83], ⟨45, true, (11879/50000)⟩⟩]
def state75 : List Endpoint := [⟨45, true, (11879/50000)⟩, ⟨123, true, (35429/200000)⟩, ⟨36, true, (71301/500000)⟩, ⟨368, true, (169953/500000)⟩, ⟨138, true, (197563/500000)⟩, ⟨134, true, (457371/1000000)⟩, ⟨128, true, (112649/250000)⟩, ⟨249, true, (112407/250000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 88, [48, 100, 121, 101, 88], ⟨189, true, (97441/1000000)⟩⟩, ⟨.polynomial 10, [110, 100, 55, 101, 76], ⟨139, true, (70011/500000)⟩⟩, ⟨.polynomial 89, [67, 114, 124, 10, 78], ⟨26, true, (96437/1000000)⟩⟩, ⟨.polynomial 12, [20, 108, 64, 113, 82], ⟨48, true, (66411/500000)⟩⟩, ⟨.polynomial 71, [114, 105, 8, 109, 83], ⟨148, true, (25799/200000)⟩⟩, ⟨.polynomial 72, [115, 44, 8, 110, 84], ⟨468, true, (61787/500000)⟩⟩, ⟨.polynomial 14, [16, 128, 112, 3, 15, 129, 89], ⟨46, true, (58017/500000)⟩⟩, ⟨.polynomial 87, [17, 127, 111, 4, 14, 130, 51], ⟨259, true, (250351/1000000)⟩⟩]
def state76 : List Endpoint := [⟨259, true, (250351/1000000)⟩, ⟨46, true, (58017/500000)⟩, ⟨468, true, (61787/500000)⟩, ⟨148, true, (25799/200000)⟩, ⟨48, true, (66411/500000)⟩, ⟨26, true, (96437/1000000)⟩, ⟨139, true, (70011/500000)⟩, ⟨189, true, (97441/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨259, true, (250351/1000000)⟩, ⟨46, true, (58017/500000)⟩, ⟨468, true, (61787/500000)⟩, ⟨148, true, (25799/200000)⟩, ⟨48, true, (66411/500000)⟩, ⟨26, true, (96437/1000000)⟩, ⟨139, true, (70011/500000)⟩, ⟨189, true, (97441/1000000)⟩, ⟨45, true, (11879/50000)⟩, ⟨123, true, (35429/200000)⟩, ⟨36, true, (71301/500000)⟩, ⟨368, true, (169953/500000)⟩, ⟨134, true, (457371/1000000)⟩, ⟨128, true, (112649/250000)⟩, ⟨249, true, (112407/250000)⟩, ⟨246, true, (79829/200000)⟩, ⟨124, true, (267137/500000)⟩, ⟨245, true, (175283/500000)⟩, ⟨89, true, (225409/500000)⟩, ⟨79, true, (18059/50000)⟩, ⟨17, true, (314539/1000000)⟩, ⟨59, true, (37557/100000)⟩, ⟨49, true, (230503/500000)⟩, ⟨13, true, (183729/500000)⟩, ⟨28, true, (87209/250000)⟩, ⟨24, true, (193479/500000)⟩, ⟨27, true, (40709/250000)⟩, ⟨267, true, (137483/1000000)⟩, ⟨378, true, (64473/500000)⟩, ⟨268, true, (172291/500000)⟩, ⟨236, true, (16527/125000)⟩, ⟨157, true, (80767/250000)⟩, ⟨478, true, (97273/1000000)⟩, ⟨479, true, (222101/1000000)⟩, ⟨467, true, (84331/500000)⟩, ⟨457, true, (82283/500000)⟩, ⟨689, true, (241301/1000000)⟩, ⟨469, true, (252133/1000000)⟩, ⟨369, true, (214403/1000000)⟩, ⟨356, true, (392349/1000000)⟩, ⟨127, true, (5763/31250)⟩, ⟨258, true, (316901/1000000)⟩, ⟨18, true, (208777/500000)⟩, ⟨15, true, (353087/1000000)⟩, ⟨14, true, (55219/125000)⟩, ⟨12, true, (141133/500000)⟩, ⟨178, true, (8659/50000)⟩, ⟨136, true, (16483/125000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 36, 37, 38, 39, 40, 41, 43, 44, 48, 49, 51, 53, 55, 56, 57, 58, 60, 61, 62, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 73, [75, 5, 13, 97, 41, 96, 57], ⟨68, true, (3647/31250)⟩⟩, ⟨.polynomial 18, [17, 95, 87, 23, 16, 96, 69], ⟨146, true, (116633/500000)⟩⟩, ⟨.polynomial 74, [88, 20, 31, 97, 15, 96, 70], ⟨168, true, (52109/250000)⟩⟩, ⟨.polynomial 75, [86, 97, 50, 24, 42, 98, 68], ⟨156, true, (41793/250000)⟩⟩, ⟨.polynomial 76, [47, 92, 79, 29, 46, 21, 62], ⟨58, true, (63663/200000)⟩⟩, ⟨.polynomial 20, [98, 19, 23, 94, 24, 93, 77], ⟨789, true, (172201/1000000)⟩⟩, ⟨.polynomial 77, [37, 94, 52, 23, 81, 95, 64], ⟨578, true, (65613/500000)⟩⟩, ⟨.polynomial 79, [85, 33, 28, 96, 29, 94, 71], ⟨279, true, (134703/1000000)⟩⟩]
def state77 : List Endpoint := [⟨279, true, (134703/1000000)⟩, ⟨578, true, (65613/500000)⟩, ⟨789, true, (172201/1000000)⟩, ⟨58, true, (63663/200000)⟩, ⟨156, true, (41793/250000)⟩, ⟨168, true, (52109/250000)⟩, ⟨146, true, (116633/500000)⟩, ⟨68, true, (3647/31250)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 80, [40, 31, 101, 20, 12, 89, 60], ⟨47, true, (2627/20000)⟩⟩, ⟨.polynomial 81, [54, 37, 51, 100, 33, 90, 65], ⟨37, true, (12877/100000)⟩⟩, ⟨.polynomial 90, [40, 42, 21, 99, 100, 44, 65], ⟨347, true, (53831/500000)⟩⟩, ⟨.polynomial 82, [36, 42, 55, 98, 56, 46, 69], ⟨57, true, (243927/1000000)⟩⟩, ⟨.polynomial 27, [111, 8, 104, 108, 110, 98, 83], ⟨136, true, (32969/250000)⟩⟩, ⟨.polynomial 83, [29, 106, 57, 98, 58, 45, 85], ⟨178, true, (43379/250000)⟩⟩, ⟨.polynomial 30, [40, 5, 103], ⟨24, true, (193593/500000)⟩⟩, ⟨.polynomial 91, [20, 111, 101], ⟨12, true, (282437/1000000)⟩⟩]
def state78 : List Endpoint := [⟨12, true, (282437/1000000)⟩, ⟨24, true, (193593/500000)⟩, ⟨178, true, (43379/250000)⟩, ⟨136, true, (32969/250000)⟩, ⟨57, true, (243927/1000000)⟩, ⟨347, true, (53831/500000)⟩, ⟨37, true, (12877/100000)⟩, ⟨47, true, (2627/20000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 33, [26, 110, 54], ⟨39, true, (90001/200000)⟩⟩, ⟨.polynomial 35, [18, 113, 15], ⟨14, true, (4423/10000)⟩⟩, ⟨.polynomial 36, [19, 112, 55], ⟨49, true, (461167/1000000)⟩⟩, ⟨.polynomial 37, [116, 115, 15], ⟨15, true, (88293/250000)⟩⟩, ⟨.polynomial 39, [116, 19, 17], ⟨18, true, (20907/50000)⟩⟩, ⟨.polynomial 41, [20, 115, 57], ⟨89, true, (90201/200000)⟩⟩, ⟨.polynomial 84, [111, 14, 55], ⟨249, true, (112451/250000)⟩⟩, ⟨.polynomial 43, [110, 108, 16], ⟨258, true, (158613/500000)⟩⟩]
def state79 : List Endpoint := [⟨258, true, (158613/500000)⟩, ⟨249, true, (112451/250000)⟩, ⟨89, true, (90201/200000)⟩, ⟨18, true, (20907/50000)⟩, ⟨15, true, (88293/250000)⟩, ⟨49, true, (461167/1000000)⟩, ⟨14, true, (4423/10000)⟩, ⟨39, true, (90001/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 44, [64, 109, 10], ⟨128, true, (112733/250000)⟩⟩, ⟨.polynomial 45, [110, 17, 19], ⟨289, true, (12497/31250)⟩⟩, ⟨.polynomial 48, [46, 96], ⟨127, true, (184513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,4, true⟩, [97, 113, 123, 32, 12, 90], ⟨46, false, (83251/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [98, 114, 124, 33, 126, 120, 111], ⟨356, true, (392451/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [99, 115, 125, 34, 19, 120, 110], ⟨367, true, (50433/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [100, 116, 126, 35, 13, 78, 36], ⟨369, true, (214419/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [101, 117, 127, 36, 12, 8, 108], ⟨469, true, (252431/1000000)⟩⟩]
def state80 : List Endpoint := [⟨469, true, (252431/1000000)⟩, ⟨369, true, (214419/1000000)⟩, ⟨367, true, (50433/500000)⟩, ⟨356, true, (392451/1000000)⟩, ⟨46, false, (83251/250000)⟩, ⟨127, true, (184513/1000000)⟩, ⟨289, true, (12497/31250)⟩, ⟨128, true, (112733/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨469, true, (252431/1000000)⟩, ⟨369, true, (214419/1000000)⟩, ⟨367, true, (50433/500000)⟩, ⟨356, true, (392451/1000000)⟩, ⟨46, false, (83251/250000)⟩, ⟨127, true, (184513/1000000)⟩, ⟨289, true, (12497/31250)⟩, ⟨128, true, (112733/250000)⟩, ⟨258, true, (158613/500000)⟩, ⟨249, true, (112451/250000)⟩, ⟨89, true, (90201/200000)⟩, ⟨18, true, (20907/50000)⟩, ⟨15, true, (88293/250000)⟩, ⟨49, true, (461167/1000000)⟩, ⟨14, true, (4423/10000)⟩, ⟨39, true, (90001/200000)⟩, ⟨12, true, (282437/1000000)⟩, ⟨178, true, (43379/250000)⟩, ⟨136, true, (32969/250000)⟩, ⟨57, true, (243927/1000000)⟩, ⟨347, true, (53831/500000)⟩, ⟨37, true, (12877/100000)⟩, ⟨47, true, (2627/20000)⟩, ⟨279, true, (134703/1000000)⟩, ⟨578, true, (65613/500000)⟩, ⟨58, true, (63663/200000)⟩, ⟨156, true, (41793/250000)⟩, ⟨146, true, (116633/500000)⟩, ⟨68, true, (3647/31250)⟩, ⟨259, true, (250351/1000000)⟩, ⟨46, true, (58017/500000)⟩, ⟨468, true, (61787/500000)⟩, ⟨148, true, (25799/200000)⟩, ⟨48, true, (66411/500000)⟩, ⟨26, true, (96437/1000000)⟩, ⟨189, true, (97441/1000000)⟩, ⟨45, true, (11879/50000)⟩, ⟨123, true, (35429/200000)⟩, ⟨368, true, (169953/500000)⟩, ⟨246, true, (79829/200000)⟩, ⟨124, true, (267137/500000)⟩, ⟨245, true, (175283/500000)⟩, ⟨59, true, (37557/100000)⟩, ⟨28, true, (87209/250000)⟩, ⟨27, true, (40709/250000)⟩, ⟨267, true, (137483/1000000)⟩, ⟨378, true, (64473/500000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨489, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 43, 47, 48, 49, 53, 56, 58, 59, 60, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [69, 85, 95, 34, 25, 8, 74], ⟨568, true, (35231/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [70, 86, 96, 35, 43, 30, 74], ⟨569, true, (11859/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 8,9, false⟩, [71, 87, 97, 36, 12, 8, 37], ⟨689, true, (24171/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [71, 87, 95, 47, 39, 44, 81], ⟨457, true, (164747/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [72, 88, 96, 48, 18, 44, 36], ⟨147, true, (257199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [73, 89, 97, 49, 35, 44, 36], ⟨467, true, (168899/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,9, false⟩, [74, 90, 98, 50, 19, 15, 81], ⟨479, true, (222343/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [73, 88, 26, 28, 40, 90, 85], ⟨478, true, (19463/200000)⟩⟩]
def state81 : List Endpoint := [⟨478, true, (19463/200000)⟩, ⟨479, true, (222343/1000000)⟩, ⟨467, true, (168899/1000000)⟩, ⟨147, true, (257199/1000000)⟩, ⟨457, true, (164747/1000000)⟩, ⟨689, true, (24171/100000)⟩, ⟨569, true, (11859/62500)⟩, ⟨568, true, (35231/125000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [73, 54, 100, 29, 20, 90, 82], ⟨157, true, (323103/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [70, 35, 104, 105, 107, 100, 46], ⟨236, true, (66109/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [71, 36, 105, 106, 53, 18, 17], ⟨268, true, (68977/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [72, 37, 106, 107, 103, 35, 28], ⟨678, true, (55119/500000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [72, 10, 105, 108, 109, 27], ⟨36, true, (142603/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [72, 94, 99, 103, 47, 0, 109], ⟨67, true, (24931/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [72, 10, 100, 102, 99, 41, 40], ⟨167, true, (60951/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [65, 9, 60, 103, 104, 98, 53], ⟨378, true, (128993/1000000)⟩⟩]
def state82 : List Endpoint := [⟨378, true, (128993/1000000)⟩, ⟨167, true, (60951/500000)⟩, ⟨67, true, (24931/250000)⟩, ⟨36, true, (142603/1000000)⟩, ⟨678, true, (55119/500000)⟩, ⟨268, true, (68977/200000)⟩, ⟨236, true, (66109/500000)⟩, ⟨157, true, (323103/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [69, 11, 96, 36, 6, 55, 101], ⟨267, true, (34391/250000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [68, 34, 1, 97, 115, 33, 60], ⟨27, true, (10181/62500)⟩⟩, ⟨.polynomial 50, [0, 40, 106], ⟨24, true, (193623/500000)⟩⟩, ⟨.polynomial 51, [1, 111, 103], ⟨28, true, (10903/31250)⟩⟩, ⟨.polynomial 52, [7, 115, 38], ⟨13, true, (367479/1000000)⟩⟩, ⟨.polynomial 53, [42, 113, 5], ⟨38, true, (350763/1000000)⟩⟩, ⟨.polynomial 54, [9, 115, 23], ⟨39, true, (225011/500000)⟩⟩, ⟨.polynomial 56, [53, 116, 23], ⟨49, true, (92293/200000)⟩⟩]
def state83 : List Endpoint := [⟨49, true, (92293/200000)⟩, ⟨39, true, (225011/500000)⟩, ⟨38, true, (350763/1000000)⟩, ⟨13, true, (367479/1000000)⟩, ⟨28, true, (10903/31250)⟩, ⟨24, true, (193623/500000)⟩, ⟨27, true, (10181/62500)⟩, ⟨267, true, (34391/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 57, [120, 117, 22], ⟨59, true, (5871/15625)⟩⟩, ⟨.polynomial 58, [120, 11, 10], ⟨17, true, (157313/500000)⟩⟩, ⟨.polynomial 61, [54, 119, 23], ⟨89, true, (225707/500000)⟩⟩, ⟨.polynomial 62, [115, 113, 23], ⟨245, true, (350747/1000000)⟩⟩, ⟨.polynomial 86, [116, 33, 23], ⟨124, true, (66839/125000)⟩⟩, ⟨.polynomial 63, [117, 12, 23], ⟨246, true, (399463/1000000)⟩⟩, ⟨.polynomial 64, [118, 53, 23], ⟨249, true, (225023/500000)⟩⟩, ⟨.polynomial 65, [36, 115, 48], ⟨128, true, (451029/1000000)⟩⟩]
def state84 : List Endpoint := [⟨128, true, (451029/1000000)⟩, ⟨249, true, (225023/500000)⟩, ⟨246, true, (399463/1000000)⟩, ⟨124, true, (66839/125000)⟩, ⟨245, true, (350747/1000000)⟩, ⟨89, true, (225707/500000)⟩, ⟨17, true, (157313/500000)⟩, ⟨59, true, (5871/15625)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨128, true, (451029/1000000)⟩, ⟨249, true, (225023/500000)⟩, ⟨246, true, (399463/1000000)⟩, ⟨124, true, (66839/125000)⟩, ⟨245, true, (350747/1000000)⟩, ⟨89, true, (225707/500000)⟩, ⟨17, true, (157313/500000)⟩, ⟨59, true, (5871/15625)⟩, ⟨49, true, (92293/200000)⟩, ⟨39, true, (225011/500000)⟩, ⟨38, true, (350763/1000000)⟩, ⟨13, true, (367479/1000000)⟩, ⟨28, true, (10903/31250)⟩, ⟨24, true, (193623/500000)⟩, ⟨27, true, (10181/62500)⟩, ⟨267, true, (34391/250000)⟩, ⟨378, true, (128993/1000000)⟩, ⟨678, true, (55119/500000)⟩, ⟨268, true, (68977/200000)⟩, ⟨236, true, (66109/500000)⟩, ⟨157, true, (323103/1000000)⟩, ⟨478, true, (19463/200000)⟩, ⟨479, true, (222343/1000000)⟩, ⟨467, true, (168899/1000000)⟩, ⟨147, true, (257199/1000000)⟩, ⟨457, true, (164747/1000000)⟩, ⟨568, true, (35231/125000)⟩, ⟨469, true, (252431/1000000)⟩, ⟨369, true, (214419/1000000)⟩, ⟨367, true, (50433/500000)⟩, ⟨356, true, (392451/1000000)⟩, ⟨46, false, (83251/250000)⟩, ⟨258, true, (158613/500000)⟩, ⟨18, true, (20907/50000)⟩, ⟨15, true, (88293/250000)⟩, ⟨14, true, (4423/10000)⟩, ⟨12, true, (282437/1000000)⟩, ⟨178, true, (43379/250000)⟩, ⟨136, true, (32969/250000)⟩, ⟨347, true, (53831/500000)⟩, ⟨58, true, (63663/200000)⟩, ⟨46, true, (58017/500000)⟩, ⟨239, true, (84171/500000)⟩, ⟨156, false, (441099/1000000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨29, false, (111187449853/200000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 40, 43, 44, 46, 48, 49, 50, 52, 57, 62, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 92, [39, 74, 24], ⟨134, true, (457861/1000000)⟩⟩, ⟨.polynomial 67, [75, 17, 38], ⟨138, true, (395509/1000000)⟩⟩, ⟨.polynomial 68, [31, 18, 19], ⟨368, true, (340097/1000000)⟩⟩, ⟨.polynomial 3, [94, 90, 12, 93, 58], ⟨36, true, (28521/200000)⟩⟩, ⟨.polynomial 69, [96, 80, 15, 89, 65], ⟨123, true, (177151/1000000)⟩⟩, ⟨.polynomial 70, [18, 78, 40, 9, 57], ⟨45, true, (237937/1000000)⟩⟩, ⟨.polynomial 10, [82, 73, 44, 74, 49], ⟨139, true, (5601/40000)⟩⟩, ⟨.polynomial 89, [48, 86, 96, 9, 51], ⟨26, true, (96527/1000000)⟩⟩]
def state85 : List Endpoint := [⟨26, true, (96527/1000000)⟩, ⟨139, true, (5601/40000)⟩, ⟨45, true, (237937/1000000)⟩, ⟨123, true, (177151/1000000)⟩, ⟨36, true, (28521/200000)⟩, ⟨368, true, (340097/1000000)⟩, ⟨138, true, (395509/1000000)⟩, ⟨134, true, (457861/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 12, [18, 80, 48, 85, 55], ⟨48, true, (133033/1000000)⟩⟩, ⟨.polynomial 71, [86, 78, 7, 81, 56], ⟨148, true, (129071/1000000)⟩⟩, ⟨.polynomial 72, [87, 36, 7, 82, 57], ⟨468, true, (123661/1000000)⟩⟩, ⟨.polynomial 14, [15, 100, 84, 3, 14, 101, 62], ⟨46, true, (116119/1000000)⟩⟩, ⟨.polynomial 87, [16, 99, 83, 4, 13, 102, 43], ⟨259, true, (250599/1000000)⟩⟩, ⟨.polynomial 73, [82, 5, 13, 103, 45, 102, 64], ⟨68, true, (116817/1000000)⟩⟩, ⟨.polynomial 18, [17, 101, 93, 22, 16, 102, 76], ⟨146, true, (233469/1000000)⟩⟩, ⟨.polynomial 74, [94, 20, 33, 103, 15, 102, 77], ⟨168, true, (208659/1000000)⟩⟩]
def state86 : List Endpoint := [⟨168, true, (208659/1000000)⟩, ⟨146, true, (233469/1000000)⟩, ⟨68, true, (116817/1000000)⟩, ⟨259, true, (250599/1000000)⟩, ⟨46, true, (116119/1000000)⟩, ⟨468, true, (123661/1000000)⟩, ⟨148, true, (129071/1000000)⟩, ⟨48, true, (133033/1000000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 75, [92, 103, 54, 23, 46, 104, 75], ⟨156, true, (83609/500000)⟩⟩, ⟨.polynomial 76, [51, 98, 86, 30, 50, 21, 69], ⟨58, true, (31873/100000)⟩⟩, ⟨.polynomial 77, [38, 99, 55, 22, 87, 100, 70], ⟨578, true, (131401/1000000)⟩⟩, ⟨.polynomial 79, [90, 33, 26, 101, 27, 99, 77], ⟨279, true, (33699/250000)⟩⟩, ⟨.polynomial 80, [41, 31, 106, 19, 11, 94, 66], ⟨47, true, (13147/100000)⟩⟩, ⟨.polynomial 81, [57, 37, 54, 105, 33, 95, 71], ⟨37, true, (32221/250000)⟩⟩, ⟨.polynomial 90, [41, 43, 19, 104, 105, 45, 71], ⟨347, true, (3367/31250)⟩⟩, ⟨.polynomial 82, [36, 43, 58, 103, 59, 48, 75], ⟨57, true, (122099/500000)⟩⟩]
def state87 : List Endpoint := [⟨57, true, (122099/500000)⟩, ⟨347, true, (3367/31250)⟩, ⟨37, true, (32221/250000)⟩, ⟨47, true, (13147/100000)⟩, ⟨279, true, (33699/250000)⟩, ⟨578, true, (131401/1000000)⟩, ⟨58, true, (31873/100000)⟩, ⟨156, true, (83609/500000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨57, true, (122099/500000)⟩, ⟨347, true, (3367/31250)⟩, ⟨37, true, (32221/250000)⟩, ⟨47, true, (13147/100000)⟩, ⟨279, true, (33699/250000)⟩, ⟨578, true, (131401/1000000)⟩, ⟨58, true, (31873/100000)⟩, ⟨156, true, (83609/500000)⟩, ⟨168, true, (208659/1000000)⟩, ⟨146, true, (233469/1000000)⟩, ⟨68, true, (116817/1000000)⟩, ⟨259, true, (250599/1000000)⟩, ⟨46, true, (116119/1000000)⟩, ⟨468, true, (123661/1000000)⟩, ⟨148, true, (129071/1000000)⟩, ⟨48, true, (133033/1000000)⟩, ⟨26, true, (96527/1000000)⟩, ⟨139, true, (5601/40000)⟩, ⟨45, true, (237937/1000000)⟩, ⟨123, true, (177151/1000000)⟩, ⟨36, true, (28521/200000)⟩, ⟨368, true, (340097/1000000)⟩, ⟨246, true, (399463/1000000)⟩, ⟨124, true, (66839/125000)⟩, ⟨245, true, (350747/1000000)⟩, ⟨17, true, (157313/500000)⟩, ⟨59, true, (5871/15625)⟩, ⟨28, true, (10903/31250)⟩, ⟨27, true, (10181/62500)⟩, ⟨267, true, (34391/250000)⟩, ⟨378, true, (128993/1000000)⟩, ⟨478, true, (19463/200000)⟩, ⟨479, true, (222343/1000000)⟩, ⟨469, true, (252431/1000000)⟩, ⟨369, true, (214419/1000000)⟩, ⟨14, true, (4423/10000)⟩, ⟨12, true, (282437/1000000)⟩, ⟨239, true, (84171/500000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨35, false, (34327/40000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨12, false, (21144583867/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28, 30, 31, 36, 38, 39, 40, 45, 46, 51, 52, 59, 60, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.polynomial 27, [82, 7, 75, 79, 81, 69, 56], ⟨136, true, (65941/500000)⟩⟩, ⟨.polynomial 83, [24, 77, 36, 69, 37, 32, 58], ⟨178, true, (43423/250000)⟩⟩, ⟨.polynomial 91, [18, 81, 71], ⟨12, true, (282527/1000000)⟩⟩, ⟨.polynomial 33, [23, 80, 37], ⟨39, true, (56253/125000)⟩⟩, ⟨.polynomial 35, [16, 83, 13], ⟨14, true, (110647/250000)⟩⟩, ⟨.polynomial 36, [17, 82, 38], ⟨49, true, (9231/20000)⟩⟩, ⟨.polynomial 37, [86, 85, 13], ⟨15, true, (176609/500000)⟩⟩, ⟨.polynomial 39, [86, 17, 15], ⟨18, true, (104619/250000)⟩⟩]
def state88 : List Endpoint := [⟨18, true, (104619/250000)⟩, ⟨15, true, (176609/500000)⟩, ⟨49, true, (9231/20000)⟩, ⟨14, true, (110647/250000)⟩, ⟨39, true, (56253/125000)⟩, ⟨12, true, (282527/1000000)⟩, ⟨178, true, (43423/250000)⟩, ⟨136, true, (65941/500000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 84, [80, 12, 40], ⟨249, true, (450139/1000000)⟩⟩, ⟨.polynomial 43, [79, 77, 14], ⟨258, true, (317401/1000000)⟩⟩, ⟨.polynomial 48, [35, 65], ⟨127, true, (46141/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [66, 80, 90, 27, 92, 86, 77], ⟨356, true, (78501/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [67, 81, 91, 28, 14, 86, 76], ⟨367, true, (100891/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,9, false⟩, [68, 82, 92, 29, 9, 50, 30], ⟨369, true, (8577/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,9, false⟩, [69, 83, 93, 30, 8, 5, 75], ⟨469, true, (252589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [70, 84, 94, 31, 21, 5, 75], ⟨568, true, (140989/500000)⟩⟩]
def state89 : List Endpoint := [⟨568, true, (140989/500000)⟩, ⟨469, true, (252589/1000000)⟩, ⟨369, true, (8577/40000)⟩, ⟨367, true, (100891/1000000)⟩, ⟨356, true, (78501/200000)⟩, ⟨127, true, (46141/250000)⟩, ⟨258, true, (317401/1000000)⟩, ⟨249, true, (450139/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [71, 85, 95, 32, 42, 27, 75], ⟨569, true, (189837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [71, 85, 93, 45, 35, 41, 79], ⟨457, true, (164843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [72, 86, 94, 46, 13, 41, 32], ⟨147, true, (257377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [73, 87, 95, 47, 31, 41, 32], ⟨467, true, (169027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [73, 85, 20, 22, 35, 87, 82], ⟨478, true, (48669/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [73, 51, 97, 23, 14, 87, 81], ⟨157, true, (323123/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,3, false⟩, [71, 29, 101, 102, 104, 97, 41], ⟨236, true, (132219/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [72, 30, 102, 103, 99, 28, 21], ⟨678, true, (110289/1000000)⟩⟩]
def state90 : List Endpoint := [⟨678, true, (110289/1000000)⟩, ⟨236, true, (132219/1000000)⟩, ⟨157, true, (323123/1000000)⟩, ⟨478, true, (48669/500000)⟩, ⟨467, true, (169027/1000000)⟩, ⟨147, true, (257377/1000000)⟩, ⟨457, true, (164843/1000000)⟩, ⟨569, true, (189837/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨678, true, (110289/1000000)⟩, ⟨236, true, (132219/1000000)⟩, ⟨157, true, (323123/1000000)⟩, ⟨478, true, (48669/500000)⟩, ⟨467, true, (169027/1000000)⟩, ⟨147, true, (257377/1000000)⟩, ⟨457, true, (164843/1000000)⟩, ⟨569, true, (189837/1000000)⟩, ⟨568, true, (140989/500000)⟩, ⟨469, true, (252589/1000000)⟩, ⟨369, true, (8577/40000)⟩, ⟨367, true, (100891/1000000)⟩, ⟨356, true, (78501/200000)⟩, ⟨127, true, (46141/250000)⟩, ⟨18, true, (104619/250000)⟩, ⟨14, true, (110647/250000)⟩, ⟨39, true, (56253/125000)⟩, ⟨12, true, (282527/1000000)⟩, ⟨178, true, (43423/250000)⟩, ⟨136, true, (65941/500000)⟩, ⟨347, true, (3367/31250)⟩, ⟨37, true, (32221/250000)⟩, ⟨47, true, (13147/100000)⟩, ⟨58, true, (31873/100000)⟩, ⟨156, true, (83609/500000)⟩, ⟨146, true, (233469/1000000)⟩, ⟨46, true, (116119/1000000)⟩, ⟨26, true, (96527/1000000)⟩, ⟨368, true, (340097/1000000)⟩, ⟨246, true, (399463/1000000)⟩, ⟨28, true, (10903/31250)⟩, ⟨267, true, (34391/250000)⟩, ⟨146, false, (496661/1000000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨134, false, (8652190891/10000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (733589/1000000)⟩, ⟨59, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨149, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 19, 20, 21, 22, 23, 25, 26, 27, 30, 31, 33, 36, 40, 45, 46, 51, 53, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.barycentric ⟨(0,5,9), 6, 0,3, false⟩, [42, 7, 68, 71, 72, 16], ⟨36, true, (71303/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [42, 57, 62, 66, 28, 0, 72], ⟨67, true, (19947/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [42, 8, 63, 65, 62, 27, 26], ⟨167, true, (7621/62500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [36, 7, 34, 66, 67, 61, 31], ⟨378, true, (129021/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [40, 9, 59, 24, 5, 33, 64], ⟨267, true, (137607/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,1), 7, 0,2, false⟩, [39, 23, 1, 60, 78, 22, 35], ⟨27, true, (162929/1000000)⟩⟩, ⟨.polynomial 50, [0, 28, 69], ⟨24, true, (387399/1000000)⟩⟩, ⟨.polynomial 51, [1, 74, 66], ⟨28, true, (348929/1000000)⟩⟩]
def state91 : List Endpoint := [⟨28, true, (348929/1000000)⟩, ⟨24, true, (387399/1000000)⟩, ⟨27, true, (162929/1000000)⟩, ⟨267, true, (137607/1000000)⟩, ⟨378, true, (129021/1000000)⟩, ⟨167, true, (7621/62500)⟩, ⟨67, true, (19947/200000)⟩, ⟨36, true, (71303/500000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 53, [29, 75, 4], ⟨38, true, (70181/200000)⟩⟩, ⟨.polynomial 54, [8, 77, 19], ⟨39, true, (450031/1000000)⟩⟩, ⟨.polynomial 56, [36, 78, 19], ⟨49, true, (115427/250000)⟩⟩, ⟨.polynomial 57, [82, 79, 18], ⟨59, true, (375837/1000000)⟩⟩, ⟨.polynomial 58, [82, 10, 9], ⟨17, true, (314671/1000000)⟩⟩, ⟨.polynomial 62, [76, 74, 19], ⟨245, true, (350843/1000000)⟩⟩, ⟨.polynomial 86, [77, 27, 19], ⟨124, true, (534941/1000000)⟩⟩, ⟨.polynomial 63, [78, 10, 19], ⟨246, true, (199817/500000)⟩⟩]
def state92 : List Endpoint := [⟨246, true, (199817/500000)⟩, ⟨124, true, (534941/1000000)⟩, ⟨245, true, (350843/1000000)⟩, ⟨17, true, (314671/1000000)⟩, ⟨59, true, (375837/1000000)⟩, ⟨49, true, (115427/250000)⟩, ⟨39, true, (450031/1000000)⟩, ⟨38, true, (70181/200000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 68, [27, 12, 16], ⟨368, true, (340201/1000000)⟩⟩, ⟨.polynomial 3, [89, 85, 7, 88, 59], ⟨36, true, (142607/1000000)⟩⟩, ⟨.polynomial 9, [3, 67, 78, 70, 50], ⟨129, true, (58791/500000)⟩⟩, ⟨.polynomial 89, [45, 79, 89, 3, 51], ⟨26, true, (48287/500000)⟩⟩, ⟨.polynomial 12, [11, 73, 43, 78, 55], ⟨48, true, (133143/1000000)⟩⟩, ⟨.polynomial 72, [79, 29, 4, 74, 56], ⟨468, true, (30927/250000)⟩⟩, ⟨.polynomial 93, [82, 11, 71, 15, 3, 48, 66], ⟨269, true, (124077/1000000)⟩⟩, ⟨.polynomial 14, [9, 93, 77, 3, 8, 94, 61], ⟨46, true, (116163/1000000)⟩⟩]
def state93 : List Endpoint := [⟨46, true, (116163/1000000)⟩, ⟨269, true, (124077/1000000)⟩, ⟨468, true, (30927/250000)⟩, ⟨48, true, (133143/1000000)⟩, ⟨26, true, (48287/500000)⟩, ⟨129, true, (58791/500000)⟩, ⟨36, true, (142607/1000000)⟩, ⟨368, true, (340201/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨46, true, (116163/1000000)⟩, ⟨269, true, (124077/1000000)⟩, ⟨468, true, (30927/250000)⟩, ⟨48, true, (133143/1000000)⟩, ⟨26, true, (48287/500000)⟩, ⟨36, true, (142607/1000000)⟩, ⟨368, true, (340201/1000000)⟩, ⟨246, true, (199817/500000)⟩, ⟨124, true, (534941/1000000)⟩, ⟨245, true, (350843/1000000)⟩, ⟨17, true, (314671/1000000)⟩, ⟨59, true, (375837/1000000)⟩, ⟨28, true, (348929/1000000)⟩, ⟨27, true, (162929/1000000)⟩, ⟨267, true, (137607/1000000)⟩, ⟨378, true, (129021/1000000)⟩, ⟨236, true, (132219/1000000)⟩, ⟨157, true, (323123/1000000)⟩, ⟨478, true, (48669/500000)⟩, ⟨356, true, (78501/200000)⟩, ⟨18, true, (104619/250000)⟩, ⟨14, true, (110647/250000)⟩, ⟨12, true, (282527/1000000)⟩, ⟨178, true, (43423/250000)⟩, ⟨136, true, (65941/500000)⟩, ⟨246, false, (637951/1000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨235, false, (733589/1000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨39, false, (10132735709/12500000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨278, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 16, 18, 19, 20, 25, 26, 27, 36, 38, 39, 41, 42, 43, 57, 61, 63, 65, 67, 69, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.polynomial 75, [39, 50, 24, 11, 19, 51, 30], ⟨156, true, (83621/500000)⟩⟩, ⟨.polynomial 77, [18, 45, 24, 10, 36, 46, 28], ⟨578, true, (131493/1000000)⟩⟩, ⟨.polynomial 81, [24, 17, 22, 49, 14, 39, 28], ⟨37, true, (32237/250000)⟩⟩, ⟨.polynomial 27, [58, 2, 51, 55, 57, 45, 35], ⟨136, true, (26377/200000)⟩⟩, ⟨.polynomial 83, [12, 53, 25, 45, 26, 22, 37], ⟨178, true, (34757/200000)⟩⟩, ⟨.polynomial 91, [9, 57, 47], ⟨12, true, (141287/500000)⟩⟩, ⟨.polynomial 94, [10, 56, 7], ⟨29, true, (313651/1000000)⟩⟩, ⟨.polynomial 34, [4, 56, 22], ⟨38, true, (350969/1000000)⟩⟩]
def state94 : List Endpoint := [⟨38, true, (350969/1000000)⟩, ⟨29, true, (313651/1000000)⟩, ⟨12, true, (141287/500000)⟩, ⟨178, true, (34757/200000)⟩, ⟨136, true, (26377/200000)⟩, ⟨37, true, (32237/250000)⟩, ⟨578, true, (131493/1000000)⟩, ⟨156, true, (83621/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.polynomial 43, [51, 49, 6], ⟨258, true, (317493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,6, false⟩, [40, 50, 58, 22, 9, 16, 11], ⟨467, true, (33819/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [39, 9, 62, 63, 59, 8, 5], ⟨678, true, (27579/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,6, true⟩, [39, 49, 54, 58, 15, 16, 64], ⟨67, true, (99741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [37, 2, 26, 57, 58, 52, 18], ⟨378, true, (32259/250000)⟩⟩]
def state95 : List Endpoint := [⟨378, true, (32259/250000)⟩, ⟨67, true, (99741/1000000)⟩, ⟨678, true, (27579/250000)⟩, ⟨467, true, (33819/200000)⟩, ⟨258, true, (317493/1000000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-313651/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-141287/500000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-350969/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-133143/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-375837/1000000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-317493/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-26377/200000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-32259/250000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-314671/1000000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-27579/250000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[0, 4]), (-1,[6]), (1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6]), ((-116163/1000000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
def factor31 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (0,5,9,1) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
def factor33 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-348929/1000000),[])]
def factor34 : Polynomial := [((649157/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor35 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-132219/1000000),[])]
def factor36 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-99741/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨29, true, (313651/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((313651/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (141287/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((141287/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (350969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((350969/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (133143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((133143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (375837/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((375837/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (317493/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((317493/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (26377/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((26377/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (32259/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((32259/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (314671/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((314671/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (27579/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((27579/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (116163/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) true hs (by decide) (by decide +kernel)
    change (((116163/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨28, true, (348929/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((348929/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (350843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((350843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (132219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((132219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (99741/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((99741/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((232601/1000000),(338733/1000000)), ((222711/500000),(531809/1000000)), ((362211/500000),(400319/500000)), ((138959/200000),(82381/100000)), ((63883/100000),(190223/250000)), ((747833/1000000),(26519/31250)), ((37743/250000),(223387/1000000)), ((188747/500000),(61479/125000)), ((510823/1000000),(718811/1000000)), ((65453/250000),(89893/250000)), ((478421/500000),1), ((357323/1000000),(243169/500000)), ((36649/250000),(41757/125000)), ((918641/1000000),1)]

def box0 : Box := [((25353/200000),(23403/62500)), ((378547/1000000),(283261/500000)), ((106453/200000),(34327/40000)), ((463479/1000000),(34327/40000)), ((277491/500000),(34327/40000)), ((39097/62500),(174647/200000)), ((124541/1000000),(396693/1000000)), ((180767/500000),(319127/500000)), ((2989/8000),(34327/40000)), ((25353/200000),(503609/1000000)), ((11736/15625),1), ((10323/31250),(31657/55000)), ((62293/500000),(427779/1000000)), ((92907/125000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(87459/500000)⟩, ⟨1,0,false,(23403/62500)⟩, ⟨1,1,true,(378547/1000000)⟩, ⟨1,5,true,(39097/62500)⟩, ⟨2,11,true,(10323/31250)⟩, ⟨3,3,true,(463479/1000000)⟩, ⟨4,4,true,(277491/500000)⟩, ⟨4,12,false,(427779/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((25353/200000),(23403/62500)), ((378547/1000000),(283261/500000)), ((657547/1000000),(82381/100000)), ((300953/500000),(34327/40000)), ((277491/500000),(106411/125000)), ((39097/62500),(174647/200000)), ((124541/1000000),(396693/1000000)), ((180767/500000),(319127/500000)), ((2989/8000),(34327/40000)), ((25353/200000),(503609/1000000)), ((112217/125000),1), ((10323/31250),(31657/55000)), ((62293/500000),(427779/1000000)), ((92907/125000),1)]
def cutGroup1 : List Cut := [⟨5,2,true,(270061/500000)⟩, ⟨6,2,true,(657547/1000000)⟩, ⟨7,3,true,(95997/200000)⟩, ⟨8,10,true,(377161/500000)⟩, ⟨9,2,false,(82381/100000)⟩, ⟨9,3,true,(300953/500000)⟩, ⟨9,10,true,(112217/125000)⟩, ⟨10,4,false,(106411/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((25353/200000),(23403/62500)), ((378547/1000000),(283261/500000)), ((657547/1000000),(82381/100000)), ((300953/500000),(34327/40000)), ((277491/500000),(106411/125000)), ((39097/62500),(34881/40000)), ((31197/250000),(165513/500000)), ((180767/500000),(579843/1000000)), ((422229/1000000),(789009/1000000)), ((41773/200000),(503609/1000000)), ((112217/125000),1), ((10323/31250),(31657/55000)), ((62293/500000),(427779/1000000)), ((394799/500000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(34881/40000)⟩, ⟨11,13,true,(394799/500000)⟩, ⟨12,6,true,(31197/250000)⟩, ⟨13,6,false,(165513/500000)⟩, ⟨13,7,false,(579843/1000000)⟩, ⟨14,9,true,(41773/200000)⟩, ⟨15,8,false,(789009/1000000)⟩, ⟨16,8,true,(422229/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((25353/200000),(23403/62500)), ((26499/62500),(283261/500000)), ((657547/1000000),(82381/100000)), ((300953/500000),(34327/40000)), ((277491/500000),(106411/125000)), ((175529/250000),(34881/40000)), ((140349/1000000),(165513/500000)), ((22751/62500),(579843/1000000)), ((254199/500000),(146877/200000)), ((41773/200000),(447629/1000000)), ((112217/125000),1), ((10323/31250),(31657/55000)), ((62293/500000),(427779/1000000)), ((394799/500000),1)]
def cutGroup3 : List Cut := [⟨17,9,false,(9047/20000)⟩, ⟨18,7,true,(22751/62500)⟩, ⟨19,6,true,(140349/1000000)⟩, ⟨20,9,false,(447629/1000000)⟩, ⟨21,8,false,(146877/200000)⟩, ⟨22,8,true,(254199/500000)⟩, ⟨23,1,true,(26499/62500)⟩, ⟨23,5,true,(175529/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((232601/1000000),(338733/1000000)), ((26499/62500),(274629/500000)), ((87317/125000),(82381/100000)), ((63883/100000),(34327/40000)), ((277491/500000),(82381/100000)), ((175529/250000),(34881/40000)), ((140349/1000000),(223387/1000000)), ((22751/62500),(61479/125000)), ((254199/500000),(146877/200000)), ((41773/200000),(447629/1000000)), ((112217/125000),1), ((10323/31250),(31657/55000)), ((62293/500000),(427779/1000000)), ((394799/500000),1)]
def cutGroup4 : List Cut := [⟨23,6,false,(223387/1000000)⟩, ⟨23,7,false,(61479/125000)⟩, ⟨24,0,false,(338733/1000000)⟩, ⟨25,4,false,(82381/100000)⟩, ⟨26,0,true,(232601/1000000)⟩, ⟨26,1,false,(274629/500000)⟩, ⟨26,2,true,(87317/125000)⟩, ⟨27,3,true,(63883/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((232601/1000000),(338733/1000000)), ((26499/62500),(13711/25000)), ((87317/125000),(82381/100000)), ((129163/200000),(82381/100000)), ((63883/100000),(82381/100000)), ((175529/250000),(216749/250000)), ((140349/1000000),(223387/1000000)), ((22751/62500),(61479/125000)), ((254199/500000),(146877/200000)), ((41773/200000),(447629/1000000)), ((112217/125000),1), ((10323/31250),(549681/1000000)), ((36649/250000),(427779/1000000)), ((801297/1000000),1)]
def cutGroup5 : List Cut := [⟨27,11,false,(549681/1000000)⟩, ⟨28,5,false,(216749/250000)⟩, ⟨29,12,true,(36649/250000)⟩, ⟨30,3,false,(82381/100000)⟩, ⟨30,4,true,(63883/100000)⟩, ⟨31,1,false,(13711/25000)⟩, ⟨31,3,true,(129163/200000)⟩, ⟨32,13,true,(801297/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((232601/1000000),(338733/1000000)), ((222711/500000),(54481/100000)), ((362211/500000),(82381/100000)), ((129163/200000),(82381/100000)), ((63883/100000),(190223/250000)), ((747833/1000000),(216749/250000)), ((140349/1000000),(223387/1000000)), ((22751/62500),(61479/125000)), ((254199/500000),(146877/200000)), ((41773/200000),(447629/1000000)), ((112217/125000),1), ((357323/1000000),(549681/1000000)), ((36649/250000),(41757/125000)), ((25793/31250),1)]
def cutGroup6 : List Cut := [⟨33,11,true,(357323/1000000)⟩, ⟨1,1,true,(222711/500000)⟩, ⟨1,5,true,(747833/1000000)⟩, ⟨4,12,false,(41757/125000)⟩, ⟨4,13,true,(25793/31250)⟩, ⟨6,1,false,(54481/100000)⟩, ⟨6,2,true,(362211/500000)⟩, ⟨34,4,false,(190223/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((232601/1000000),(338733/1000000)), ((222711/500000),(531809/1000000)), ((362211/500000),(400319/500000)), ((138959/200000),(82381/100000)), ((63883/100000),(190223/250000)), ((747833/1000000),(26519/31250)), ((140349/1000000),(223387/1000000)), ((372221/1000000),(61479/125000)), ((254199/500000),(146877/200000)), ((41773/200000),(447629/1000000)), ((478421/500000),1), ((357323/1000000),(243169/500000)), ((36649/250000),(41757/125000)), ((918641/1000000),1)]
def cutGroup7 : List Cut := [⟨9,2,false,(400319/500000)⟩, ⟨9,3,true,(138959/200000)⟩, ⟨9,10,true,(478421/500000)⟩, ⟨9,11,false,(243169/500000)⟩, ⟨11,5,false,(26519/31250)⟩, ⟨11,13,true,(918641/1000000)⟩, ⟨35,1,false,(531809/1000000)⟩, ⟨35,7,true,(372221/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨12,6,true,(37743/250000)⟩, ⟨14,9,true,(65453/250000)⟩, ⟨15,8,false,(718811/1000000)⟩, ⟨16,8,true,(510823/1000000)⟩, ⟨36,7,true,(188747/500000)⟩, ⟨17,9,false,(89893/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state95, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor18.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor18 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBFQ hBHP hCFQ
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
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
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  exact coordinate_false p hbox hs hstate95


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hAFP hAEQ hAPS hAQR hBEQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBFQ hBHP hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpppmpp
