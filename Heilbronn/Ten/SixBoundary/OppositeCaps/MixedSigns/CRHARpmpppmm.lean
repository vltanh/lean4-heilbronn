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

/-! The scalar contradiction of the HA/CR route Rpmpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpppmm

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

def facts : List SFact := [Bracket.fact (6,9,3) false, Bracket.fact (7,9,2) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (6,4,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,9,8) false, Bracket.fact (5,7,8) true, Bracket.fact (2,6,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,5,6) true, Bracket.fact (0,4,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,7,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,5,7) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) true :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,9) true :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,7) true :: Bracket.fact (2,5,7) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) true hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,9) true hAPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hBEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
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
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .central true, .hull 2, .hull 5, false, true⟩, ⟨3, .central true, .hull 3, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .central false, .hull 4, .hull 5, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩]) ht10 (by rfl)
  let tb20 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,2) true) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht18 (by rfl)
  exact ht20

def seeds : List Endpoint := [⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨345, false, (93547/200000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨258, false, (396283959847/500000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (128119118083/200000000000)⟩, ⟨18, false, (74647/100000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (8920896873/20000000000)⟩, ⟨278, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (358488972497/1000000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (279/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (595599242693/2200000000000)⟩, ⟨56, true, (93/1000)⟩, ⟨45, true, (3993502677/20000000000)⟩, ⟨38, true, (279/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (106453/200000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (35253085687/200000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,6,8) false (586533481519/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 6 8 false
              [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7])] ((586533481519/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (93547/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((93547/200000))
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
    cap_seed hs (2,5,8) false (396283959847/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((396283959847/500000000000))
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
    cap_seed hs (2,3,1) true (128119118083/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((128119118083/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (74647/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((74647/100000))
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
    cap_seed hs (0,3,8) true (245436603431/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((245436603431/440000000000))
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
    cap_seed hs (0,2,4) true (170340047689/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((170340047689/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (558016952637/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-558016952637/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (1347809109/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1347809109/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (358488972497/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-358488972497/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (595599242693/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-595599242693/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (3993502677/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-3993502677/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (106453/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-106453/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (35253085687/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmppp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-35253085687/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,1,8) 7
def clause : Clause := [[(1,[128]), (-1,[127]), (-1,[178]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,4,1,7,8⟩
def clause : Clause := [[(1,[124, 278]), (-1,[247, 128]), (-1,[248, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,3,5,6⟩
def clause : Clause := [[(1,[123, 156]), (-1,[125, 136]), (-1,[126, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,3,6,8⟩
def clause : Clause := [[(1,[123, 168]), (-1,[126, 138]), (-1,[128, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨7,0,2,1,8⟩
def clause : Clause := [[(1,[27, 178]), (-1,[17, 278]), (-1,[78, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,2,1,7⟩
def clause : Clause := [[(1,[28, 178]), (-1,[18, 278]), (-1,[78, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,2,4,5,1⟩
def clause : Clause := [[(-1,[248, 158]), (1,[258, 148]), (-1,[128, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 5 2 3 1 6
def clause : Clause := [[(-1,[123, 56]), (-1,[136, 25]), (-1,[126, 35]), (1,[236, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 2 4 5 1
def clause : Clause := [[(-1,[245, 16]), (-1,[145, 26]), (1,[125, 46]), (-1,[124, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 5 1 8
def clause : Clause := [[(1,[125, 68]), (-1,[158, 26]), (-1,[128, 56]), (-1,[258, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 7 2 4 1 8
def clause : Clause := [[(-1,[124, 78]), (-1,[148, 27]), (1,[128, 47]), (-1,[248, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [[(-1,[245, 78]), (1,[457, 28]), (-1,[257, 48]), (-1,[247, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 1 6 7
def clause : Clause := [[(-1,[126, 78]), (-1,[167, 28]), (1,[267, 18]), (-1,[127, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 4 5 1 6 8
def clause : Clause := [[(-1,[156, 248]), (-1,[168, 245]), (1,[568, 124]), (-1,[158, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 8 0 3 1 7
def clause : Clause := [[(-1,[13, 278]), (-1,[137, 28]), (-1,[17, 238]), (1,[37, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 5 6 0 2 1 8
def clause : Clause := [[(-1,[12, 568]), (-1,[128, 56]), (1,[18, 256]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 7 8 2 4 5 1
def clause : Clause := [[(-1,[245, 178]), (-1,[145, 278]), (-1,[125, 478]), (1,[124, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,2,7,8)
def clause : Clause := [[(-1,[27]), (-1,[78]), (1,[28]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,1,6)
def clause : Clause := [[(1,[15]), (-1,[16]), (-1,[56]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,4,1)]), (-1,[(4,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,8,1)]), (-1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (3,6,8) 7
def clause : Clause := [[(1,[368]), (-1,[367]), (-1,[678]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨2,4,5,1,8⟩
def clause : Clause := [[(-1,[245, 128]), (1,[124, 258]), (-1,[248, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨4,0,2,5,1⟩
def clause : Clause := [[(-1,[24, 145]), (1,[45, 124]), (-1,[14, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,2,6,7,8⟩
def clause : Clause := [[(-1,[126, 178]), (1,[127, 168]), (-1,[128, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨6,2,3,1,8⟩
def clause : Clause := [[(1,[236, 168]), (-1,[126, 368]), (-1,[268, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨8,3,4,5,1⟩
def clause : Clause := [[(-1,[348, 158]), (1,[358, 148]), (-1,[138, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 4 0 3 1 7
def clause : Clause := [[(-1,[13, 247]), (-1,[137, 24]), (-1,[17, 234]), (1,[37, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 4 5 1 7 8
def clause : Clause := [[(-1,[157, 248]), (-1,[178, 245]), (1,[578, 124]), (-1,[158, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 5 6 0 2 4 1
def clause : Clause := [[(-1,[24, 156]), (-1,[124, 56]), (1,[14, 256]), (-1,[12, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,2,5,6,7⟩
def clause : Clause := [[(-1,[125, 167]), (-1,[126, 157]), (1,[127, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨6,2,1,7,8⟩
def clause : Clause := [[(-1,[126, 678]), (1,[267, 168]), (-1,[268, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (-1,[126, 467]), (1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(1,[37, 178]), (-1,[17, 378]), (-1,[78, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(-1,[14, 478]), (-1,[47, 148]), (1,[48, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 1 0 4 7 8
def clause : Clause := [[(1,[47, 128]), (-1,[478, 12]), (-1,[78, 124]), (-1,[48, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(1,[246]), (-1,[267]), (-1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (2,4,6) 7
def clause : Clause := [[(1,[246]), (-1,[247]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (-1,[12, 246]), (1,[26, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(1,[47, 178]), (-1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,2,4,1,8⟩
def clause : Clause := [[(-1,[247, 178]), (-1,[127, 478]), (1,[278, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 7 0 2 1 6
def clause : Clause := [[(-1,[12, 467]), (-1,[126, 47]), (-1,[16, 247]), (1,[26, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 1 6 0 2 4 7
def clause : Clause := [[(-1,[24, 167]), (-1,[247, 16]), (-1,[47, 126]), (1,[27, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hS := p.triangle_spread (i := 1) (j := 4) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 4) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 4)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 4) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 4) := Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 4) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hS := p.triangle_spread (i := 1) (j := 3) (k := 7) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 8) (c := 1) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 1)| ≤ sarea (W 2) (W 8) (W 1) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 8) := Bracket.read_sound (b := (6,7,8)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 1) := Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 1) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [5, 32, 30], ⟨178, false, (58019/125000)⟩⟩, ⟨.polynomial 1, [39, 32, 38, 33, 9], ⟨278, true, (12981/125000)⟩⟩, ⟨.polynomial 2, [31, 22, 30, 23, 5], ⟨148, true, (23097/200000)⟩⟩, ⟨.polynomial 3, [43, 29, 36, 32, 13], ⟨146, true, (41377/250000)⟩⟩, ⟨.polynomial 4, [40, 30, 37, 31, 14], ⟨156, true, (129317/1000000)⟩⟩, ⟨.polynomial 5, [38, 29, 36, 31, 15], ⟨168, true, (141257/1000000)⟩⟩, ⟨.polynomial 6, [52, 4, 50, 38, 5], ⟨27, true, (29581/250000)⟩⟩, ⟨.polynomial 7, [52, 5, 51, 38, 22], ⟨178, true, (179401/1000000)⟩⟩]
def state0 : List Endpoint := [⟨178, true, (179401/1000000)⟩, ⟨27, true, (29581/250000)⟩, ⟨168, true, (141257/1000000)⟩, ⟨156, true, (129317/1000000)⟩, ⟨146, true, (41377/250000)⟩, ⟨148, true, (23097/200000)⟩, ⟨278, true, (12981/125000)⟩, ⟨178, false, (58019/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 28, 56, 36, 10], ⟨48, true, (54651/500000)⟩⟩, ⟨.polynomial 9, [51, 6, 40, 37, 10], ⟨248, true, (6819/62500)⟩⟩, ⟨.polynomial 10, [0, 28, 41, 30, 16], ⟨148, true, (2327/20000)⟩⟩, ⟨.polynomial 11, [54, 60, 37, 68, 44, 64, 23], ⟨236, true, (28673/200000)⟩⟩, ⟨.polynomial 12, [53, 59, 33, 67, 52, 61, 19], ⟨46, true, (62727/500000)⟩⟩, ⟨.polynomial 13, [31, 68, 44, 62, 47, 60, 20], ⟨68, true, (27783/200000)⟩⟩, ⟨.polynomial 14, [54, 58, 3, 7, 4, 60, 19], ⟨47, true, (65029/500000)⟩⟩, ⟨.polynomial 15, [56, 59, 50, 6, 53, 63, 30], ⟨457, true, (58789/500000)⟩⟩]
def state1 : List Endpoint := [⟨457, true, (58789/500000)⟩, ⟨47, true, (65029/500000)⟩, ⟨68, true, (27783/200000)⟩, ⟨46, true, (62727/500000)⟩, ⟨236, true, (28673/200000)⟩, ⟨148, true, (2327/20000)⟩, ⟨248, true, (6819/62500)⟩, ⟨48, true, (54651/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [49, 60, 33, 70, 48, 2, 27], ⟨267, true, (49133/500000)⟩⟩, ⟨.polynomial 17, [12, 7, 11, 58, 35, 56, 25], ⟨568, true, (28527/200000)⟩⟩, ⟨.polynomial 18, [70, 16, 43, 72, 64, 60, 23], ⟨37, true, (48357/500000)⟩⟩, ⟨.polynomial 19, [75, 1, 50, 68, 73, 14, 30], ⟨256, true, (76283/500000)⟩⟩, ⟨.polynomial 20, [61, 12, 41, 18, 56, 39, 28], ⟨578, true, (55883/500000)⟩⟩, ⟨.polynomial 21, [14, 65, 19], ⟨28, true, (78793/250000)⟩⟩, ⟨.polynomial 22, [3, 66, 44], ⟨38, true, (141357/500000)⟩⟩, ⟨.polynomial 23, [10, 70, 19], ⟨14, true, (191981/500000)⟩⟩]
def state2 : List Endpoint := [⟨14, true, (191981/500000)⟩, ⟨38, true, (141357/500000)⟩, ⟨28, true, (78793/250000)⟩, ⟨578, true, (55883/500000)⟩, ⟨256, true, (76283/500000)⟩, ⟨37, true, (48357/500000)⟩, ⟨568, true, (28527/200000)⟩, ⟨267, true, (49133/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [73, 71, 19], ⟨15, true, (315317/1000000)⟩⟩, ⟨.polynomial 25, [72, 11, 19], ⟨18, true, (93293/250000)⟩⟩, ⟨.polynomial 26, [14, 59, 52], ⟨123, true, (65873/200000)⟩⟩, ⟨.polynomial 27, [65, 62, 11], ⟨245, true, (151789/500000)⟩⟩, ⟨.polynomial 28, [8, 61, 23], ⟨125, true, (374883/1000000)⟩⟩, ⟨.polynomial 29, [64, 27, 8], ⟨258, true, (154307/500000)⟩⟩, ⟨.polynomial 30, [63, 13, 47], ⟨127, true, (142133/500000)⟩⟩, ⟨.polynomial 31, [56, 53, 23], ⟨138, true, (365401/1000000)⟩⟩]
def state3 : List Endpoint := [⟨138, true, (365401/1000000)⟩, ⟨127, true, (142133/500000)⟩, ⟨258, true, (154307/500000)⟩, ⟨125, true, (374883/1000000)⟩, ⟨245, true, (151789/500000)⟩, ⟨123, true, (65873/200000)⟩, ⟨18, true, (93293/250000)⟩, ⟨15, true, (315317/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [7], ⟨13, true, (315317/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [49, 71, 18, 26, 10, 75, 61], ⟨378, true, (59447/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 2,1, false⟩, [49, 32, 78, 27, 90, 39], ⟨127, false, (62733/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [50, 33, 79, 28, 85, 7, 55], ⟨457, true, (151821/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [51, 34, 80, 29, 12, 76, 25], ⟨147, true, (68181/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [52, 35, 81, 30, 11, 68], ⟨178, true, (99081/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [52, 4, 82, 19, 13, 65, 56], ⟨157, true, (313241/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [51, 34, 86, 88, 32, 74, 8], ⟨267, true, (125879/1000000)⟩⟩]
def state4 : List Endpoint := [⟨267, true, (125879/1000000)⟩, ⟨157, true, (313241/1000000)⟩, ⟨178, true, (99081/500000)⟩, ⟨147, true, (68181/250000)⟩, ⟨457, true, (151821/1000000)⟩, ⟨127, false, (62733/125000)⟩, ⟨378, true, (59447/500000)⟩, ⟨13, true, (315317/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨267, true, (125879/1000000)⟩, ⟨157, true, (313241/1000000)⟩, ⟨178, true, (99081/500000)⟩, ⟨147, true, (68181/250000)⟩, ⟨457, true, (151821/1000000)⟩, ⟨127, false, (62733/125000)⟩, ⟨13, true, (315317/1000000)⟩, ⟨138, true, (365401/1000000)⟩, ⟨127, true, (142133/500000)⟩, ⟨258, true, (154307/500000)⟩, ⟨125, true, (374883/1000000)⟩, ⟨245, true, (151789/500000)⟩, ⟨123, true, (65873/200000)⟩, ⟨28, true, (78793/250000)⟩, ⟨578, true, (55883/500000)⟩, ⟨256, true, (76283/500000)⟩, ⟨47, true, (65029/500000)⟩, ⟨68, true, (27783/200000)⟩, ⟨46, true, (62727/500000)⟩, ⟨236, true, (28673/200000)⟩, ⟨248, true, (6819/62500)⟩, ⟨156, true, (129317/1000000)⟩, ⟨368, false, (586533481519/1100000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨258, false, (396283959847/500000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (128119118083/200000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨128, true, (347/500)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 25, 26, 27, 28, 30, 35, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 71, 73, 75, 78, 80, 82, 84, 87, 89, 95, 96, 98] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [32, 21, 54, 55, 13, 9, 47], ⟨268, true, (182943/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [33, 22, 55, 56, 17, 5, 4], ⟨467, true, (153929/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [34, 23, 56, 57, 55, 16, 4], ⟨678, true, (110991/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,1, false⟩, [34, 47, 51, 22, 13, 48], ⟨156, true, (131697/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [33, 7, 12, 54, 24, 51], ⟨278, true, (109663/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [34, 8, 13, 55, 57, 51, 12], ⟨378, true, (122073/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [33, 20, 1, 55, 62, 61, 23], ⟨67, true, (98387/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [12, 44, 7, 55, 18, 48, 11], ⟨456, true, (84609/500000)⟩⟩]
def state5 : List Endpoint := [⟨456, true, (84609/500000)⟩, ⟨67, true, (98387/1000000)⟩, ⟨378, true, (122073/1000000)⟩, ⟨278, true, (109663/1000000)⟩, ⟨156, true, (131697/1000000)⟩, ⟨678, true, (110991/1000000)⟩, ⟨467, true, (153929/1000000)⟩, ⟨268, true, (182943/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [13, 45, 8, 56, 59, 11], ⟨146, true, (89571/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [14, 46, 9, 57, 56, 11], ⟨168, true, (6613/40000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [36, 0, 9, 58, 22, 62], ⟨236, true, (38617/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [37, 1, 10, 59, 37], ⟨168, false, (188633/500000)⟩⟩, ⟨.barycentric ⟨(3,8,6), 7, 0,2, false⟩, [34, 9, 6, 54, 70, 68, 25], ⟨27, true, (527/4000)⟩⟩, ⟨.polynomial 33, [11, 50], ⟨124, true, (753779/1000000)⟩⟩, ⟨.polynomial 34, [51, 11], ⟨128, true, (710841/1000000)⟩⟩, ⟨.polynomial 35, [2, 31, 65], ⟨24, true, (44351/125000)⟩⟩]
def state6 : List Endpoint := [⟨24, true, (44351/125000)⟩, ⟨128, true, (710841/1000000)⟩, ⟨124, true, (753779/1000000)⟩, ⟨27, true, (527/4000)⟩, ⟨168, false, (188633/500000)⟩, ⟨236, true, (38617/250000)⟩, ⟨168, true, (6613/40000)⟩, ⟨146, true, (89571/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [34, 70, 7], ⟨14, true, (99399/250000)⟩⟩, ⟨.polynomial 37, [71, 10, 54], ⟨17, true, (284387/1000000)⟩⟩, ⟨.polynomial 38, [72, 35, 8], ⟨18, true, (9931/25000)⟩⟩, ⟨.polynomial 39, [8, 67, 63], ⟨123, true, (85117/250000)⟩⟩, ⟨.polynomial 40, [70, 69, 24], ⟨245, true, (337821/1000000)⟩⟩, ⟨.polynomial 41, [36, 69, 17], ⟨125, true, (377263/1000000)⟩⟩, ⟨.polynomial 42, [70, 22, 59], ⟨127, true, (311879/1000000)⟩⟩, ⟨.polynomial 0, [49, 0, 18], ⟨178, false, (41461/100000)⟩⟩]
def state7 : List Endpoint := [⟨178, false, (41461/100000)⟩, ⟨127, true, (311879/1000000)⟩, ⟨125, true, (377263/1000000)⟩, ⟨245, true, (337821/1000000)⟩, ⟨123, true, (85117/250000)⟩, ⟨18, true, (9931/25000)⟩, ⟨17, true, (284387/1000000)⟩, ⟨14, true, (99399/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 43, [67, 18, 26], ⟨138, true, (82647/200000)⟩⟩, ⟨.polynomial 44, [67, 19, 22], ⟨368, true, (20379/62500)⟩⟩, ⟨.polynomial 45, [6, 46, 78, 12, 52], ⟨234, true, (128263/1000000)⟩⟩, ⟨.polynomial 46, [6, 12, 47, 5, 56], ⟨258, true, (161413/500000)⟩⟩, ⟨.polynomial 1, [78, 13, 48, 5, 57], ⟨278, true, (57459/500000)⟩⟩, ⟨.polynomial 47, [13, 70, 12, 8, 58], ⟨45, true, (209027/1000000)⟩⟩, ⟨.polynomial 48, [16, 70, 50, 71, 60], ⟨148, true, (30727/250000)⟩⟩, ⟨.polynomial 4, [9, 75, 79, 76, 62], ⟨156, true, (66021/500000)⟩⟩]
def state8 : List Endpoint := [⟨156, true, (66021/500000)⟩, ⟨148, true, (30727/250000)⟩, ⟨45, true, (209027/1000000)⟩, ⟨278, true, (57459/500000)⟩, ⟨258, true, (161413/500000)⟩, ⟨234, true, (128263/1000000)⟩, ⟨368, true, (20379/62500)⟩, ⟨138, true, (82647/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨156, true, (66021/500000)⟩, ⟨148, true, (30727/250000)⟩, ⟨45, true, (209027/1000000)⟩, ⟨278, true, (57459/500000)⟩, ⟨258, true, (161413/500000)⟩, ⟨234, true, (128263/1000000)⟩, ⟨368, true, (20379/62500)⟩, ⟨138, true, (82647/200000)⟩, ⟨178, false, (41461/100000)⟩, ⟨127, true, (311879/1000000)⟩, ⟨245, true, (337821/1000000)⟩, ⟨18, true, (9931/25000)⟩, ⟨17, true, (284387/1000000)⟩, ⟨24, true, (44351/125000)⟩, ⟨128, true, (710841/1000000)⟩, ⟨124, true, (753779/1000000)⟩, ⟨168, false, (188633/500000)⟩, ⟨456, true, (84609/500000)⟩, ⟨378, true, (122073/1000000)⟩, ⟨268, true, (182943/500000)⟩, ⟨157, true, (313241/1000000)⟩, ⟨178, true, (99081/500000)⟩, ⟨147, true, (68181/250000)⟩, ⟨127, false, (62733/125000)⟩, ⟨13, true, (315317/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨258, false, (396283959847/500000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨24, false, (170340047689/250000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 18, 20, 24, 26, 31, 33, 34, 35, 37, 38, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 49, [15, 38, 48, 22, 23], ⟨146, true, (9511/50000)⟩⟩, ⟨.polynomial 50, [49, 22, 15, 39, 24], ⟨168, true, (84223/500000)⟩⟩, ⟨.polynomial 51, [50, 8, 21, 47, 18], ⟨236, true, (42643/250000)⟩⟩, ⟨.polynomial 6, [15, 6, 55, 12, 11], ⟨27, true, (7439/50000)⟩⟩, ⟨.polynomial 7, [15, 7, 56, 18, 40], ⟨178, true, (107199/500000)⟩⟩, ⟨.polynomial 9, [56, 6, 19, 52, 30], ⟨248, true, (56187/500000)⟩⟩, ⟨.polynomial 52, [53, 45, 13, 47, 32], ⟨148, true, (26519/200000)⟩⟩, ⟨.polynomial 12, [17, 60, 49, 62, 22, 61, 37], ⟨46, true, (27777/200000)⟩⟩]
def state9 : List Endpoint := [⟨46, true, (27777/200000)⟩, ⟨148, true, (26519/200000)⟩, ⟨248, true, (56187/500000)⟩, ⟨178, true, (107199/500000)⟩, ⟨27, true, (7439/50000)⟩, ⟨236, true, (42643/250000)⟩, ⟨168, true, (84223/500000)⟩, ⟨146, true, (9511/50000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 13, [47, 63, 22, 62, 12, 61, 38], ⟨68, true, (29157/200000)⟩⟩, ⟨.polynomial 14, [24, 61, 2, 5, 3, 21, 37], ⟨47, true, (145651/1000000)⟩⟩, ⟨.polynomial 53, [34, 60, 54, 23, 22, 15, 41], ⟨37, true, (113383/1000000)⟩⟩, ⟨.polynomial 54, [31, 5, 6, 21, 50, 61, 42], ⟨578, true, (150589/1000000)⟩⟩, ⟨.polynomial 55, [25, 12, 27, 66, 68, 29, 46], ⟨256, true, (88877/500000)⟩⟩, ⟨.polynomial 56, [9, 3, 63], ⟨24, true, (387431/1000000)⟩⟩, ⟨.polynomial 21, [10, 66, 17], ⟨28, true, (178349/500000)⟩⟩, ⟨.polynomial 22, [4, 67, 33], ⟨38, true, (41057/125000)⟩⟩]
def state10 : List Endpoint := [⟨38, true, (41057/125000)⟩, ⟨28, true, (178349/500000)⟩, ⟨24, true, (387431/1000000)⟩, ⟨256, true, (88877/500000)⟩, ⟨578, true, (150589/1000000)⟩, ⟨37, true, (113383/1000000)⟩, ⟨47, true, (145651/1000000)⟩, ⟨68, true, (29157/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [8, 69, 15], ⟨14, true, (84421/200000)⟩⟩, ⟨.polynomial 24, [71, 70, 17], ⟨15, true, (159021/500000)⟩⟩, ⟨.polynomial 25, [71, 9, 16], ⟨18, true, (407231/1000000)⟩⟩, ⟨.polynomial 26, [16, 67, 64], ⟨123, true, (89143/250000)⟩⟩, ⟨.polynomial 57, [51, 68, 19], ⟨246, false, (588139/1000000)⟩⟩, ⟨.polynomial 28, [8, 69, 21], ⟨125, true, (100699/250000)⟩⟩, ⟨.polynomial 29, [71, 25, 10], ⟨258, true, (358507/1000000)⟩⟩, ⟨.polynomial 32, [5], ⟨13, true, (159021/500000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (159021/500000)⟩, ⟨258, true, (358507/1000000)⟩, ⟨125, true, (100699/250000)⟩, ⟨246, false, (588139/1000000)⟩, ⟨123, true, (89143/250000)⟩, ⟨18, true, (407231/1000000)⟩, ⟨15, true, (159021/500000)⟩, ⟨14, true, (84421/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,4), 7, 3,8, false⟩, [61, 74, 14, 20, 8, 75, 71], ⟨378, true, (125137/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [61, 28, 77, 21, 27, 35, 66], ⟨457, true, (81129/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [62, 29, 78, 22, 9, 41, 19], ⟨147, true, (307247/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [63, 30, 79, 23, 8, 41], ⟨178, true, (1083/5000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [63, 3, 80, 17, 10, 74, 67], ⟨157, true, (314543/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,7, false⟩, [62, 29, 82, 83, 25, 78, 38], ⟨267, true, (136273/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [63, 30, 83, 84, 15, 7, 44], ⟨268, true, (408373/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [64, 31, 84, 85, 21, 5, 4], ⟨467, true, (171521/1000000)⟩⟩]
def state12 : List Endpoint := [⟨467, true, (171521/1000000)⟩, ⟨268, true, (408373/1000000)⟩, ⟨267, true, (136273/1000000)⟩, ⟨157, true, (314543/1000000)⟩, ⟨178, true, (1083/5000)⟩, ⟨147, true, (307247/1000000)⟩, ⟨457, true, (81129/500000)⟩, ⟨378, true, (125137/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨467, true, (171521/1000000)⟩, ⟨268, true, (408373/1000000)⟩, ⟨267, true, (136273/1000000)⟩, ⟨157, true, (314543/1000000)⟩, ⟨178, true, (1083/5000)⟩, ⟨147, true, (307247/1000000)⟩, ⟨457, true, (81129/500000)⟩, ⟨13, true, (159021/500000)⟩, ⟨125, true, (100699/250000)⟩, ⟨246, false, (588139/1000000)⟩, ⟨123, true, (89143/250000)⟩, ⟨24, true, (387431/1000000)⟩, ⟨256, true, (88877/500000)⟩, ⟨578, true, (150589/1000000)⟩, ⟨68, true, (29157/200000)⟩, ⟨46, true, (27777/200000)⟩, ⟨148, true, (26519/200000)⟩, ⟨248, true, (56187/500000)⟩, ⟨156, true, (66021/500000)⟩, ⟨368, true, (20379/62500)⟩, ⟨127, true, (311879/1000000)⟩, ⟨245, true, (337821/1000000)⟩, ⟨128, true, (710841/1000000)⟩, ⟨124, true, (753779/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨268, false, (1536596567929/2750000000000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨258, false, (396283959847/500000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 18, 19, 20, 23, 24, 25, 26, 32, 38, 41, 42, 46, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [32, 18, 51, 52, 50, 13, 4], ⟨678, true, (14913/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [31, 6, 21, 49, 31], ⟨127, false, (58889/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [32, 7, 22, 50, 19, 24], ⟨278, true, (116089/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [12, 3, 5, 51, 52, 48, 22], ⟨378, true, (129853/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [32, 17, 1, 51, 57, 56, 18], ⟨67, true, (99193/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [3, 41, 7, 51, 26, 45, 11], ⟨456, true, (90143/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [4, 42, 8, 52, 29, 11], ⟨146, true, (52363/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [5, 43, 9, 53, 15, 10], ⟨156, true, (70803/500000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (70803/500000)⟩, ⟨146, true, (52363/250000)⟩, ⟨456, true, (90143/500000)⟩, ⟨67, true, (99193/1000000)⟩, ⟨378, true, (129853/1000000)⟩, ⟨278, true, (116089/1000000)⟩, ⟨127, false, (58889/125000)⟩, ⟨678, true, (14913/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [6, 44, 10, 54, 30, 12], ⟨168, true, (183081/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 2,3, false⟩, [36, 0, 10, 55, 19, 58], ⟨236, true, (46123/250000)⟩⟩, ⟨.barycentric ⟨(2,8,1), 6, 1,8, false⟩, [37, 1, 11, 56, 37], ⟨168, false, (334779/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,6), 7, 4,5, false⟩, [37, 10, 8, 13, 32, 5, 50], ⟨457, true, (163407/1000000)⟩⟩, ⟨.polynomial 33, [12, 48], ⟨124, true, (771371/1000000)⟩⟩, ⟨.polynomial 34, [49, 12], ⟨128, true, (359577/500000)⟩⟩, ⟨.polynomial 36, [29, 65, 7], ⟨14, true, (441337/1000000)⟩⟩, ⟨.polynomial 37, [66, 10, 51], ⟨17, true, (285193/1000000)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (285193/1000000)⟩, ⟨14, true, (441337/1000000)⟩, ⟨128, true, (359577/500000)⟩, ⟨124, true, (771371/1000000)⟩, ⟨457, true, (163407/1000000)⟩, ⟨168, false, (334779/1000000)⟩, ⟨236, true, (46123/250000)⟩, ⟨168, true, (183081/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 38, [67, 30, 7], ⟨18, true, (210933/500000)⟩⟩, ⟨.polynomial 39, [7, 63, 60], ⟨123, true, (92623/250000)⟩⟩, ⟨.polynomial 40, [66, 65, 6], ⟨245, true, (349407/1000000)⟩⟩, ⟨.polynomial 41, [31, 65, 11], ⟨125, true, (10309/25000)⟩⟩, ⟨.polynomial 58, [67, 17, 33], ⟨258, true, (179839/500000)⟩⟩, ⟨.polynomial 42, [67, 23, 57], ⟨127, true, (322273/1000000)⟩⟩, ⟨.polynomial 0, [49, 0, 19], ⟨178, false, (39779/100000)⟩⟩, ⟨.polynomial 43, [65, 19, 27], ⟨138, true, (439453/1000000)⟩⟩]
def state15 : List Endpoint := [⟨138, true, (439453/1000000)⟩, ⟨178, false, (39779/100000)⟩, ⟨127, true, (322273/1000000)⟩, ⟨258, true, (179839/500000)⟩, ⟨125, true, (10309/25000)⟩, ⟨245, true, (349407/1000000)⟩, ⟨123, true, (92623/250000)⟩, ⟨18, true, (210933/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [65, 20, 23], ⟨368, true, (342157/1000000)⟩⟩, ⟨.polynomial 45, [7, 42, 74, 12, 52], ⟨234, true, (67793/500000)⟩⟩, ⟨.polynomial 1, [74, 12, 43, 4, 56], ⟨278, true, (29579/250000)⟩⟩, ⟨.polynomial 47, [38, 67, 12, 8, 57], ⟨45, true, (236899/1000000)⟩⟩, ⟨.polynomial 49, [15, 64, 74, 33, 26], ⟨146, true, (53231/250000)⟩⟩, ⟨.polynomial 59, [9, 65, 75, 32, 27], ⟨156, true, (71747/500000)⟩⟩, ⟨.polynomial 50, [76, 34, 16, 66, 28], ⟨168, true, (92361/500000)⟩⟩, ⟨.polynomial 60, [77, 30, 32, 67, 20], ⟨267, true, (73293/500000)⟩⟩]
def state16 : List Endpoint := [⟨267, true, (73293/500000)⟩, ⟨168, true, (92361/500000)⟩, ⟨156, true, (71747/500000)⟩, ⟨146, true, (53231/250000)⟩, ⟨45, true, (236899/1000000)⟩, ⟨278, true, (29579/250000)⟩, ⟨234, true, (67793/500000)⟩, ⟨368, true, (342157/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨267, true, (73293/500000)⟩, ⟨168, true, (92361/500000)⟩, ⟨156, true, (71747/500000)⟩, ⟨146, true, (53231/250000)⟩, ⟨45, true, (236899/1000000)⟩, ⟨278, true, (29579/250000)⟩, ⟨234, true, (67793/500000)⟩, ⟨368, true, (342157/1000000)⟩, ⟨138, true, (439453/1000000)⟩, ⟨178, false, (39779/100000)⟩, ⟨127, true, (322273/1000000)⟩, ⟨258, true, (179839/500000)⟩, ⟨245, true, (349407/1000000)⟩, ⟨18, true, (210933/500000)⟩, ⟨17, true, (285193/1000000)⟩, ⟨128, true, (359577/500000)⟩, ⟨124, true, (771371/1000000)⟩, ⟨456, true, (90143/500000)⟩, ⟨378, true, (129853/1000000)⟩, ⟨157, true, (314543/1000000)⟩, ⟨13, true, (159021/500000)⟩, ⟨24, true, (387431/1000000)⟩, ⟨148, true, (26519/200000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨258, false, (396283959847/500000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 18, 19, 26, 28, 35, 39, 43, 48, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 6, [14, 5, 47, 10, 9], ⟨27, true, (16017/100000)⟩⟩, ⟨.polynomial 7, [14, 6, 48, 16, 34], ⟨178, true, (11203/50000)⟩⟩, ⟨.polynomial 9, [48, 24, 17, 44, 25], ⟨248, true, (287/2500)⟩⟩, ⟨.polynomial 52, [45, 38, 11, 40, 27], ⟨148, true, (8613/62500)⟩⟩, ⟨.polynomial 12, [16, 52, 42, 54, 20, 53, 31], ⟨46, true, (14219/100000)⟩⟩, ⟨.polynomial 13, [40, 55, 20, 54, 16, 53, 32], ⟨68, true, (1509/10000)⟩⟩, ⟨.polynomial 14, [22, 53, 2, 5, 3, 20, 31], ⟨47, true, (37837/250000)⟩⟩, ⟨.polynomial 53, [27, 52, 47, 28, 21, 13, 35], ⟨37, true, (119671/1000000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (119671/1000000)⟩, ⟨47, true, (37837/250000)⟩, ⟨68, true, (1509/10000)⟩, ⟨46, true, (14219/100000)⟩, ⟨148, true, (8613/62500)⟩, ⟨248, true, (287/2500)⟩, ⟨178, true, (11203/50000)⟩, ⟨27, true, (16017/100000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [27, 5, 6, 20, 43, 53, 36], ⟨578, true, (158357/1000000)⟩⟩, ⟨.polynomial 55, [30, 11, 25, 58, 60, 26, 40], ⟨256, true, (193039/1000000)⟩⟩, ⟨.polynomial 56, [9, 3, 55], ⟨24, true, (202259/500000)⟩⟩, ⟨.polynomial 23, [6, 59, 14], ⟨14, true, (224057/500000)⟩⟩, ⟨.polynomial 24, [61, 60, 14], ⟨15, true, (164747/500000)⟩⟩, ⟨.polynomial 25, [61, 7, 14], ⟨18, true, (214311/500000)⟩⟩, ⟨.polynomial 57, [42, 57, 17], ⟨246, false, (113087/200000)⟩⟩, ⟨.polynomial 28, [5, 58, 17], ⟨125, true, (429533/1000000)⟩⟩]
def state18 : List Endpoint := [⟨125, true, (429533/1000000)⟩, ⟨246, false, (113087/200000)⟩, ⟨18, true, (214311/500000)⟩, ⟨15, true, (164747/500000)⟩, ⟨14, true, (224057/500000)⟩, ⟨24, true, (202259/500000)⟩, ⟨256, true, (193039/1000000)⟩, ⟨578, true, (158357/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 30, [59, 16, 50], ⟨127, true, (166293/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [50, 22, 64, 16, 21, 29, 54], ⟨457, true, (10713/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [51, 23, 65, 17, 6, 34, 14], ⟨147, true, (80319/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [52, 24, 66, 18, 5, 34], ⟨178, true, (225593/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [52, 38, 67, 12, 7, 61, 55], ⟨157, true, (317753/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [51, 23, 69, 70, 10, 33, 37], ⟨246, true, (42301/100000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [52, 24, 70, 71, 15, 4, 3], ⟨467, true, (178929/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [53, 25, 71, 72, 70, 14, 3], ⟨678, true, (121737/1000000)⟩⟩]
def state19 : List Endpoint := [⟨678, true, (121737/1000000)⟩, ⟨467, true, (178929/1000000)⟩, ⟨246, true, (42301/100000)⟩, ⟨157, true, (317753/1000000)⟩, ⟨178, true, (225593/1000000)⟩, ⟨147, true, (80319/250000)⟩, ⟨457, true, (10713/62500)⟩, ⟨127, true, (166293/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [52, 27, 67, 2, 52], ⟨146, false, (355349/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [53, 6, 8, 70, 14, 76], ⟨27, true, (41081/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [54, 7, 9, 71, 54], ⟨127, false, (457083/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [55, 8, 10, 72, 24, 42], ⟨278, true, (30143/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [56, 9, 11, 73, 53, 24], ⟨178, false, (187581/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [14, 6, 29, 74, 75, 71, 36], ⟨378, true, (6699/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [56, 21, 2, 74, 80, 79, 24], ⟨67, true, (99793/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [4, 65, 31, 74, 43, 69, 13], ⟨456, true, (185901/1000000)⟩⟩]
def state20 : List Endpoint := [⟨456, true, (185901/1000000)⟩, ⟨67, true, (99793/1000000)⟩, ⟨378, true, (6699/50000)⟩, ⟨178, false, (187581/500000)⟩, ⟨278, true, (30143/250000)⟩, ⟨127, false, (457083/1000000)⟩, ⟨27, true, (41081/250000)⟩, ⟨146, false, (355349/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [5, 66, 32, 75, 48, 13], ⟨146, true, (111157/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [6, 67, 33, 76, 17, 12], ⟨156, true, (30409/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [7, 68, 34, 77, 49, 14], ⟨168, true, (96111/500000)⟩⟩, ⟨.polynomial 33, [12, 69], ⟨124, true, (778779/1000000)⟩⟩, ⟨.polynomial 34, [70, 12], ⟨128, true, (721587/1000000)⟩⟩, ⟨.polynomial 35, [11, 30, 82], ⟨24, true, (12771/31250)⟩⟩, ⟨.polynomial 36, [33, 86, 5], ⟨14, true, (14297/31250)⟩⟩, ⟨.polynomial 37, [87, 8, 73], ⟨17, true, (285793/1000000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (285793/1000000)⟩, ⟨14, true, (14297/31250)⟩, ⟨24, true, (12771/31250)⟩, ⟨128, true, (721587/1000000)⟩, ⟨124, true, (778779/1000000)⟩, ⟨168, true, (96111/500000)⟩, ⟨156, true, (30409/200000)⟩, ⟨146, true, (111157/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (285793/1000000)⟩, ⟨14, true, (14297/31250)⟩, ⟨24, true, (12771/31250)⟩, ⟨128, true, (721587/1000000)⟩, ⟨124, true, (778779/1000000)⟩, ⟨168, true, (96111/500000)⟩, ⟨156, true, (30409/200000)⟩, ⟨456, true, (185901/1000000)⟩, ⟨378, true, (6699/50000)⟩, ⟨178, false, (187581/500000)⟩, ⟨278, true, (30143/250000)⟩, ⟨127, false, (457083/1000000)⟩, ⟨146, false, (355349/1000000)⟩, ⟨678, true, (121737/1000000)⟩, ⟨467, true, (178929/1000000)⟩, ⟨246, true, (42301/100000)⟩, ⟨157, true, (317753/1000000)⟩, ⟨178, true, (225593/1000000)⟩, ⟨147, true, (80319/250000)⟩, ⟨457, true, (10713/62500)⟩, ⟨127, true, (166293/500000)⟩, ⟨256, true, (193039/1000000)⟩, ⟨578, true, (158357/1000000)⟩, ⟨68, true, (1509/10000)⟩, ⟨148, true, (8613/62500)⟩, ⟨248, true, (287/2500)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨258, false, (396283959847/500000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 30, 31, 34, 36, 37, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [51, 23, 5], ⟨18, true, (218061/500000)⟩⟩, ⟨.polynomial 40, [49, 48, 20], ⟨245, true, (11169/31250)⟩⟩, ⟨.polynomial 41, [23, 48, 8], ⟨125, true, (109521/250000)⟩⟩, ⟨.polynomial 58, [50, 13, 25], ⟨258, true, (371929/1000000)⟩⟩, ⟨.polynomial 43, [47, 12, 21], ⟨138, true, (452573/1000000)⟩⟩, ⟨.polynomial 44, [47, 13, 18], ⟨368, true, (348717/1000000)⟩⟩, ⟨.polynomial 1, [54, 9, 31, 26, 37], ⟨278, true, (1888/15625)⟩⟩, ⟨.polynomial 47, [9, 48, 8, 5, 38], ⟨45, true, (62717/250000)⟩⟩]
def state22 : List Endpoint := [⟨45, true, (62717/250000)⟩, ⟨278, true, (1888/15625)⟩, ⟨368, true, (348717/1000000)⟩, ⟨138, true, (452573/1000000)⟩, ⟨258, true, (371929/1000000)⟩, ⟨125, true, (109521/250000)⟩, ⟨245, true, (11169/31250)⟩, ⟨18, true, (218061/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 49, [12, 45, 54, 26, 19], ⟨146, true, (223821/1000000)⟩⟩, ⟨.polynomial 59, [6, 46, 55, 25, 20], ⟨156, true, (30757/200000)⟩⟩, ⟨.polynomial 50, [56, 27, 13, 47, 21], ⟨168, true, (192717/1000000)⟩⟩, ⟨.polynomial 61, [26, 48, 57, 25, 23], ⟨267, true, (4923/31250)⟩⟩, ⟨.polynomial 6, [12, 5, 62, 32, 21], ⟨27, true, (174493/1000000)⟩⟩, ⟨.polynomial 62, [13, 21, 63, 56, 22], ⟨37, true, (62559/500000)⟩⟩, ⟨.polynomial 7, [13, 7, 64, 17, 50], ⟨178, true, (45967/200000)⟩⟩, ⟨.polynomial 9, [64, 39, 18, 60, 41], ⟨248, true, (115831/1000000)⟩⟩]
def state23 : List Endpoint := [⟨248, true, (115831/1000000)⟩, ⟨178, true, (45967/200000)⟩, ⟨37, true, (62559/500000)⟩, ⟨27, true, (174493/1000000)⟩, ⟨267, true, (4923/31250)⟩, ⟨168, true, (192717/1000000)⟩, ⟨156, true, (30757/200000)⟩, ⟨146, true, (223821/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 52, [61, 54, 11, 56, 43], ⟨148, true, (140417/1000000)⟩⟩, ⟨.polynomial 12, [15, 68, 58, 70, 21, 69, 47], ⟨46, true, (28787/200000)⟩⟩, ⟨.polynomial 13, [56, 71, 21, 70, 14, 69, 48], ⟨68, true, (152563/1000000)⟩⟩, ⟨.polynomial 14, [23, 69, 2, 6, 3, 19, 47], ⟨47, true, (19439/125000)⟩⟩, ⟨.polynomial 54, [36, 4, 5, 18, 58, 68, 51], ⟨578, true, (81791/500000)⟩⟩, ⟨.polynomial 55, [23, 11, 25, 73, 75, 28, 55], ⟨256, true, (204379/1000000)⟩⟩, ⟨.polynomial 56, [9, 2, 70], ⟨24, true, (84601/200000)⟩⟩, ⟨.polynomial 23, [5, 74, 14], ⟨14, true, (115189/250000)⟩⟩]
def state24 : List Endpoint := [⟨14, true, (115189/250000)⟩, ⟨24, true, (84601/200000)⟩, ⟨256, true, (204379/1000000)⟩, ⟨578, true, (81791/500000)⟩, ⟨47, true, (19439/125000)⟩, ⟨68, true, (152563/1000000)⟩, ⟨46, true, (28787/200000)⟩, ⟨148, true, (140417/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 24, [76, 75, 14], ⟨15, true, (67957/200000)⟩⟩, ⟨.polynomial 25, [76, 6, 14], ⟨18, true, (10957/25000)⟩⟩, ⟨.polynomial 57, [57, 72, 17], ⟨246, false, (277269/500000)⟩⟩, ⟨.polynomial 28, [5, 73, 17], ⟨125, true, (112791/250000)⟩⟩, ⟨.polynomial 30, [74, 16, 65], ⟨127, true, (21471/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [65, 22, 79, 16, 21, 27, 69], ⟨457, true, (2762/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [66, 23, 80, 17, 6, 34, 13], ⟨147, true, (82141/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [67, 24, 81, 18, 5, 34], ⟨178, true, (46067/200000)⟩⟩]
def state25 : List Endpoint := [⟨178, true, (46067/200000)⟩, ⟨147, true, (82141/250000)⟩, ⟨457, true, (2762/15625)⟩, ⟨127, true, (21471/62500)⟩, ⟨125, true, (112791/250000)⟩, ⟨246, false, (277269/500000)⟩, ⟨18, true, (10957/25000)⟩, ⟨15, true, (67957/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨178, true, (46067/200000)⟩, ⟨147, true, (82141/250000)⟩, ⟨457, true, (2762/15625)⟩, ⟨127, true, (21471/62500)⟩, ⟨125, true, (112791/250000)⟩, ⟨246, false, (277269/500000)⟩, ⟨15, true, (67957/200000)⟩, ⟨24, true, (84601/200000)⟩, ⟨256, true, (204379/1000000)⟩, ⟨578, true, (81791/500000)⟩, ⟨47, true, (19439/125000)⟩, ⟨68, true, (152563/1000000)⟩, ⟨46, true, (28787/200000)⟩, ⟨148, true, (140417/1000000)⟩, ⟨248, true, (115831/1000000)⟩, ⟨37, true, (62559/500000)⟩, ⟨267, true, (4923/31250)⟩, ⟨156, true, (30757/200000)⟩, ⟨146, true, (223821/1000000)⟩, ⟨368, true, (348717/1000000)⟩, ⟨245, true, (11169/31250)⟩, ⟨128, true, (721587/1000000)⟩, ⟨124, true, (778779/1000000)⟩, ⟨378, true, (6699/50000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (93547/200000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨258, false, (396283959847/500000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 26, 30, 35, 36, 40, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [33, 23, 48, 15, 6, 42, 36], ⟨157, true, (160393/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,4, false⟩, [32, 18, 50, 51, 8, 21, 23], ⟨246, true, (54291/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [33, 19, 51, 52, 12, 4, 3], ⟨467, true, (4593/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [34, 20, 52, 53, 51, 12, 3], ⟨678, true, (7699/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [33, 22, 48, 2, 33], ⟨146, false, (344031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [34, 6, 8, 51, 12, 57], ⟨27, true, (22087/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [35, 7, 9, 52, 35], ⟨127, false, (89959/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [36, 8, 10, 53, 21, 28], ⟨278, true, (122681/1000000)⟩⟩]
def state26 : List Endpoint := [⟨278, true, (122681/1000000)⟩, ⟨127, false, (89959/200000)⟩, ⟨27, true, (22087/125000)⟩, ⟨146, false, (344031/1000000)⟩, ⟨678, true, (7699/62500)⟩, ⟨467, true, (4593/25000)⟩, ⟨246, true, (54291/125000)⟩, ⟨157, true, (160393/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [37, 9, 11, 54, 37], ⟨147, false, (434823/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [38, 10, 12, 55, 35, 22], ⟨178, false, (180947/500000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [15, 7, 26, 56, 57, 53, 29], ⟨378, true, (27177/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [38, 20, 3, 56, 62, 61, 22], ⟨67, true, (99989/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [5, 47, 28, 56, 32, 51, 14], ⟨456, true, (47373/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [6, 48, 29, 57, 35, 14], ⟨146, true, (45791/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [7, 49, 30, 58, 18, 13], ⟨156, true, (159609/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [8, 50, 31, 59, 36, 15], ⟨168, true, (9841/50000)⟩⟩]
def state27 : List Endpoint := [⟨168, true, (9841/50000)⟩, ⟨156, true, (159609/1000000)⟩, ⟨146, true, (45791/200000)⟩, ⟨456, true, (47373/250000)⟩, ⟨67, true, (99989/1000000)⟩, ⟨378, true, (27177/200000)⟩, ⟨178, false, (180947/500000)⟩, ⟨147, false, (434823/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 33, [13, 51], ⟨124, true, (78357/100000)⟩⟩, ⟨.polynomial 34, [52, 13], ⟨128, true, (361517/500000)⟩⟩, ⟨.polynomial 35, [12, 28, 64], ⟨24, true, (53151/125000)⟩⟩, ⟨.polynomial 36, [31, 68, 5], ⟨14, true, (46589/100000)⟩⟩, ⟨.polynomial 37, [69, 8, 55], ⟨17, true, (285989/1000000)⟩⟩, ⟨.polynomial 38, [70, 32, 5], ⟨18, true, (442383/1000000)⟩⟩, ⟨.polynomial 40, [68, 67, 24], ⟨245, true, (22673/62500)⟩⟩, ⟨.polynomial 41, [31, 67, 8], ⟨125, true, (114247/250000)⟩⟩]
def state28 : List Endpoint := [⟨125, true, (114247/250000)⟩, ⟨245, true, (22673/62500)⟩, ⟨18, true, (442383/1000000)⟩, ⟨17, true, (285989/1000000)⟩, ⟨14, true, (46589/100000)⟩, ⟨24, true, (53151/125000)⟩, ⟨128, true, (361517/500000)⟩, ⟨124, true, (78357/100000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 58, [69, 16, 33], ⟨258, true, (379263/1000000)⟩⟩, ⟨.polynomial 43, [66, 14, 25], ⟨138, true, (22961/50000)⟩⟩, ⟨.polynomial 44, [66, 15, 22], ⟨368, true, (352069/1000000)⟩⟩, ⟨.polynomial 1, [73, 9, 41, 30, 56], ⟨278, true, (30709/250000)⟩⟩, ⟨.polynomial 47, [9, 67, 8, 5, 57], ⟨45, true, (64933/250000)⟩⟩, ⟨.polynomial 63, [9, 66, 39, 42, 20], ⟨48, true, (149863/1000000)⟩⟩, ⟨.polynomial 49, [13, 65, 74, 31, 23], ⟨146, true, (45989/200000)⟩⟩, ⟨.polynomial 59, [7, 66, 75, 30, 24], ⟨156, true, (160813/1000000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (160813/1000000)⟩, ⟨146, true, (45989/200000)⟩, ⟨48, true, (149863/1000000)⟩, ⟨45, true, (64933/250000)⟩, ⟨278, true, (30709/250000)⟩, ⟨368, true, (352069/1000000)⟩, ⟨138, true, (22961/50000)⟩, ⟨258, true, (379263/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [76, 32, 14, 67, 25], ⟨168, true, (197119/1000000)⟩⟩, ⟨.polynomial 61, [31, 68, 77, 30, 28], ⟨267, true, (167073/1000000)⟩⟩, ⟨.polynomial 6, [13, 6, 82, 37, 24], ⟨27, true, (92677/500000)⟩⟩, ⟨.polynomial 62, [14, 24, 83, 76, 25], ⟨37, true, (131283/1000000)⟩⟩, ⟨.polynomial 7, [14, 8, 84, 18, 70], ⟨178, true, (46649/200000)⟩⟩, ⟨.polynomial 9, [84, 50, 19, 80, 61], ⟨248, true, (58189/500000)⟩⟩, ⟨.polynomial 52, [81, 74, 12, 76, 63], ⟨148, true, (141739/1000000)⟩⟩, ⟨.polynomial 12, [16, 88, 78, 90, 22, 89, 67], ⟨46, true, (36271/250000)⟩⟩]
def state30 : List Endpoint := [⟨46, true, (36271/250000)⟩, ⟨148, true, (141739/1000000)⟩, ⟨248, true, (58189/500000)⟩, ⟨178, true, (46649/200000)⟩, ⟨37, true, (131283/1000000)⟩, ⟨27, true, (92677/500000)⟩, ⟨267, true, (167073/1000000)⟩, ⟨168, true, (197119/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨46, true, (36271/250000)⟩, ⟨148, true, (141739/1000000)⟩, ⟨248, true, (58189/500000)⟩, ⟨178, true, (46649/200000)⟩, ⟨37, true, (131283/1000000)⟩, ⟨27, true, (92677/500000)⟩, ⟨267, true, (167073/1000000)⟩, ⟨168, true, (197119/1000000)⟩, ⟨156, true, (160813/1000000)⟩, ⟨146, true, (45989/200000)⟩, ⟨48, true, (149863/1000000)⟩, ⟨45, true, (64933/250000)⟩, ⟨278, true, (30709/250000)⟩, ⟨368, true, (352069/1000000)⟩, ⟨258, true, (379263/1000000)⟩, ⟨245, true, (22673/62500)⟩, ⟨24, true, (53151/125000)⟩, ⟨128, true, (361517/500000)⟩, ⟨124, true, (78357/100000)⟩, ⟨456, true, (47373/250000)⟩, ⟨378, true, (27177/200000)⟩, ⟨467, true, (4593/25000)⟩, ⟨157, true, (160393/500000)⟩, ⟨127, true, (21471/62500)⟩, ⟨358, false, (93547/200000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨258, false, (396283959847/500000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 21, 22, 23, 27, 29, 37, 39, 43, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 13, [35, 50, 17, 49, 14, 48, 27], ⟨68, true, (76779/500000)⟩⟩, ⟨.polynomial 54, [23, 3, 4, 16, 36, 46, 29], ⟨578, true, (8351/50000)⟩⟩, ⟨.polynomial 64, [38, 53, 49, 20, 12, 25, 27], ⟨47, true, (159067/1000000)⟩⟩, ⟨.polynomial 55, [19, 11, 21, 52, 54, 22, 34], ⟨256, true, (212833/1000000)⟩⟩, ⟨.polynomial 56, [9, 1, 49], ⟨24, true, (437421/1000000)⟩⟩, ⟨.polynomial 21, [10, 52, 17], ⟨28, true, (40119/100000)⟩⟩, ⟨.polynomial 23, [6, 54, 15], ⟨14, true, (468029/1000000)⟩⟩, ⟨.polynomial 24, [56, 55, 15], ⟨15, true, (346813/1000000)⟩⟩]
def state31 : List Endpoint := [⟨15, true, (346813/1000000)⟩, ⟨14, true, (468029/1000000)⟩, ⟨28, true, (40119/100000)⟩, ⟨24, true, (437421/1000000)⟩, ⟨256, true, (212833/1000000)⟩, ⟨47, true, (159067/1000000)⟩, ⟨578, true, (8351/50000)⟩, ⟨68, true, (76779/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 25, [56, 7, 15], ⟨18, true, (443677/1000000)⟩⟩, ⟨.polynomial 57, [37, 52, 18], ⟨246, false, (274207/500000)⟩⟩, ⟨.polynomial 65, [55, 16, 31], ⟨246, true, (443793/1000000)⟩⟩, ⟨.polynomial 28, [7, 54, 19], ⟨125, true, (233323/500000)⟩⟩, ⟨.polynomial 29, [56, 24, 10], ⟨258, true, (47857/125000)⟩⟩, ⟨.polynomial 30, [56, 19, 47], ⟨127, true, (353073/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [47, 26, 61, 19, 25, 29, 51], ⟨457, true, (9021/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [48, 27, 62, 20, 8, 33, 16], ⟨147, true, (333139/1000000)⟩⟩]
def state32 : List Endpoint := [⟨147, true, (333139/1000000)⟩, ⟨457, true, (9021/50000)⟩, ⟨127, true, (353073/1000000)⟩, ⟨258, true, (47857/125000)⟩, ⟨125, true, (233323/500000)⟩, ⟨246, true, (443793/1000000)⟩, ⟨246, false, (274207/500000)⟩, ⟨18, true, (443677/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [49, 28, 63, 21, 7, 33], ⟨178, true, (4671/20000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [49, 37, 64, 21, 9, 58, 52], ⟨157, true, (322793/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 2,8, false⟩, [48, 26, 66, 67, 12, 5, 35], ⟨268, true, (109211/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [49, 27, 67, 68, 16, 4, 3], ⟨467, true, (93719/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 7,8, false⟩, [50, 28, 68, 69, 67, 18, 3], ⟨678, true, (2483/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 0,2, false⟩, [49, 30, 64, 10, 16, 72], ⟨26, true, (94051/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [50, 31, 65, 11, 50], ⟨146, false, (167283/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [51, 7, 9, 68, 18, 74], ⟨27, true, (5849/31250)⟩⟩]
def state33 : List Endpoint := [⟨27, true, (5849/31250)⟩, ⟨146, false, (167283/500000)⟩, ⟨26, true, (94051/1000000)⟩, ⟨678, true, (2483/20000)⟩, ⟨467, true, (93719/500000)⟩, ⟨268, true, (109211/250000)⟩, ⟨157, true, (322793/1000000)⟩, ⟨178, true, (4671/20000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [52, 8, 10, 69, 52], ⟨127, false, (22261/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,8, false⟩, [53, 9, 11, 70, 27, 42], ⟨278, true, (4973/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [54, 10, 12, 71, 54], ⟨147, false, (212643/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [55, 11, 13, 72, 52, 28], ⟨178, false, (35067/100000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [18, 8, 34, 73, 74, 70, 41], ⟨378, true, (34233/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 0,6, true⟩, [55, 27, 3, 73, 7, 78, 28], ⟨67, true, (100327/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,7, true⟩, [5, 64, 36, 73, 5], ⟨267, false, (12961/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,5, false⟩, [6, 65, 37, 74, 46, 69, 16], ⟨456, true, (191937/1000000)⟩⟩]
def state34 : List Endpoint := [⟨456, true, (191937/1000000)⟩, ⟨267, false, (12961/50000)⟩, ⟨67, true, (100327/1000000)⟩, ⟨378, true, (34233/250000)⟩, ⟨178, false, (35067/100000)⟩, ⟨147, false, (212643/500000)⟩, ⟨278, true, (4973/40000)⟩, ⟨127, false, (22261/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [7, 66, 38, 75, 50, 16], ⟨146, true, (14579/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [8, 67, 39, 76, 21, 15], ⟨156, true, (82451/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 1,8, true⟩, [9, 68, 40, 77, 51, 17], ⟨168, true, (24977/125000)⟩⟩, ⟨.polynomial 33, [15, 69], ⟨124, true, (98411/125000)⟩⟩, ⟨.polynomial 35, [12, 33, 81], ⟨24, true, (87847/200000)⟩⟩, ⟨.polynomial 36, [37, 85, 4], ⟨14, true, (117837/250000)⟩⟩, ⟨.polynomial 37, [86, 8, 72], ⟨17, true, (286327/1000000)⟩⟩, ⟨.polynomial 40, [84, 83, 24], ⟨245, true, (18321/50000)⟩⟩]
def state35 : List Endpoint := [⟨245, true, (18321/50000)⟩, ⟨17, true, (286327/1000000)⟩, ⟨14, true, (117837/250000)⟩, ⟨24, true, (87847/200000)⟩, ⟨124, true, (98411/125000)⟩, ⟨168, true, (24977/125000)⟩, ⟨156, true, (82451/500000)⟩, ⟨146, true, (14579/62500)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨245, true, (18321/50000)⟩, ⟨17, true, (286327/1000000)⟩, ⟨14, true, (117837/250000)⟩, ⟨24, true, (87847/200000)⟩, ⟨124, true, (98411/125000)⟩, ⟨168, true, (24977/125000)⟩, ⟨156, true, (82451/500000)⟩, ⟨456, true, (191937/1000000)⟩, ⟨267, false, (12961/50000)⟩, ⟨378, true, (34233/250000)⟩, ⟨178, false, (35067/100000)⟩, ⟨147, false, (212643/500000)⟩, ⟨278, true, (4973/40000)⟩, ⟨127, false, (22261/50000)⟩, ⟨146, false, (167283/500000)⟩, ⟨678, true, (2483/20000)⟩, ⟨467, true, (93719/500000)⟩, ⟨268, true, (109211/250000)⟩, ⟨157, true, (322793/1000000)⟩, ⟨178, true, (4671/20000)⟩, ⟨147, true, (333139/1000000)⟩, ⟨127, true, (353073/1000000)⟩, ⟨256, true, (212833/1000000)⟩, ⟨578, true, (8351/50000)⟩, ⟨248, true, (58189/500000)⟩, ⟨267, true, (167073/1000000)⟩, ⟨358, false, (93547/200000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨14, false, (74647/100000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 26, 36, 38, 42, 46, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 66, [46, 25, 16], ⟨246, true, (447511/1000000)⟩⟩, ⟨.polynomial 41, [23, 45, 7], ⟨125, true, (94147/200000)⟩⟩, ⟨.polynomial 58, [47, 14, 25], ⟨258, true, (76869/200000)⟩⟩, ⟨.polynomial 67, [47, 20, 8], ⟨128, true, (36483/50000)⟩⟩, ⟨.polynomial 43, [45, 13, 23], ⟨138, true, (231741/500000)⟩⟩, ⟨.polynomial 44, [45, 14, 20], ⟨368, true, (177041/500000)⟩⟩, ⟨.polynomial 68, [9, 50, 57, 5, 35], ⟨26, true, (47321/500000)⟩⟩, ⟨.polynomial 1, [53, 3, 31, 28, 36], ⟨278, true, (15629/125000)⟩⟩]
def state36 : List Endpoint := [⟨278, true, (15629/125000)⟩, ⟨26, true, (47321/500000)⟩, ⟨368, true, (177041/500000)⟩, ⟨138, true, (231741/500000)⟩, ⟨128, true, (36483/50000)⟩, ⟨258, true, (76869/200000)⟩, ⟨125, true, (94147/200000)⟩, ⟨246, true, (447511/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 47, [11, 47, 10, 8, 37], ⟨45, true, (266149/1000000)⟩⟩, ⟨.polynomial 49, [13, 44, 53, 29, 22], ⟨146, true, (5851/25000)⟩⟩, ⟨.polynomial 59, [8, 45, 54, 28, 23], ⟨156, true, (41439/250000)⟩⟩, ⟨.polynomial 61, [10, 46, 55, 27, 25], ⟨267, true, (88249/500000)⟩⟩, ⟨.polynomial 60, [56, 27, 29, 47, 20], ⟨168, true, (201267/1000000)⟩⟩, ⟨.polynomial 6, [14, 5, 61, 34, 23], ⟨27, true, (195727/1000000)⟩⟩, ⟨.polynomial 62, [15, 23, 62, 55, 24], ⟨37, true, (136471/1000000)⟩⟩, ⟨.polynomial 69, [16, 52, 63, 35, 25], ⟨47, true, (82143/500000)⟩⟩]
def state37 : List Endpoint := [⟨47, true, (82143/500000)⟩, ⟨37, true, (136471/1000000)⟩, ⟨27, true, (195727/1000000)⟩, ⟨168, true, (201267/1000000)⟩, ⟨267, true, (88249/500000)⟩, ⟨156, true, (41439/250000)⟩, ⟨146, true, (5851/25000)⟩, ⟨45, true, (266149/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 70, [62, 35, 37, 53, 27], ⟨278, true, (3207/25000)⟩⟩, ⟨.polynomial 52, [60, 53, 12, 55, 43], ⟨148, true, (71293/500000)⟩⟩, ⟨.polynomial 12, [18, 67, 57, 11, 22, 68, 46], ⟨46, true, (36547/250000)⟩⟩, ⟨.polynomial 13, [55, 12, 15, 69, 16, 68, 47], ⟨68, true, (155391/1000000)⟩⟩, ⟨.polynomial 71, [71, 36, 64, 4, 69, 66, 31], ⟨26, true, (389/4000)⟩⟩, ⟨.polynomial 55, [24, 10, 25, 71, 72, 28, 53], ⟨256, true, (219531/1000000)⟩⟩, ⟨.polynomial 56, [8, 6, 68], ⟨24, true, (453013/1000000)⟩⟩, ⟨.polynomial 23, [4, 72, 13], ⟨14, true, (118307/250000)⟩⟩]
def state38 : List Endpoint := [⟨14, true, (118307/250000)⟩, ⟨24, true, (453013/1000000)⟩, ⟨256, true, (219531/1000000)⟩, ⟨26, true, (389/4000)⟩, ⟨68, true, (155391/1000000)⟩, ⟨46, true, (36547/250000)⟩, ⟨148, true, (71293/500000)⟩, ⟨278, true, (3207/25000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 24, [74, 73, 13], ⟨15, true, (87939/250000)⟩⟩, ⟨.polynomial 25, [74, 5, 12], ⟨18, true, (224829/500000)⟩⟩, ⟨.polynomial 57, [55, 70, 16], ⟨246, false, (544319/1000000)⟩⟩, ⟨.polynomial 65, [73, 15, 43], ⟨246, true, (57117/125000)⟩⟩, ⟨.polynomial 28, [6, 72, 17], ⟨125, true, (478287/1000000)⟩⟩, ⟨.polynomial 30, [73, 17, 64], ⟨127, true, (181249/500000)⟩⟩, ⟨.polynomial 72, [74, 47, 17], ⟨128, true, (731111/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [65, 14, 79, 17, 22, 31, 69], ⟨457, true, (23049/125000)⟩⟩]
def state39 : List Endpoint := [⟨457, true, (23049/125000)⟩, ⟨128, true, (731111/1000000)⟩, ⟨127, true, (181249/500000)⟩, ⟨125, true, (478287/1000000)⟩, ⟨246, true, (57117/125000)⟩, ⟨246, false, (544319/1000000)⟩, ⟨18, true, (224829/500000)⟩, ⟨15, true, (87939/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨457, true, (23049/125000)⟩, ⟨128, true, (731111/1000000)⟩, ⟨127, true, (181249/500000)⟩, ⟨125, true, (478287/1000000)⟩, ⟨246, true, (57117/125000)⟩, ⟨246, false, (544319/1000000)⟩, ⟨18, true, (224829/500000)⟩, ⟨15, true, (87939/250000)⟩, ⟨14, true, (118307/250000)⟩, ⟨24, true, (453013/1000000)⟩, ⟨256, true, (219531/1000000)⟩, ⟨26, true, (389/4000)⟩, ⟨46, true, (36547/250000)⟩, ⟨148, true, (71293/500000)⟩, ⟨278, true, (3207/25000)⟩, ⟨47, true, (82143/500000)⟩, ⟨37, true, (136471/1000000)⟩, ⟨27, true, (195727/1000000)⟩, ⟨267, true, (88249/500000)⟩, ⟨156, true, (41439/250000)⟩, ⟨146, true, (5851/25000)⟩, ⟨368, true, (177041/500000)⟩, ⟨124, true, (98411/125000)⟩, ⟨378, true, (34233/250000)⟩, ⟨358, false, (93547/200000)⟩, ⟨128, false, (83615158069/100000000000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨245, false, (69/100)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨38, false, (245436603431/440000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (106453/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 26, 36, 41, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [31, 14, 44, 17, 8, 22, 13], ⟨147, true, (338977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 1,8, true⟩, [32, 15, 45, 18, 7, 2], ⟨178, true, (241097/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 5,1, false⟩, [32, 25, 46, 18, 9, 40, 35], ⟨157, true, (324181/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [32, 22, 48, 49, 18, 3, 2], ⟨467, true, (38513/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,6, true⟩, [32, 4, 45, 46, 15, 16, 50], ⟨67, true, (12663/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [32, 25, 45, 9, 32], ⟨146, false, (321423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, false⟩, [33, 5, 8, 48, 15, 53], ⟨27, true, (39677/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [34, 6, 9, 49, 34], ⟨247, false, (42471/250000)⟩⟩]
def state40 : List Endpoint := [⟨247, false, (42471/250000)⟩, ⟨27, true, (39677/200000)⟩, ⟨146, false, (321423/1000000)⟩, ⟨67, true, (12663/125000)⟩, ⟨467, true, (38513/200000)⟩, ⟨157, true, (324181/1000000)⟩, ⟨178, true, (241097/1000000)⟩, ⟨147, true, (338977/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,1, false⟩, [35, 7, 10, 50, 35], ⟨127, false, (219691/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [36, 8, 11, 51, 36], ⟨147, false, (415861/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 1,8, false⟩, [37, 9, 12, 52, 35, 23], ⟨178, false, (339741/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 3,8, false⟩, [16, 7, 29, 53, 54, 50, 32], ⟨378, true, (137607/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [3, 44, 30, 52, 39, 4], ⟨246, false, (134613/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,1, false⟩, [4, 45, 31, 53, 35, 12], ⟨146, true, (119193/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,1, false⟩, [5, 46, 32, 54, 17, 11], ⟨156, true, (169851/1000000)⟩⟩, ⟨.polynomial 35, [8, 30, 57], ⟨24, true, (455671/1000000)⟩⟩]
def state41 : List Endpoint := [⟨24, true, (455671/1000000)⟩, ⟨156, true, (169851/1000000)⟩, ⟨146, true, (119193/500000)⟩, ⟨246, false, (134613/250000)⟩, ⟨378, true, (137607/1000000)⟩, ⟨178, false, (339741/1000000)⟩, ⟨147, false, (415861/1000000)⟩, ⟨127, false, (219691/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 36, [28, 61, 2], ⟨14, true, (238787/500000)⟩⟩, ⟨.polynomial 37, [62, 12, 49], ⟨17, true, (35913/125000)⟩⟩, ⟨.polynomial 40, [60, 59, 18], ⟨245, true, (46299/125000)⟩⟩, ⟨.polynomial 73, [61, 21, 18], ⟨124, true, (31779/40000)⟩⟩, ⟨.polynomial 66, [62, 38, 16], ⟨246, true, (462063/1000000)⟩⟩, ⟨.polynomial 66, [8, 63, 17], ⟨267, false, (252887/1000000)⟩⟩, ⟨.polynomial 41, [32, 62, 7], ⟨125, true, (241191/500000)⟩⟩, ⟨.polynomial 43, [60, 11, 21], ⟨138, true, (58963/125000)⟩⟩]
def state42 : List Endpoint := [⟨138, true, (58963/125000)⟩, ⟨125, true, (241191/500000)⟩, ⟨267, false, (252887/1000000)⟩, ⟨246, true, (462063/1000000)⟩, ⟨124, true, (31779/40000)⟩, ⟨245, true, (46299/125000)⟩, ⟨17, true, (35913/125000)⟩, ⟨14, true, (238787/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨138, true, (58963/125000)⟩, ⟨125, true, (241191/500000)⟩, ⟨267, false, (252887/1000000)⟩, ⟨246, true, (462063/1000000)⟩, ⟨124, true, (31779/40000)⟩, ⟨245, true, (46299/125000)⟩, ⟨17, true, (35913/125000)⟩, ⟨14, true, (238787/500000)⟩, ⟨24, true, (455671/1000000)⟩, ⟨178, false, (339741/1000000)⟩, ⟨147, false, (415861/1000000)⟩, ⟨127, false, (219691/500000)⟩, ⟨146, false, (321423/1000000)⟩, ⟨467, true, (38513/200000)⟩, ⟨157, true, (324181/1000000)⟩, ⟨178, true, (241097/1000000)⟩, ⟨147, true, (338977/1000000)⟩, ⟨127, true, (181249/500000)⟩, ⟨358, false, (93547/200000)⟩, ⟨125, false, (164240721491/200000000000)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨15, false, (2562407569/4000000000)⟩, ⟨28, false, (260632468103/500000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨158, true, (558016952637/2200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (1347809109/10000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 18, 20, 21, 22, 23, 26, 48, 50, 51, 53, 55, 56, 57, 58, 59, 60, 63, 64, 66, 68, 69, 70, 71] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 68, [8, 29, 34, 3, 20], ⟨26, true, (97949/1000000)⟩⟩, ⟨.polynomial 47, [9, 28, 8, 6, 21], ⟨45, true, (273487/1000000)⟩⟩, ⟨.polynomial 59, [3, 25, 31, 16, 13], ⟨156, true, (170717/1000000)⟩⟩, ⟨.polynomial 61, [6, 26, 32, 16, 15], ⟨267, true, (5919/31250)⟩⟩, ⟨.polynomial 61, [7, 27, 33, 17, 6], ⟨146, true, (240741/1000000)⟩⟩, ⟨.polynomial 69, [11, 30, 36, 21, 14], ⟨47, true, (42859/250000)⟩⟩, ⟨.polynomial 70, [36, 21, 23, 31, 16], ⟨278, true, (134983/1000000)⟩⟩, ⟨.polynomial 52, [35, 31, 7, 33, 25], ⟨148, true, (144221/1000000)⟩⟩]
def state43 : List Endpoint := [⟨148, true, (144221/1000000)⟩, ⟨278, true, (134983/1000000)⟩, ⟨47, true, (42859/250000)⟩, ⟨146, true, (240741/1000000)⟩, ⟨267, true, (5919/31250)⟩, ⟨156, true, (170717/1000000)⟩, ⟨45, true, (273487/1000000)⟩, ⟨26, true, (97949/1000000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 12, [13, 40, 35, 7, 12, 41, 27], ⟨46, true, (29599/200000)⟩⟩, ⟨.polynomial 74, [17, 32, 39, 41, 3, 38, 21], ⟨27, true, (104177/500000)⟩⟩, ⟨.polynomial 23, [1, 42, 5], ⟨14, true, (60217/125000)⟩⟩, ⟨.polynomial 57, [14, 40, 6], ⟨124, true, (198951/250000)⟩⟩, ⟨.polynomial 57, [32, 41, 7], ⟨246, false, (268809/500000)⟩⟩, ⟨.polynomial 65, [43, 9, 26], ⟨246, true, (474973/1000000)⟩⟩, ⟨.polynomial 30, [43, 10, 37], ⟨127, true, (23463/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 7, 4,5, false⟩, [37, 8, 46, 5, 13, 20, 41], ⟨457, true, (189227/1000000)⟩⟩]
def state44 : List Endpoint := [⟨457, true, (189227/1000000)⟩, ⟨127, true, (23463/62500)⟩, ⟨246, true, (474973/1000000)⟩, ⟨246, false, (268809/500000)⟩, ⟨124, true, (198951/250000)⟩, ⟨14, true, (60217/125000)⟩, ⟨27, true, (104177/500000)⟩, ⟨46, true, (29599/200000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,8), 7, 4,1, false⟩, [38, 9, 47, 6, 5, 4, 8], ⟨147, true, (347871/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 6, 4,7, true⟩, [38, 14, 49, 50, 11, 1, 0], ⟨467, true, (12477/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [38, 13, 47, 4, 38], ⟨126, false, (31129/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,1, true⟩, [39, 14, 48, 5, 39], ⟨146, false, (151693/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 2,4, true⟩, [40, 3, 5, 50, 40], ⟨247, false, (1851/12500)⟩⟩, ⟨.barycentric ⟨(2,4,6), 7, 2,1, false⟩, [8, 3, 17, 51, 41, 2], ⟨127, false, (52999/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, true⟩, [0, 45, 18, 51, 42, 1], ⟨246, false, (104317/200000)⟩⟩, ⟨.polynomial 66, [53, 19, 5], ⟨246, true, (12051/25000)⟩⟩]
def state45 : List Endpoint := [⟨246, true, (12051/25000)⟩, ⟨246, false, (104317/200000)⟩, ⟨127, false, (52999/125000)⟩, ⟨247, false, (1851/12500)⟩, ⟨146, false, (151693/500000)⟩, ⟨126, false, (31129/200000)⟩, ⟨467, true, (12477/62500)⟩, ⟨147, true, (347871/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨246, true, (12051/25000)⟩, ⟨246, false, (104317/200000)⟩, ⟨146, false, (151693/500000)⟩, ⟨467, true, (12477/62500)⟩, ⟨124, false, (21783968371/25000000000)⟩, ⟨167, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 4, 6, 44, 47, 53, 54] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 66, [1, 7, 3], ⟨267, false, (228953/1000000)⟩⟩, ⟨.polynomial 61, [1, 6, 7, 4, 3], ⟨267, true, (208959/1000000)⟩⟩, ⟨.polynomial 61, [2, 7, 8, 5, 1], ⟨146, true, (276893/1000000)⟩⟩, ⟨.polynomial 57, [7, 9, 0], ⟨246, false, (250733/500000)⟩⟩, ⟨.polynomial 65, [11, 2, 7], ⟨246, true, (501591/1000000)⟩⟩]
def state46 : List Endpoint := [⟨246, true, (501591/1000000)⟩, ⟨246, false, (250733/500000)⟩, ⟨146, true, (276893/1000000)⟩, ⟨267, true, (208959/1000000)⟩, ⟨267, false, (228953/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hbox : BoundsRpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBFQ hBHP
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  exact false_of_endpoints (index := areaIndex (2,4,6))
    (l := 0) (u := 1) (low := (501591/1000000)) (high := (250733/500000))
    hstate46 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds true (Bracket.eval W (0,5,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPS : OrientHolds true (Bracket.eval W (0,6,9)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEQ : OrientHolds true (Bracket.eval W (2,4,7)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : False := by
  have hbox := BoundsRpmppp.bounds_hold p hc  hAFP hAEQ hAPS hAQR hBEQ
  exact Stage0.excluded p hc hbox hAFP hAEQ hAPS hAQR hBEQ hBFQ hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rpmpppmm
